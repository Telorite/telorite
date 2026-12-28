#!/usr/bin/env python3
"""Independent abort contract: gate exact model axioms, mutants and runtime rows."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = ROOT / "verification" / "cleanroom"
MODEL = CONTRACT / "DrafterAbortContract.lean"
MODEL_PREFIX = "DRAFTER_ABORT_MODEL "
RUNTIME_PREFIX = "DRAFTER_ABORT_TRACE "
RUNTIME_RECORD = re.compile(
    r"(?:test [^\r\n]+? \.\.\. )?DRAFTER_ABORT_TRACE (?P<row>[^\r\n]+)"
)

def require(condition, message):
    if not condition:
        raise ValueError(message)

def expected_rows():
    rows = (CONTRACT / "drafter-abort-traces.tsv").read_text().splitlines()
    require(len(rows) == 14 and len(set(rows)) == 14, "abort trace inventory mismatch")
    return rows

def compare_rows(expected, actual):
    difference = Counter(expected) - Counter(actual)
    extra = Counter(actual) - Counter(expected)
    require(not difference and not extra,
            f"abort traces missing={list(difference)} extra={list(extra)}")

def check_runtime(expected, transcript):
    actual = []
    for line in transcript.split("\n"):
        line = line.removesuffix("\r")
        if "DRAFTER_ABORT_TRACE" not in line:
            continue
        record = RUNTIME_RECORD.fullmatch(line)
        require(record is not None, f"malformed abort trace: {line!r}")
        actual.append(record.group("row"))
    compare_rows(expected, actual)

def run_lean(lean, path):
    return subprocess.run([lean, "-DwarningAsError=true", "--run", str(path)],
                          text=True, capture_output=True, timeout=30, check=False)

def check_formal(lean):
    baseline = run_lean(lean, MODEL)
    require(baseline.returncode == 0, baseline.stdout + baseline.stderr)
    require(not baseline.stderr, f"unexpected Lean stderr: {baseline.stderr}")
    reports = [line for line in baseline.stdout.splitlines()
               if not line.startswith(MODEL_PREFIX)]
    expected_reports = (CONTRACT / "drafter-abort-axioms.txt").read_text().splitlines()
    require(reports == expected_reports and len(reports) == 14,
            "abort theorem audit mismatch")
    require(not any("sorryAx" in line for line in reports), "unproved abort theorem")
    rows = [line.removeprefix(MODEL_PREFIX) for line in baseline.stdout.splitlines()
            if line.startswith(MODEL_PREFIX)]
    require(rows == expected_rows(), "abort model emitted altered ordered fixtures")
    src = MODEL.read_text()
    # These are mutations of the independent mathematical model, not of Rust.
    mutations = {
        "retained-deleted-receipt": (
            "Step s {s with remote := none, address := none, receipt := none, saved := none, pending := false, applied := false}",
            "Step s {s with remote := none, receipt := s.saved, saved := none, pending := false, applied := false}",
            "unsolved goals"),
        "restore-after-uncertain": (
            "| uncertain (s : State) (h : s.pending = true) :\n    Step s {s with receipt := none, saved := none, pending := false, applied := false}",
            "| uncertain (s : State) (h : s.pending = true) :\n    Step s {s with receipt := s.saved, saved := none, pending := false, applied := false}",
            "unsolved goals"),
        "dual-guidance-observation": (
            "if !completionOwned && guidance then 1 else 0",
            "if guidance then 1 else 0",
            "Tactic `decide` proved"),
        "retained-observation-slot": (
            "def takeGuidance (slot : Option Nat) : Option Nat × Option Nat := (slot, none)",
            "def takeGuidance (slot : Option Nat) : Option Nat × Option Nat := (slot, slot)",
            "Tactic `rfl` failed"),
    }
    with tempfile.TemporaryDirectory(prefix="drafter-abort-model-") as work:
        for name, (old, new, proof_failure) in mutations.items():
            require(src.count(old) == 1, f"abort mutant anchor drift: {name}")
            path = Path(work) / f"{name}.lean"
            path.write_text(src.replace(old, new))
            mutant = run_lean(lean, path)
            log = mutant.stdout + mutant.stderr
            require(mutant.returncode != 0 and proof_failure in log
                    and "unexpected identifier" not in log,
                    f"abort mutant not rejected by expected proof: {name}")
    print(f"PASS: {len(reports)} abort theorem reports, {len(rows)} ordered model rows, "
          f"{len(mutations)}/{len(mutations)} abstract mutants rejected")

def self_test():
    expected = expected_rows()
    records = [RUNTIME_PREFIX + row for row in expected]
    exact = "test independent_drafter_abort_lifecycle ... " + "\n".join(records) + "\nok\n"
    check_runtime(expected, exact)
    check_runtime(expected, exact.replace("\n", "\r\n"))
    wrong = {
        "missing": "\n".join(records[:-1]),
        "duplicate": exact + records[0],
        "altered": "\n".join(records[:-1] + [records[-1] + "\twrong"]),
        "malformed": exact + "DRAFTER_ABORT_TRACE",
        "embedded": exact.replace(records[0], records[0] + "\rwrong"),
        "unexpected": exact + RUNTIME_PREFIX + "unrecognized",
    }
    for name, transcript in wrong.items():
        try:
            check_runtime(expected, transcript)
        except ValueError:
            continue
        raise ValueError(f"abort runtime checker accepted {name}")
    print(f"PASS: exact LF/CRLF abort traces; {len(wrong)} invalid inventories rejected")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--formal", action="store_true")
    mode.add_argument("--runtime", type=Path)
    mode.add_argument("--self-test", action="store_true")
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    args = parser.parse_args()
    if args.formal:
        check_formal(args.lean)
    elif args.runtime:
        check_runtime(expected_rows(), args.runtime.read_bytes().decode("utf-8"))
        print(f"PASS: {len(expected_rows())} abort runtime traces exactly once")
    else:
        self_test()

if __name__ == "__main__":
    main()
