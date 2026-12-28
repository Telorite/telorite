#!/usr/bin/env python3
"""Fail closed on independent asynchronous model / observer drift."""
from collections import Counter
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = ROOT / "verification" / "cleanroom"
TYPES = {"polling": 32, "webhook": 16, "lease_ack": 29, "lease_heartbeat": 13, "drafter": 32}
# Reserve TRACE at a token boundary; do not filter by known type before
# validation. The first libtest record may be prefixed by its test label.
TRACE_MARKER = re.compile(r"(?<![A-Za-z0-9_])TRACE")
TRACE_RECORD = re.compile(r"(?:test [A-Za-z0-9_:]+ \.\.\. )?TRACE (?P<row>[^\r\n]+)")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_rows(expected, actual):
    require(len(expected) == len(set(expected)), "duplicate model identities")
    require(Counter(row.split("\t", 1)[0] for row in expected) == TYPES, "wrong partition universe")
    difference = Counter(expected) - Counter(actual)
    extra = Counter(actual) - Counter(expected)
    require(not difference and not extra,
            f"trace mismatch: missing={list(difference.items())[:5]}, extra={list(extra.items())[:5]}")


def verify_runtime(expected, transcript):
    actual = []
    # Only LF and CRLF are record boundaries. splitlines() additionally
    # accepts embedded control characters, which must not split a trace.
    for number, line in enumerate(transcript.split("\n"), 1):
        if line.endswith("\r"):
            line = line[:-1]
        if not TRACE_MARKER.search(line):
            continue
        record = TRACE_RECORD.fullmatch(line)
        require(record is not None, f"malformed TRACE record at line {number}")
        row = record.group("row")
        family, separator, _ = row.partition("\t")
        require(bool(separator) and family in TYPES,
                f"unknown or malformed TRACE family at line {number}")
        actual.append(row)
    verify_rows(expected, actual)
    return len(actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--formal", nargs=2, type=Path, metavar=("PROOFS", "MANIFEST"))
    mode.add_argument("--runtime", type=Path, metavar="LOG")
    mode.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    expected = (CONTRACT / "async-protocol-traces.tsv").read_text().splitlines()
    if args.formal:
        proof_lines = args.formal[0].read_text().splitlines()
        exported = args.formal[1].read_text().splitlines()
        rows = [line for line in exported if line.split("\t", 1)[0] in TYPES]
        audit = proof_lines + [line for line in exported if line.split("\t", 1)[0] not in TYPES]
        expected_axioms = (CONTRACT / "async-protocol-axioms.txt").read_text().splitlines()
        require(audit == expected_axioms and len(audit) == 44, "unexpected kernel axiom inventory")
        require(not any("sorryAx" in line for line in audit), "unproved theorem")
        require(rows == expected, "Lean emitted a different ordered fixture")
        verify_rows(expected, rows)
        for crate in ("teloxide", "teloxide-core"):
            copy = ROOT / "crates" / crate / "tests" / "fixtures" / "async-protocol-traces.tsv"
            require(copy.read_bytes() == (CONTRACT / "async-protocol-traces.tsv").read_bytes(),
                    f"crate fixture drift: {crate}")
        print("PASS: 44 audited theorem reports, 122 generated rows, both crate copies")
    elif args.runtime:
        # Do not let universal-newline translation hide embedded CR.
        actual_count = verify_runtime(expected, args.runtime.read_bytes().decode("utf-8"))
        print(f"PASS: {actual_count} model-generated trace identities executed exactly once")
    else:
        records = [f"TRACE {row}" for row in expected]
        exact = "running independent tests\n" + "\n".join(
            ["test independent_model ... " + records[0], *records[1:]]
        ) + "\nok\nRUST_BACKTRACE=0\n"
        require(verify_runtime(expected, exact) == len(expected), "valid transcript rejected")
        require(verify_runtime(expected, exact.replace("\n", "\r\n")) == len(expected),
                "valid CRLF transcript rejected")
        wrong = {
            "empty": "",
            "missing": "\n".join(records[:-1]),
            "duplicate": exact + records[0] + "\n",
            "altered": "\n".join(records[:-1] + [records[-1] + "\twrong"]),
            "unknown family": exact + "TRACE segment\tbad\n",
            "missing tab": exact + "TRACE polling bad\n",
            "bare marker": exact + "TRACE\n",
            "glued marker": exact + "TRACEpolling\tbad\n",
            "invalid prefix": exact + "x " + records[0] + "\n",
            "multiple markers": exact + records[0] + " " + records[1] + "\n",
            "tab after marker": exact + "TRACE\tpolling\tbad\n",
            "embedded carriage return": exact + "TRACE polling\rbad\n",
            "trailing field whitespace": exact + records[0] + " \n",
            "embedded control separator": exact + "TRACE polling\vbad\n",
        }
        for name, transcript in wrong.items():
            try:
                verify_runtime(expected, transcript)
            except ValueError:
                continue
            raise ValueError(f"checker accepted an altered trace transcript: {name}")
        print(f"PASS: exact LF/CRLF transcripts accepted, {len(wrong)} non-vacuity controls rejected")


if __name__ == "__main__":
    main()
