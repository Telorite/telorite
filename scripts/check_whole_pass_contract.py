#!/usr/bin/env python3
"""Check the independent whole-pass model and its abstract negative controls."""
import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / "verification/cleanroom/WholePassContract.lean"
EXPECTED = ROOT / "verification/cleanroom/WholePassContract.expected.txt"
MUTANTS = {
    "later-bypass": ("  | [], t::ts =>\n    if t.weight ≤ s.credit",
                     "  | _, t::ts =>\n    if t.weight ≤ s.credit"),
    "stuck-rearm": ("    | .rearm => some {s with phase := .parked}",
                    "    | .rearm => some {s with phase := .rearm}"),
    "arrival-steals-credit": ("  {s with later := s.later ++ [t]}",
                             "  {s with later := s.later ++ [t], credit := s.credit - 1}"),
    "lost-grant-receipt": ("older := ts, phase := .rearm, emitted := s.emitted ++ [t]}",
                           "older := ts, phase := .rearm, emitted := s.emitted}"),
    "skip-blocked-head": ("      else ⟨[],credit,t::ts⟩",
                          "      else drain credit ts"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    source = MODEL.read_text()
    with tempfile.TemporaryDirectory(prefix="whole-pass-contract-") as directory:
        work = Path(directory)
        baseline = work / MODEL.name
        baseline.write_text(source)
        result = subprocess.run(
            [args.lean, "-DwarningAsError=true", "--run", str(baseline)],
            capture_output=True, text=True, timeout=120, cwd=work,
        )
        if result.returncode or result.stderr or result.stdout != EXPECTED.read_text():
            raise SystemExit("Whole-pass model or exact proof/finite-case report failed:\n"
                             + result.stdout + result.stderr)
        print(result.stdout, end="")
        for name, (old, new) in MUTANTS.items():
            if source.count(old) != 1:
                raise SystemExit(f"Abstract mutation target is not unique: {name}")
            changed = work / f"{name}.lean"
            changed.write_text(source.replace(old, new))
            result = subprocess.run(
                [args.lean, "-DwarningAsError=true", str(changed)],
                capture_output=True, text=True, timeout=60, cwd=work,
            )
            log = result.stdout + result.stderr
            if (result.returncode != 1 or "error:" not in log
                    or "unexpected identifier" in log or "unknown tactic" in log
                    or not any(marker in log for marker in (
                        "unsolved goals", "Tactic `rfl` failed",
                        "omega could not prove", "Tactic `decide` proved"))):
                raise SystemExit(f"Abstract mutant {name} not rejected by proof:\n" + log)
            print(f"REJECTED {name}: proof failure (abstract model mutant only)")
        print(f"PASS {len(MUTANTS)}/{len(MUTANTS)} abstract model mutants rejected")


if __name__ == "__main__":
    main()
