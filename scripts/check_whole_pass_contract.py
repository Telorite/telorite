#!/usr/bin/env python3
"""Check independent scheduler contracts and their abstract negative controls."""
import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLEANROOM = ROOT / "verification/cleanroom"
WHOLE_PASS_MUTANTS = {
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


PARKED_AGING_MUTANTS = {
    "stale-rank-at-park": ("some (best q h.now first rest)",
                           "some (best q h.parkedAt first rest)"),
    "reverse-original-fifo-tie": ("∧ a.seq ≤ b.seq)", "∧ b.seq ≤ a.seq)"),
    "invert-distinct-priority": ("  effective quantum now a > effective quantum now b ∨",
                                 "  effective quantum now a < effective quantum now b ∨"),
    "ignore-elapsed-aging": (
        "min (t.base + min ((now - t.readyAt) / quantum) 255) 255",
        "min (t.base + min ((t.readyAt - now) / quantum) 255) 255"),
    "physical-head-only": ("| first::rest => some (best q h.now first rest)",
                           "| first::rest => some (if effective q h.now first ≤ 255 then first else best q h.now first rest)"),
}


def check_model(lean, stem, mutants, require_fixed_decide=False):
    model = CLEANROOM / f"{stem}.lean"
    expected = CLEANROOM / f"{stem}.expected.txt"
    source = model.read_text()
    with tempfile.TemporaryDirectory(prefix="scheduler-contract-") as directory:
        work = Path(directory)
        baseline = work / model.name
        baseline.write_text(source)
        result = subprocess.run(
            [lean, "-DwarningAsError=true", "--run", str(baseline)],
            capture_output=True, text=True, timeout=120, cwd=work,
        )
        if result.returncode or result.stderr or result.stdout != expected.read_text():
            raise SystemExit(f"{stem} model or exact proof/finite-case report failed:\n"
                             + result.stdout + result.stderr)
        print(result.stdout, end="")
        for name, (old, new) in mutants.items():
            if source.count(old) != 1:
                raise SystemExit(f"Abstract mutation target is not unique: {name}")
            changed = work / f"{name}.lean"
            changed.write_text(source.replace(old, new))
            result = subprocess.run(
                [lean, "-DwarningAsError=true", str(changed)],
                capture_output=True, text=True, timeout=60, cwd=work,
            )
            log = result.stdout + result.stderr
            if (result.returncode != 1 or "error:" not in log
                    or "unexpected identifier" in log or "unknown tactic" in log
                    or not any(marker in log for marker in (
                        "unsolved goals", "Tactic `rfl` failed",
                        "omega could not prove", "Tactic `decide` proved"))):
                raise SystemExit(f"Abstract mutant {name} not rejected by proof:\n" + log)
            if require_fixed_decide and "Tactic `decide` proved" not in log:
                raise SystemExit(f"Abstract mutant {name} did not reject fixed-scenario theorem")
            print(f"REJECTED {stem}/{name}: proof failure (abstract model mutant only)")
        print(f"PASS {len(mutants)}/{len(mutants)} {stem} abstract model mutants rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    check_model(args.lean, "WholePassContract", WHOLE_PASS_MUTANTS)
    check_model(args.lean, "ParkedAgingContract", PARKED_AGING_MUTANTS, require_fixed_decide=True)


if __name__ == "__main__":
    main()
