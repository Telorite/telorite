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


LIFECYCLE_MUTANTS = {
    "successor-representative": (
        "        {l with pending := n::ts, representative := offer l.free n}",
        "        {l with pending := n::ts, representative := ts.head?.bind (offer l.free)}"),
    "no-retire-age": ("  let retired := eraseId st.age id", "  let retired := st.age"),
    "stale-blocked-authority": (
        "t.generation == b.generation && t.pos == .blocked b.scope b.deadline",
        "t.generation == b.generation"),
    "ignore-ref-generation": (
        "t.generation == b.generation && t.pos == .blocked b.scope b.deadline",
        "t.pos == .blocked b.scope b.deadline"),
    "rebuild-retains-age": (
        "    fun _ _ => false⟩\n\ntheorem rebuildPreserves",
        "    st.age⟩\n\ntheorem rebuildPreserves"),
    "saturation-still-indexed": (
        "if rank < 255 then insertAge retired id d else retired", "insertAge retired id d"),
    "rebase-stale-key": (
        "{l with pending := pending, representative := pending.head?.bind (offer l.free)}",
        "{l with pending := pending, representative := l.representative}"),
}


LIFETIME_MUTANTS = {
    "omit-origin": (
        "l.origin == r.origin && l.job == r.job && l.member == r.member &&",
        "l.job == r.job && l.member == r.member &&",
    ),
    "omit-head-job": (
        "l.origin == r.origin && l.job == r.job && l.member == r.member &&",
        "l.origin == r.origin && l.member == r.member &&",
    ),
    "omit-head-member": (
        "l.origin == r.origin && l.job == r.job && l.member == r.member &&",
        "l.origin == r.origin && l.job == r.job &&",
    ),
    "omit-generation": (
        "    slot l r.kind == some r.stamp",
        "    (slot l r.kind).any (fun stamp => stamp.deadline == r.stamp.deadline)",
    ),
    "omit-absolute-deadline": (
        "    slot l r.kind == some r.stamp",
        "    (slot l r.kind).any (fun stamp => stamp.generation == r.stamp.generation)",
    ),
    "omit-record-kind": (
        "    slot l r.kind == some r.stamp",
        "    (slot l .blocked == some r.stamp || slot l .aging == some r.stamp || slot l .candidate == some r.stamp)",
    ),
    "deadline-reads-stale-records": (
        "def effectiveRecords (s : State) : List Ref := s.records.filter (valid s)",
        "def effectiveRecords (s : State) : List Ref := s.records",
    ),
    "reset-same-head": (
        "  | some l => if l.job == job && l.member == member then s\n              else {s with live := update s.live key (some (fresh l.origin job member))}",
        "  | some l => {s with live := update s.live key (some (fresh l.origin job member))}",
    ),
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
                        "omega could not prove", "Tactic `decide` proved",
                        "Type mismatch", "Tactic `apply` failed", "Application type mismatch", "'change' tactic failed"))):
                raise SystemExit(f"Abstract mutant {name} not rejected by proof:\n" + log)
            if require_fixed_decide:
                if "Tactic `decide` proved" not in log:
                    raise SystemExit(f"Abstract mutant {name} did not reject fixed-scenario theorem")
                if not any(marker in log for marker in (
                    "unsolved goals", "Tactic `rfl` failed", "omega could not prove",
                    "Type mismatch", "Tactic `apply` failed", "Application type mismatch", "'change' tactic failed",
                )):
                    raise SystemExit(f"Abstract mutant {name} did not reject general proof")
            print(f"REJECTED {stem}/{name}: proof failure (abstract model mutant only)")
        print(f"PASS {len(mutants)}/{len(mutants)} {stem} abstract model mutants rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    check_model(args.lean, "WholePassContract", WHOLE_PASS_MUTANTS)
    check_model(args.lean, "ParkedAgingContract", PARKED_AGING_MUTANTS, require_fixed_decide=True)
    check_model(args.lean, "SchedulerIndexLifecycle", LIFECYCLE_MUTANTS, require_fixed_decide=True)
    check_model(args.lean, "LaneLifetimeContract", LIFETIME_MUTANTS, require_fixed_decide=True)


if __name__ == "__main__":
    main()
