import Spec.AxiomAudit
import Std

/-! Independent contract for the ordinary preview failure streak. Inputs are
observable outcomes, not Rust branches. Unknown delivery is never a confirmed
no-op; classification of a real backend response is a runtime obligation. -/
namespace Teloxide.DrafterFailureStreak

inductive ConfirmationOrigin where
  | backend | beforePermit | afterPermit
  deriving DecidableEq, Repr

inductive Observation where
  | confirmed (origin : ConfirmationOrigin)
  | retryableFailure
  | neutral -- e.g. no payload, no admission, no confirmation
  deriving DecidableEq, Repr

def countStep (n : Nat) : Observation → Nat
  | .confirmed _ => 0
  | .retryableFailure => n + 1
  | .neutral => n

def countTrace (n : Nat) (events : List Observation) : Nat :=
  events.foldl countStep n

def cutoff (limit : Option Nat) (n : Nat) : Bool :=
  match limit with
  | none => false
  | some h => decide (h ≤ n)

structure State where
  count : Nat := 0
  enabled : Bool := true
  deriving DecidableEq, Repr

def step (limit : Option Nat) (s : State) (e : Observation) : State :=
  if !s.enabled then s else
    match e with
    | .confirmed _ => { count := 0, enabled := true }
    | .neutral => s
    | .retryableFailure =>
      let n := countStep s.count e
      { count := n, enabled := !cutoff limit n }

@[utf16_audit]
theorem confirmation_independent_of_origin (n : Nat) (a b : ConfirmationOrigin) :
    countStep n (.confirmed a) = countStep n (.confirmed b) := rfl

@[utf16_audit]
theorem reset_after_arbitrary_prefix (n : Nat) (before after : List Observation)
    (origin : ConfirmationOrigin) :
    countTrace n (before ++ .confirmed origin :: after) = countTrace 0 after := by
  simp [countTrace, List.foldl_append, countStep]

@[utf16_audit]
theorem count_repeated_failures (n k : Nat) :
    countTrace n (List.replicate k .retryableFailure) = n + k := by
  induction k generalizing n with
  | zero => simp [countTrace]
  | succ k ih =>
    simp only [countTrace, List.replicate_succ, List.foldl_cons, countStep]
    have h := ih (n + 1)
    simp only [countTrace] at h
    rw [h]; omega

@[utf16_audit]
theorem disabled_sticky (limit : Option Nat) (s : State) (e : Observation)
    (h : s.enabled = false) : step limit s e = s := by simp [step,h]

@[utf16_audit]
theorem neutral_preserves_streak (limit : Option Nat) (s : State) :
    step limit s .neutral = s := by cases h:s.enabled <;> simp [step,h]

@[utf16_audit]
theorem nonconsecutive_rejection_remains_enabled (h : Nat) (hh : 2 ≤ h)
    (n : Nat) (o : ConfirmationOrigin) :
    (step (some h) (step (some h) ⟨n,true⟩ (.confirmed o)) .retryableFailure).enabled = true := by
  simp [step, cutoff, countStep]; omega

@[utf16_audit]
theorem threshold_reached_without_confirmation (h : Nat) (hh : 1 ≤ h) :
    (step (some h) (step (some h) ⟨h-1,true⟩ .neutral) .retryableFailure).enabled = false := by
  simp [step,cutoff,countStep]; omega

@[utf16_audit]
theorem unlimited_failures_do_not_disable (n : Nat) :
    (step none ⟨n,true⟩ .retryableFailure).enabled = true := rfl

-- Finite counter representation: saturating is equivalent to an unbounded
-- streak for cutoff values within the representation's range.
def represented (cap n : Nat) : Nat := min n cap

@[utf16_audit]
theorem represented_threshold_equivalence (cap n h : Nat) (hh : h ≤ cap) :
    h ≤ represented cap n ↔ h ≤ n := by
  simp [represented, Nat.le_min, hh]

@[utf16_audit]
theorem represented_failure_step (cap n : Nat) :
    represented cap (represented cap n + 1) = represented cap (n + 1) := by
  unfold represented
  omega

@[utf16_audit]
theorem represented_confirmation_step (cap n : Nat) (o : ConfirmationOrigin) :
    represented cap (countStep (represented cap n) (.confirmed o)) = 0 := by
  simp [represented,countStep]

-- External witness: both final failures occur, only the genuine confirmation
-- leaves a subsequent fresh preview admissible. Compare against this contract,
-- not merely the other limiter.
#guard (step (some 2) (step (some 2) ⟨1,true⟩ (.confirmed .beforePermit)) .retryableFailure).enabled
#guard (step (some 2) (step (some 2) ⟨1,true⟩ (.confirmed .afterPermit)) .retryableFailure).enabled
#guard !(step (some 2) (step (some 2) ⟨1,true⟩ .neutral) .retryableFailure).enabled
#guard (step (some 3) (step (some 3) ⟨2,true⟩ (.confirmed .backend)) .retryableFailure).enabled
#guard !(step (some 3) (step (some 3) ⟨2,true⟩ .neutral) .retryableFailure).enabled

end Teloxide.DrafterFailureStreak
