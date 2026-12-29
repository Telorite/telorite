import Init

/- Source-blind F11: primary terminal call and evidence.
   F12: actual response-observation time, not readiness time.
   No claim about physical external effects or Rust/Tokio refinement. -/
namespace PrimaryCutoff

inductive Certainty where
  | notAttempted | knownRejected | knownEffect | unknown
  deriving DecidableEq, Repr

structure Evidence where
  unresolved : Nat
  rejected : Bool
  effectKnown : Bool
  deriving DecidableEq, Repr

def classify (e : Evidence) : Certainty :=
  if e.unresolved != 0 then .unknown
  else if e.effectKnown then .knownEffect
  else if e.rejected then .knownRejected
  else .notAttempted

-- Known rejection here needs a separate no-effect evidence premise;
-- generic observed backend/store Err is not sufficient.
def knownNoEffect (e : Evidence) : Bool :=
  e.unresolved == 0 && !e.effectKnown

inductive Permit where
  | absent | unused | started | completed
  deriving DecidableEq, Repr

structure CutDecision where
  permit : Permit
  starts : Nat
  noRequestCompletions : Nat
  evidence : Evidence
  deriving DecidableEq, Repr

def decide (p : Permit) (cutoffReached : Bool) (e : Evidence) : CutDecision :=
  match p, cutoffReached with
  | .unused, true => ⟨.completed, 0, 1, e⟩
  | .unused, false =>
    ⟨.started, 1, 0, { e with unresolved := e.unresolved + 1 }⟩
  | _, _ => ⟨p, 0, 0, e⟩

theorem deadline_unused_no_start (e : Evidence) :
    (decide .unused true e).starts = 0 := rfl

theorem deadline_unused_one_completion (e : Evidence) :
    (decide .unused true e).noRequestCompletions = 1 ∧
    (decide .unused true e).permit = .completed := ⟨rfl, rfl⟩

theorem repeated_deadline_no_second_completion (e : Evidence) :
    (decide (decide .unused true e).permit true e).noRequestCompletions = 0 := rfl

theorem cutoff_preserves_history (p : Permit) (e : Evidence) :
    (decide p true e).evidence = e := by cases p <;> rfl

theorem no_history_is_not_attempted :
    classify (decide .unused true ⟨0, false, false⟩).evidence = .notAttempted := rfl

theorem known_rejection_preserved :
    classify (decide .unused true ⟨0, true, false⟩).evidence = .knownRejected := rfl

theorem unresolved_sticky (p : Permit) (n : Nat) (r k : Bool) :
    classify (decide p true ⟨n+1, r, k⟩).evidence = .unknown := by
  cases p <;> simp [decide, classify]

theorem actual_start_is_unresolved (e : Evidence) :
    classify (decide .unused false e).evidence = .unknown := by
  simp [decide, classify]

theorem unknown_disallows_known_no_effect_cleanup (n : Nat) (r k : Bool) :
    knownNoEffect ⟨n+1, r, k⟩ = false := by simp [knownNoEffect]

/-- Receipt adapter may resolve exactly one known matching unresolved request.
    An unrelated response resolves none. Identity and effect classification
    are external premises; a typed Err alone does not establish no effect. -/
def resolveKnown (e : Evidence) (matching knownEffect : Bool) : Evidence :=
  if matching && e.unresolved != 0 then
    { unresolved := e.unresolved - 1
      rejected := e.rejected || !knownEffect
      effectKnown := e.effectKnown || knownEffect }
  else e

theorem unrelated_receipt_preserves (e : Evidence) (k : Bool) :
    resolveKnown e false k = e := rfl

end PrimaryCutoff

namespace ObservationClock

-- Scope: an already-issued terminal write, after renewal failure.
-- readyAt is included only to show it cannot authorize a late observation.
def usableAt (originalCutoff sampledObservation _readyAt : Nat)
    (issued sameWrite typedReply : Bool) : Bool :=
  issued && sameWrite && typedReply && decide (sampledObservation <= originalCutoff)

theorem readiness_cannot_change_observation (c observed r1 r2 : Nat)
    (issued sameWrite typedReply : Bool) :
    usableAt c observed r1 issued sameWrite typedReply =
    usableAt c observed r2 issued sameWrite typedReply := rfl

theorem actual_late_even_if_ready_early (c observed ready : Nat)
    (h : c < observed) :
    usableAt c observed ready true true true = false := by
  simp [usableAt, Nat.not_le_of_lt h]

theorem actual_equal_observation_admitted (c ready : Nat) :
    usableAt c c ready true true true = true := by simp [usableAt]

-- Ready-before / observed-after versus actual equality.
example : usableAt 10 11 9 true true true = false := rfl
example : usableAt 10 10 9 true true true = true := rfl

end ObservationClock

#print axioms PrimaryCutoff.deadline_unused_no_start
#print axioms PrimaryCutoff.deadline_unused_one_completion
#print axioms PrimaryCutoff.repeated_deadline_no_second_completion
#print axioms PrimaryCutoff.cutoff_preserves_history
#print axioms PrimaryCutoff.no_history_is_not_attempted
#print axioms PrimaryCutoff.known_rejection_preserved
#print axioms PrimaryCutoff.unresolved_sticky
#print axioms PrimaryCutoff.actual_start_is_unresolved
#print axioms PrimaryCutoff.unknown_disallows_known_no_effect_cleanup
#print axioms PrimaryCutoff.unrelated_receipt_preserves
#print axioms ObservationClock.readiness_cannot_change_observation
#print axioms ObservationClock.actual_late_even_if_ready_early
#print axioms ObservationClock.actual_equal_observation_admitted
