import Init

/- Source-blind A4/B4 abstract transitions. Identity and linearization
   premises must be independently checked at the runtime boundary. -/
namespace ObserverInstallation

inductive Request where
  | clear
  | install (factoryResult : Option Nat)
  deriving DecidableEq, Repr

structure State where
  observer : Option Nat
  queue : Nat -- opaque projection, not a count or process identifier
  deriving DecidableEq, Repr

def transition (s : State) (r : Request) : State :=
  match r with
  | .clear => { s with observer := none }
  | .install none => s
  | .install (some newObserver) => { s with observer := some newObserver }

theorem clear_resets (s : State) :
    (transition s .clear).observer = none := rfl

theorem failed_install_preserves (s : State) :
    transition s (.install none) = s := rfl

theorem successful_install_replaces (s : State) (newObserver : Nat) :
    (transition s (.install (some newObserver))).observer = some newObserver := rfl

theorem unrelated_queue_unchanged (s : State) (r : Request) :
    (transition s r).queue = s.queue := by
  cases r with
  | clear => rfl
  | install result => cases result <;> rfl

end ObserverInstallation

namespace RevisionAcknowledgement

structure Source where
  revision : Nat
  dirty : Bool
  failed : Bool
  deriving DecidableEq, Repr

/-- sameSegment is a trusted identity premise, not inferred from equal
    scalar revision ordinals. This function only acknowledges a receipt. -/
def acknowledge (s : Source) (sameSegment : Bool) (revision : Nat) : Source :=
  if !s.failed && sameSegment && revision == s.revision then
    { s with dirty := false }
  else s

theorem failed_sticky (s : Source) (sameSegment : Bool) (revision : Nat)
    (h : s.failed = true) :
    acknowledge s sameSegment revision = s := by
  simp [acknowledge, h]

theorem other_segment_unchanged (s : Source) (revision : Nat) :
    acknowledge s false revision = s := by
  simp [acknowledge]

theorem unequal_revision_unchanged (s : Source) (sameSegment : Bool)
    (revision : Nat) (h : revision ≠ s.revision) :
    acknowledge s sameSegment revision = s := by
  simp [acknowledge, h]

theorem old_revision_unchanged (s : Source) (sameSegment : Bool)
    (revision : Nat) (h : revision < s.revision) :
    acknowledge s sameSegment revision = s :=
  unequal_revision_unchanged s sameSegment revision (Nat.ne_of_lt h)

theorem future_revision_unchanged (s : Source) (sameSegment : Bool)
    (revision : Nat) (h : s.revision < revision) :
    acknowledge s sameSegment revision = s :=
  unequal_revision_unchanged s sameSegment revision (Ne.symm (Nat.ne_of_lt h))

theorem current_live_ack_clears (s : Source) (h : s.failed = false) :
    (acknowledge s true s.revision).dirty = false := by
  simp [acknowledge, h]

theorem acknowledgement_does_not_change_revision_or_failed
    (s : Source) (sameSegment : Bool) (revision : Nat) :
    (acknowledge s sameSegment revision).revision = s.revision ∧
    (acknowledge s sameSegment revision).failed = s.failed := by
  unfold acknowledge
  split <;> exact ⟨rfl, rfl⟩

end RevisionAcknowledgement

#print axioms ObserverInstallation.clear_resets
#print axioms ObserverInstallation.failed_install_preserves
#print axioms ObserverInstallation.successful_install_replaces
#print axioms ObserverInstallation.unrelated_queue_unchanged
#print axioms RevisionAcknowledgement.failed_sticky
#print axioms RevisionAcknowledgement.other_segment_unchanged
#print axioms RevisionAcknowledgement.unequal_revision_unchanged
#print axioms RevisionAcknowledgement.old_revision_unchanged
#print axioms RevisionAcknowledgement.future_revision_unchanged
#print axioms RevisionAcknowledgement.current_live_ack_clears
#print axioms RevisionAcknowledgement.acknowledgement_does_not_change_revision_or_failed
