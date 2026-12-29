-- Independent model of observable operation feedback ownership.  A key identifies
-- an operation-local scope and duration.  A completion *receipt* is issued only
-- by the actual owning permit after its completion boundary, never by a
-- limiter capability declaration or context admission alone.
namespace CleanupFeedbackOwnership
abbrev Key := Nat × Nat
abbrev Receipts := Key → Nat

def empty : Receipts := fun _ => 0

def record (r : Receipts) (k : Key) (actualCompletedOwner : Bool) : Receipts :=
  fun q => if actualCompletedOwner && decide (q = k) then r q + 1 else r q

def consume (r : Receipts) (k : Key) : Bool × Receipts :=
  (decide (0 < r k), fun q => if q = k then r q - 1 else r q)

def directNeeded (r : Receipts) (k : Key) : Bool := !(consume r k).1

theorem capabilityWithoutCompletionDoesNotSuppress (k : Key) :
  directNeeded (record empty k false) k = true := by
  simp [directNeeded, consume, record, empty]

theorem actualCompletionSuppressesMatchingOnly (k : Key) :
  directNeeded (record empty k true) k = false := by
  simp [directNeeded, consume, record, empty]

theorem anotherScopeOrDurationCannotSuppress (k q : Key) (different : q ≠ k) :
  directNeeded (record empty k true) q = true := by
  simp [directNeeded, consume, record, empty, different]

theorem receiptConsumedOnce (k : Key) :
  directNeeded (consume (record empty k true) k).2 k = true := by
  simp [directNeeded, consume, record, empty]

theorem differentObservationPreservesReceipt (r : Receipts) (k q : Key) (different : q ≠ k) :
  (consume r k).2 q = r q := by simp [consume, different]

theorem eachObservationDecrementsOnlyItsOwnReceipt (r : Receipts) (k : Key) :
  (consume r k).2 k = r k - 1 := by simp [consume]

theorem exactlyOneObservationalOwner (r : Receipts) (k : Key) :
  (if (consume r k).1 then 1 else 0) + (if directNeeded r k then 1 else 0) = 1 := by
  unfold directNeeded
  cases (consume r k).1 <;> decide

-- Independently distinguish attempts even when they report the same key.
abbrev Attempts := Nat → Receipts

def recordAt (r : Attempts) (attempt : Nat) (k : Key) (actualOwner : Bool) : Attempts :=
  fun q => if q = attempt then record (r q) k actualOwner else r q

def consumeAt (r : Attempts) (attempt : Nat) (k : Key) : Attempts :=
  fun q => if q = attempt then (consume (r q) k).2 else r q

theorem differentAttemptIgnoresReceipt (r : Attempts) (attempt other : Nat) (k : Key)
    (distinct : other ≠ attempt) :
    (recordAt r attempt k true) other k = r other k := by
  simp [recordAt, distinct]

theorem differentAttemptPreservesReceipt (r : Attempts) (attempt other : Nat) (k q : Key)
    (distinct : other ≠ attempt) :
    consumeAt r attempt k other q = r other q := by
  simp [consumeAt, distinct]

theorem freshAttemptRequiresDirectFeedback (attempt other : Nat) (k : Key)
    (distinct : other ≠ attempt) :
    directNeeded ((recordAt (fun _ => empty) attempt k true) other) k = true := by
  simp [directNeeded, consume, recordAt, empty, distinct]

#print axioms capabilityWithoutCompletionDoesNotSuppress
#print axioms actualCompletionSuppressesMatchingOnly
#print axioms anotherScopeOrDurationCannotSuppress
#print axioms receiptConsumedOnce
#print axioms differentObservationPreservesReceipt
#print axioms eachObservationDecrementsOnlyItsOwnReceipt
#print axioms exactlyOneObservationalOwner
#print axioms differentAttemptIgnoresReceipt
#print axioms differentAttemptPreservesReceipt
#print axioms freshAttemptRequiresDirectFeedback
end CleanupFeedbackOwnership
