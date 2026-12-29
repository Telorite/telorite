import Spec.AxiomAudit

namespace Teloxide.OutboxHeartbeat

/-- Only an existing candidate that survives runtime timer rounding is
    admissible. Preserve its identity, never substitute a shorter deadline.
    The instant and rounding checks are external platform operations. -/
def admit {α : Type} : Option α → Bool → Option α
  | some deadline, true => some deadline
  | _, _ => none

/-- A confirmed terminal result (success or rejection) is authoritative.
    With no reply, preserve the original renewal failure. -/
def terminalOutcome {α : Type} (reply : Option α) (renewalFailure : α) : α :=
  reply.getD renewalFailure

/-- The runtime may invoke the executor only when the acknowledged fencing
    identity still matches the claim and both wall and local elapsed
    deadlines permit execution.
    A successful historical store operation alone is not admission. -/
def executorAdmitted (sameFence wallUnexpired localUnexpired : Bool) : Bool :=
  if sameFence then
    if wallUnexpired then localUnexpired else false
  else false

@[utf16_audit]
theorem executor_admission_requires_fresh_fence (sameFence wallUnexpired localUnexpired : Bool) :
    executorAdmitted sameFence wallUnexpired localUnexpired = true →
      sameFence = true ∧ wallUnexpired = true ∧ localUnexpired = true := by
  cases sameFence <;> cases wallUnexpired <;> cases localUnexpired <;>
    intro h <;> first | exact ⟨rfl, rfl, rfl⟩ | cases h

/-- A poll sample can preserve a confirmed interval only when the interval
    is already open and neither deadline has reached expiry. No sample,
    including an apparent wall-clock recovery, can reopen a closed interval.
    A valid renewal starts a new interval at the separate runtime boundary. -/
def executorPollRetained (previouslyOpen wallUnexpired localUnexpired : Bool) : Bool :=
  if previouslyOpen then
    match wallUnexpired, localUnexpired with
    | true, true => true
    | _, _ => false
  else false

@[utf16_audit]
theorem executor_poll_retained_iff (previouslyOpen wallUnexpired localUnexpired : Bool) :
    executorPollRetained previouslyOpen wallUnexpired localUnexpired = true ↔
      previouslyOpen = true ∧ wallUnexpired = true ∧ localUnexpired = true := by
  cases previouslyOpen <;> cases wallUnexpired <;> cases localUnexpired <;> decide

@[utf16_audit]
theorem executor_poll_closed_interval_is_sticky (wallUnexpired localUnexpired : Bool) :
    executorPollRetained false wallUnexpired localUnexpired = false := by rfl

end Teloxide.OutboxHeartbeat
