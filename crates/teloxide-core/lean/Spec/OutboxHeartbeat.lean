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

end Teloxide.OutboxHeartbeat
