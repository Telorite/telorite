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

end Teloxide.OutboxHeartbeat
