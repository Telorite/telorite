import Spec.AxiomAudit

namespace Teloxide.DrafterTimerDeadline

/-- An operation can arm its own timer only with checked evidence. Its
    exact identity is preserved. An already enclosed request can instead
    use its enclosing timer. Values are opaque; this is not a clock model. -/
def choose {α : Type} : Option α → Bool → α → Option α × α
  | some deadline, true, _ => (some deadline, deadline)
  | _, _, enclosing => (none, enclosing)

/-- None is an absent enclosing deadline; some false is evidence that the
sampled deadline is still future; some true includes equality and expiry.
A ready permit is deliberately not a replacement for this clock evidence. -/
def allowStart : Option Bool → Bool
  | none => true
  | some false => true
  | some true => false

@[utf16_audit]
theorem elapsed_enclosing_denies_start : allowStart (some true) = false := rfl

@[utf16_audit]
theorem future_enclosing_allows_start : allowStart (some false) = true := rfl

@[utf16_audit]
theorem absent_enclosing_no_new_restriction : allowStart none = true := rfl

end Teloxide.DrafterTimerDeadline
