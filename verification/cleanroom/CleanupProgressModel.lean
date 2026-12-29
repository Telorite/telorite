/- Independent abstract request lifecycle. No Rust source or generated bindings.
   A typed context serializes callback invocation, and a known response resolves
   only the current request. Admission waiting starts no request. An unknown
   response is retained across subsequent unrelated cleanup requests. -/
namespace CleanupProgress

inductive Stage where
  | idle
  | waiting
  | active
  deriving DecidableEq, Repr

structure State where
  historicalUnknown : Bool
  stage : Stage
  deriving DecidableEq, Repr

/-- Independent semantic projection of unresolved external effects. -/
def unresolved (s : State) : Bool :=
  s.historicalUnknown || (s.stage == .active)

def awaitAdmission (old : Bool) : State := ⟨old, .waiting⟩
def callbackStarted (old : Bool) : State := ⟨old, .active⟩
def resolvedKnown (old : Bool) : State := ⟨old, .idle⟩
def resolvedUnknown : State := ⟨true, .idle⟩

/-- Legacy callbacks without typed evidence remain conservatively unknown. -/
def deadlineUnknown : Option State → Bool
  | none => true
  | some s => unresolved s

/-- Waiting alone cannot introduce uncertainty. -/
theorem waiting_only (old : Bool) : unresolved (awaitAdmission old) = old := by
  cases old <;> rfl

/-- Actual invocation creates uncertainty before a known response. -/
theorem active_unknown (old : Bool) : unresolved (callbackStarted old) = true := by
  cases old <;> rfl

/-- Known response resolves the current request only. -/
theorem known_preserves_prior (old : Bool) : unresolved (resolvedKnown old) = old := by
  cases old <;> rfl

theorem unknown_sticky : unresolved resolvedUnknown = true := rfl

theorem later_known_does_not_clear_prior :
    unresolved (resolvedKnown (unresolved resolvedUnknown)) = true := rfl

theorem later_wait_does_not_clear_prior :
    unresolved (awaitAdmission (unresolved resolvedUnknown)) = true := rfl

theorem first_known_then_waiting :
    deadlineUnknown (some (awaitAdmission (unresolved (resolvedKnown false)))) = false := rfl

theorem first_known_then_started :
    deadlineUnknown (some (callbackStarted (unresolved (resolvedKnown false)))) = true := rfl

theorem legacy_unknown : deadlineUnknown none = true := rfl

end CleanupProgress

#print axioms CleanupProgress.waiting_only
#print axioms CleanupProgress.active_unknown
#print axioms CleanupProgress.known_preserves_prior
#print axioms CleanupProgress.unknown_sticky
#print axioms CleanupProgress.later_known_does_not_clear_prior
#print axioms CleanupProgress.later_wait_does_not_clear_prior
#print axioms CleanupProgress.first_known_then_waiting
#print axioms CleanupProgress.first_known_then_started
#print axioms CleanupProgress.legacy_unknown
