import Lean

/- Reference policy for a local executor, from the acknowledged lease contract.
   A separate store response admits a new interval. Polling samples can
   observe either clock invalid, and wall time can later move backwards.
   This does not model effects already started, crashes, or remote fencing. -/
namespace ExecutorPolling

inductive Event where
  | sample (wallLive elapsedLive : Bool)
  | validRenewal
  | invalidRenewal
  deriving DecidableEq

def step (openInterval : Bool) : Event → Bool
  | .sample wallLive elapsedLive => openInterval && wallLive && elapsedLive
  | .validRenewal => true
  | .invalidRenewal => false

def canPoll (openInterval wallLive elapsedLive : Bool) : Bool :=
  step openInterval (.sample wallLive elapsedLive)

def run (openInterval : Bool) : List Event → Bool
  | [] => openInterval
  | event :: rest => run (step openInterval event) rest

theorem livePollRequiresAll (openInterval wallLive elapsedLive : Bool) :
    canPoll openInterval wallLive elapsedLive = true ↔
      openInterval = true ∧ wallLive = true ∧ elapsedLive = true := by
  cases openInterval <;> cases wallLive <;> cases elapsedLive <;> decide

theorem closedStaysClosedUnlessRenewed (event : Event)
    (notRenewed : event ≠ .validRenewal) :
    step false event = false := by
  cases event with
  | sample w e => rfl
  | validRenewal => exact False.elim (notRenewed rfl)
  | invalidRenewal => rfl

theorem closedTraceStaysClosed (events : List Event)
    (notRenewed : Event.validRenewal ∉ events) :
    run false events = false := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    have hEvent : event ≠ Event.validRenewal := by
      intro h
      apply notRenewed
      simp [h]
    have hRest : Event.validRenewal ∉ rest := by
      intro h
      apply notRenewed
      simp [h]
    change run (step false event) rest = false
    rw [closedStaysClosedUnlessRenewed event hEvent]
    exact ih hRest

theorem afterObservedWallExpiryRollbackDoesNotResume (rest : List Event)
    (notRenewed : Event.validRenewal ∉ rest) :
    run true (.sample false true :: rest) = false := by
  exact closedTraceStaysClosed rest notRenewed

theorem afterObservedElapsedExpiryDoesNotResume (rest : List Event)
    (notRenewed : Event.validRenewal ∉ rest) :
    run true (.sample true false :: rest) = false := by
  exact closedTraceStaysClosed rest notRenewed

theorem freshRenewalRestoresOnlyLivePoll (old wallLive elapsedLive : Bool) :
    run old [.validRenewal, .sample wallLive elapsedLive] = true ↔
      wallLive = true ∧ elapsedLive = true := by
  cases old <;> cases wallLive <;> cases elapsedLive <;> decide

#print axioms livePollRequiresAll
#print axioms closedStaysClosedUnlessRenewed
#print axioms closedTraceStaysClosed
#print axioms afterObservedWallExpiryRollbackDoesNotResume
#print axioms afterObservedElapsedExpiryDoesNotResume
#print axioms freshRenewalRestoresOnlyLivePoll

end ExecutorPolling
