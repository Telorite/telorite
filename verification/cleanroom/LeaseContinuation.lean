import Lean

/- Independent temporal model of a local cooperative operation owner.
   Derived from the requested continuation contract, not production code.
   One logical monotonic time; a successful renewal mutation and its
   observation are separate. A local poll is not a remote delivery event.
   Remote ownership changes only at expired remote lease, and acknowledgements
   are authentic. The abstraction intentionally does not implement Tokio. -/
set_option autoImplicit false

namespace LeaseContinuation

inductive Phase where
  | ready | running | terminal
  deriving DecidableEq, Repr

structure State where
  now : Nat
  epoch : Nat
  expiry : Nat
  workerEpoch : Nat
  confirmed : Nat
  ackEpoch : Nat
  ackUntil : Nat
  phase : Phase
  polls : Nat
  deriving DecidableEq, Repr

def initial : State := ⟨0, 1, 5, 1, 5, 0, 0, .ready, 0⟩

def locallyLive (s : State) : Prop := s.now < s.confirmed

def Inv (s : State) : Prop :=
  (locallyLive s → s.workerEpoch = s.epoch ∧ s.confirmed ≤ s.expiry) ∧
  (s.now < s.ackUntil → s.ackEpoch = s.epoch ∧ s.ackUntil ≤ s.expiry)

-- The observable local effect of a poll is a count, not a remote output.
-- A pending acknowledgement does not authorize local polls.
inductive Step : State → State → Prop
  | begin (s : State) (ready : s.phase = .ready) (live : locallyLive s) :
      Step s {s with phase := .running}
  | poll (s : State) (running : s.phase = .running) (live : locallyLive s) :
      Step s {s with polls := s.polls + 1}
  | tick (s : State) (t : Nat) (monotone : s.now ≤ t) :
      Step s {s with now := t}
  | remoteRenew (s : State) (deadline : Nat)
      (owner : s.workerEpoch = s.epoch) (live : s.now < s.expiry)
      (extend : s.expiry ≤ deadline) :
      Step s {s with expiry := deadline, ackEpoch := s.epoch, ackUntil := deadline}
  | receive (s : State) (same : s.ackEpoch = s.workerEpoch)
      (fresh : s.now < s.ackUntil) :
      Step s {s with confirmed := s.ackUntil, ackUntil := 0}
  | reclaim (s : State) (deadline : Nat)
      (expired : s.expiry ≤ s.now) (newLive : s.now < deadline) :
      Step s {s with epoch := s.epoch + 1, expiry := deadline}
  | loseAck (s : State) : Step s {s with ackUntil := 0}
  | terminalize (s : State) : Step s {s with phase := .terminal}

inductive Reach : State → Prop
  | init : Reach initial
  | next {s t : State} : Reach s → Step s t → Reach t

theorem initOK : Inv initial := by simp [Inv, locallyLive, initial]

theorem preserves (s t : State) (hi : Inv s) (h : Step s t) : Inv t := by
  cases h with
  | begin ready live => exact hi
  | poll running live => exact hi
  | tick next monotone =>
    simp only [Inv, locallyLive] at hi ⊢
    exact ⟨fun fresh => hi.1 (by omega), fun fresh => hi.2 (by omega)⟩
  | remoteRenew deadline owner live extend =>
    simp only [Inv, locallyLive] at hi ⊢
    constructor
    · intro fresh
      obtain ⟨e,b⟩ := hi.1 fresh
      exact ⟨e, by omega⟩
    · intro _
      exact ⟨True.intro, Nat.le_refl _⟩
  | receive same fresh =>
    simp only [Inv, locallyLive] at hi ⊢
    constructor
    · intro live
      obtain ⟨e,b⟩ := hi.2 live
      exact ⟨same.symm.trans e,b⟩
    · intro impossible
      omega
  | reclaim deadline expired newLive =>
    simp only [Inv, locallyLive] at hi ⊢
    constructor
    · intro live
      obtain ⟨_,b⟩ := hi.1 live
      omega
    · intro live
      obtain ⟨_,b⟩ := hi.2 live
      omega
  | loseAck =>
    simp only [Inv, locallyLive] at hi ⊢
    exact ⟨hi.1, by omega⟩
  | terminalize => exact hi

theorem reachableInvariant (s : State) (h : Reach s) : Inv s := by
  induction h with
  | init => exact initOK
  | next _ step ih => exact preserves _ _ ih step

-- Polling is the sole transition increasing the count; this proves all
-- increments require an active local owner with a confirmed live deadline.
theorem pollRequiresConfirmation (s t : State) (h : Step s t)
    (increase : s.polls < t.polls) :
    s.phase = .running ∧ locallyLive s := by
  cases h <;> simp_all [locallyLive]

theorem reachablePollOwnsRemoteLease (s t : State) (r : Reach s)
    (h : Step s t) (increase : s.polls < t.polls) :
    s.workerEpoch = s.epoch ∧ s.now < s.expiry := by
  have live := (pollRequiresConfirmation s t h increase).2
  obtain ⟨epoch,bound⟩ := (reachableInvariant s r).1 live
  exact ⟨epoch, by unfold locallyLive at live; omega⟩

theorem expiryBlocksPoll (s t : State) (h : Step s t)
    (expired : s.confirmed ≤ s.now) : ¬ s.polls < t.polls := by
  intro inc
  have live := (pollRequiresConfirmation s t h inc).2
  unfold locallyLive at live
  omega

theorem terminalBlocksPoll (s t : State) (h : Step s t)
    (terminal : s.phase = .terminal) : ¬ s.polls < t.polls := by
  intro inc
  have running := (pollRequiresConfirmation s t h inc).1
  simp [terminal] at running

theorem terminalSticky (s t : State) (h : Step s t)
    (terminal : s.phase = .terminal) : t.phase = .terminal := by
  cases h <;> simp_all

theorem renewalMutationDoesNotGrantLocalTime (s : State) (deadline : Nat) :
    ({s with expiry := deadline, ackEpoch := s.epoch, ackUntil := deadline} : State).confirmed = s.confirmed := rfl

theorem lossDoesNotGrantLocalTime (s : State) :
    ({s with ackUntil := 0} : State).confirmed = s.confirmed := rfl

theorem timeDoesNotGrantLocalTime (s : State) (t : Nat) :
    ({s with now := t} : State).confirmed = s.confirmed := rfl

theorem staleOwnerCannotPoll (s t : State) (r : Reach s) (h : Step s t)
    (stale : s.workerEpoch ≠ s.epoch) : ¬ s.polls < t.polls := by
  intro inc
  exact stale (reachablePollOwnsRemoteLease s t r h inc).1

-- The old local deadline cannot grow without receiving a confirmation.
-- Other steps may change storage ownership or deadline but not local time grant.
theorem confirmationIncreaseRequiresReceipt (s t : State)
    (h : Step s t) (inc : s.confirmed < t.confirmed) :
    s.ackEpoch = s.workerEpoch ∧ s.now < s.ackUntil ∧ t.confirmed = s.ackUntil := by
  cases h <;> simp_all

-- Without a newly adopted confirmation, arbitrary finite sequences of steps
-- after local expiry cannot resume polling. Receipt processing may continue;
-- receipts which do not move the confirmed deadline are harmless here.
theorem timeMonotone (s t : State) (h : Step s t) : s.now ≤ t.now := by
  cases h <;> simp_all

theorem pollsEqualAtExpiry (s t : State) (h : Step s t)
    (expired : s.confirmed ≤ s.now) : t.polls = s.polls := by
  cases h <;> simp_all [locallyLive] <;> omega

inductive NoNewConfirmation : State → State → Prop
  | init (s : State) : NoNewConfirmation s s
  | next {s m t : State} : NoNewConfirmation s m → Step m t →
      t.confirmed ≤ m.confirmed → NoNewConfirmation s t

theorem expiredIntervalNoPoll (s t : State) (trace : NoNewConfirmation s t)
    (expired : s.confirmed ≤ s.now) :
    t.polls = s.polls ∧ t.confirmed ≤ t.now := by
  induction trace with
  | init => exact ⟨rfl,expired⟩
  | next _ step nonincrease ih =>
    obtain ⟨count,stillExpired⟩ := ih
    have same := pollsEqualAtExpiry _ _ step stillExpired
    have time := timeMonotone _ _ step
    exact ⟨same.trans count, by omega⟩

#print axioms timeMonotone
#print axioms pollsEqualAtExpiry
#print axioms expiredIntervalNoPoll
#print axioms initOK
#print axioms preserves
#print axioms reachableInvariant
#print axioms pollRequiresConfirmation
#print axioms reachablePollOwnsRemoteLease
#print axioms expiryBlocksPoll
#print axioms terminalBlocksPoll
#print axioms terminalSticky
#print axioms renewalMutationDoesNotGrantLocalTime
#print axioms lossDoesNotGrantLocalTime
#print axioms timeDoesNotGrantLocalTime
#print axioms staleOwnerCannotPoll
#print axioms confirmationIncreaseRequiresReceipt

end LeaseContinuation
