import Std
namespace RefreshContract

inductive Phase
  | ready | requesting | backoff (untilTime : Nat) | terminal
  deriving DecidableEq, BEq, Repr

structure State where
  now : Nat
  lastConfirmed : Nat
  interval : Nat
  mandatoryRefresh : Bool
  contentEqual : Bool
  phase : Phase
  deriving DecidableEq, BEq, Repr

def due (s : State) : Prop :=
  s.mandatoryRefresh = true ∧ s.lastConfirmed + s.interval ≤ s.now

def needsWork (s : State) : Prop := due s ∨ s.contentEqual = false

inductive Outcome
  | skipEqual | backendStarted | explicitBackoff (deadline : Nat) | terminal
  deriving DecidableEq, BEq, Repr

/-- Bounded local decision cut. 'backendStarted' represents external evidence
of a real request start, not merely creation/enqueue of a future. A cooperative
runtime must eventually reach one such cut; liveness is not derived here. -/
inductive Decide : State → Outcome → State → Prop where
  | skip (s : State) (ready : s.phase = .ready) (equal : s.contentEqual = true)
      (notDue : ¬ due s) : Decide s .skipEqual s
  | request (s : State) (ready : s.phase = .ready) (work : needsWork s) :
      Decide s .backendStarted {s with phase := .requesting}
  | defer (s : State) (deadline : Nat) (ready : s.phase = .ready)
      (work : needsWork s) (future : s.now < deadline) :
      Decide s (.explicitBackoff deadline) {s with phase := .backoff deadline}
  | terminate (s : State) (ready : s.phase = .ready) (work : needsWork s) :
      Decide s .terminal {s with phase := .terminal}

theorem equalSkipNeedsNoRefresh {s t : State} (h : Decide s .skipEqual t) :
    s.contentEqual = true ∧ ¬ due s ∧ t = s := by cases h; simp_all

theorem dueCannotSkip {s t : State} (h : due s) :
    ¬ Decide s .skipEqual t := by
  intro step
  exact (equalSkipNeedsNoRefresh step).2.1 h

theorem dueEqualStillNeedsWork (s : State) (h : due s) (_equal : s.contentEqual = true) :
    needsWork s := Or.inl h

/-- Each resolved due watchdog cut makes one of three meaningful transitions;
no completed watchdog cut can consume its budget through a state-preserving
local no-op. No claim that an external scheduler actually produces the cut. -/
theorem dueDecisionProgress {s t : State} {o : Outcome} (h : due s)
    (step : Decide s o t) :
    (o = .backendStarted ∧ t.phase = .requesting) ∨
    (∃ d, o = .explicitBackoff d ∧ s.now < d ∧ t.phase = .backoff d) ∨
    (o = .terminal ∧ t.phase = .terminal) := by
  cases step with
  | skip _ _ hn => exact False.elim (hn h)
  | request => simp
  | defer d _ _ hd => exact Or.inr (Or.inl ⟨d,rfl,hd,rfl⟩)
  | terminate => simp

/-- The abstract decision relation is non-vacuous: positive deferral is
an available explicit resolution. Real policy/clock scheduling still must
produce a decision; this is not a fairness or wall-clock theorem. -/
theorem dueReadyCanResolve (s : State) (ready : s.phase = .ready) (h : due s) :
    ∃ t, Decide s (.explicitBackoff (s.now+1)) t :=
  ⟨_, Decide.defer s (s.now+1) ready (Or.inl h) (by omega)⟩

theorem dueDecisionChangesPhase {s t : State} {o : Outcome} (h : due s)
    (step : Decide s o t) : t.phase ≠ s.phase := by
  cases step <;> simp_all

theorem decisionRequiresReady {s t : State} {o : Outcome} (h : Decide s o t) :
    s.phase = .ready := by cases h <;> assumption

theorem dueNoSecondImmediateCut {s t q : State} {o o' : Outcome}
    (dueNow : due s) (first : Decide s o t) : ¬ Decide t o' q := by
  intro second
  have changed := dueDecisionChangesPhase dueNow first
  exact changed ((decisionRequiresReady second).trans (decisionRequiresReady first).symm)

theorem decisionsDontInventConfirmation {s t : State} {o : Outcome}
    (h : Decide s o t) : t.lastConfirmed = s.lastConfirmed := by cases h <;> rfl

inductive Feedback
  | confirmed | retry (deadline : Nat) | uncertain (deadline : Nat) | failedTerminal
  deriving DecidableEq, BEq, Repr

/-- Only confirmed transport feedback advances the refresh base.
Uncertain/failure paths retain old confirmation and must explicitly defer
or terminate, not masquerade as a successful refresh. -/
inductive Receive : State → Feedback → State → Prop where
  | confirm (s : State) (inFlight : s.phase = .requesting)
      (positive : 0 < s.interval) (clock : s.lastConfirmed ≤ s.now) :
      Receive s .confirmed {s with lastConfirmed := s.now, phase := .ready}
  | retry (s : State) (deadline : Nat) (inFlight : s.phase = .requesting)
      (future : s.now < deadline) :
      Receive s (.retry deadline) {s with phase := .backoff deadline}
  | uncertain (s : State) (deadline : Nat) (inFlight : s.phase = .requesting)
      (future : s.now < deadline) :
      Receive s (.uncertain deadline) {s with phase := .backoff deadline}
  | fail (s : State) (inFlight : s.phase = .requesting) :
      Receive s .failedTerminal {s with phase := .terminal}

theorem onlyConfirmationMovesBase {s t : State} {f : Feedback}
    (h : Receive s f t) (different : s.lastConfirmed ≠ t.lastConfirmed) :
    f = .confirmed ∧ t.lastConfirmed = s.now := by cases h <;> simp_all

theorem confirmedClearsDue {s t : State} (h : Receive s .confirmed t) :
    ¬ due t := by cases h; simp [due]; omega

theorem uncertainRetainsBase {s t : State} {d : Nat} (h : Receive s (.uncertain d) t) :
    t.lastConfirmed = s.lastConfirmed ∧ s.now < d ∧ t.phase = .backoff d := by
  cases h; simp_all

/-- Time and wake are external steps. A backoff can only wake once its
positive deadline is reached; no same-instant repeated watchdog consumption. -/
inductive Timer : State → State → Prop where
  | tick (s : State) (n : Nat) (future : s.now ≤ n) :
      Timer s {s with now := n}
  | wake (s : State) (deadline : Nat) (parked : s.phase = .backoff deadline)
      (elapsed : deadline ≤ s.now) :
      Timer s {s with phase := .ready}

theorem noEarlyBackoffWake {s t : State} {d : Nat}
    (parked : s.phase = .backoff d) (before : s.now < d) (h : Timer s t) :
    t.phase = .backoff d := by
  cases h with
  | tick => exact parked
  | wake deadline hp he =>
    have eq : d = deadline := by simpa [parked] using hp
    omega

theorem timerNeverChangesConfirmation {s t : State} (h : Timer s t) :
    t.lastConfirmed = s.lastConfirmed := by cases h <;> rfl

theorem timerMonotone {s t : State} (h : Timer s t) : s.now ≤ t.now := by cases h <;> simp_all

#print axioms equalSkipNeedsNoRefresh
#print axioms dueCannotSkip
#print axioms dueEqualStillNeedsWork
#print axioms dueDecisionProgress
#print axioms dueReadyCanResolve
#print axioms dueDecisionChangesPhase
#print axioms decisionRequiresReady
#print axioms dueNoSecondImmediateCut
#print axioms decisionsDontInventConfirmation
#print axioms onlyConfirmationMovesBase
#print axioms confirmedClearsDue
#print axioms uncertainRetainsBase
#print axioms noEarlyBackoffWake
#print axioms timerNeverChangesConfirmation
#print axioms timerMonotone
end RefreshContract
