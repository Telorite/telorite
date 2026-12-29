import Handoff
open Handoff

def seed : State :=
  ⟨.waiting,.commit,true,true,some 7,7,0,.a,none,2,0,0,0,0,0,0,.none⟩
def granted : State := {seed with phase := .granted, permit := some .a, grants := 1}
def transferred : State := {granted with phase := .transferred}
def startedCut : State := {transferred with phase := .started, backendStarted := 1}
def fallbackCut : State := {granted with phase := .fallback}
def fallbackStarted : State := {fallbackCut with phase := .started, backendStarted := 1}
def cleanupGranted : State := {granted with op := .cleanup}
def cleanupTransferred : State := {cleanupGranted with phase := .transferred}
def refused : State := {cleanupGranted with phase := .terminal, permit := none, completed := 1, outcome := .preRequest .refused 2}
def afterTransferRefused : State := {cleanupTransferred with phase := .terminal, permit := none, completed := 1, outcome := .preRequest .refused 2}
def expiredGrant : State := {granted with now := 2}
def expired : State := {expiredGrant with phase := .terminal, permit := none, completed := 1, outcome := .preRequest .expired 2}
def retrying : State := {startedCut with phase := .backoff, permit := none, completed := 1, retryAt := 1, outcome := .retryAfter}
def reclassified : State := {retrying with requested := .b}
def retryTick : State := {reclassified with now := 1}
def retryWaiting : State := {retryTick with phase := .waiting, deadline := 3, attempt := 1}
def retryGranted : State := {retryWaiting with phase := .granted, permit := some .b, grants := 2}
def retryTransferred : State := {retryGranted with phase := .transferred}
def retryStarted : State := {retryTransferred with phase := .started, backendStarted := 2}
def rotated : State := {retryStarted with phase := .terminal, permit := none, completed := 2, outcome := .succeeded, generation := 1, draftId := 7}
def rejected : State := {retryStarted with phase := .terminal, permit := none, completed := 2, outcome := .rejected}
def ambiguous : State := {retryStarted with phase := .terminal, permit := none, completed := 2, outcome := .uncertain}

example : Handoff.Inv seed := by simp [Handoff.Inv,seed,held,started,bit]
example : Step seed .grant granted := Step.grant seed rfl
example : Step granted .transfer transferred := Step.transfer granted rfl rfl rfl (by decide)
example : Step transferred .start startedCut := Step.start transferred (Or.inl ⟨Or.inl rfl,rfl⟩) rfl (by decide)
example : ∀ t, ¬ Step granted .start t := by
  intro t h
  have hh := schedulerStartRequiresTransferOrFallback h rfl
  simp [granted] at hh
example : Step granted .returnFallback fallbackCut := Step.returnFallback granted (Or.inl rfl) rfl (by decide)
example : Step fallbackCut .start fallbackStarted := Step.start fallbackCut (Or.inl ⟨Or.inr rfl,rfl⟩) rfl (by decide)
example : ∀ t, ¬ Step granted (.handoffRejected .refused) t := by intro t; exact refusalOfOrdinaryCannotRefund (by decide)
example : Step cleanupGranted (.handoffRejected .refused) refused :=
  Step.handoffRejected cleanupGranted .refused (Or.inl rfl) rfl (Or.inl rfl) (by intro h; contradiction)
example : Step cleanupTransferred (.handoffRejected .refused) afterTransferRefused :=
  Step.handoffRejected cleanupTransferred .refused (Or.inr (Or.inl rfl)) rfl (Or.inl rfl) (by intro h; contradiction)
example : Step granted (.tick 2) expiredGrant := Step.tick granted 2 (by decide)
example : Step expiredGrant (.handoffRejected .expired) expired :=
  Step.handoffRejected expiredGrant .expired (Or.inl rfl) rfl (Or.inr rfl) (by intro _; decide)
example : ∀ t, ¬ Step granted (.handoffRejected .expired) t := by
  intro t h
  have hh := expiredHandoffRequiresDeadline h
  simp [granted,seed] at hh
example : Step startedCut .retry retrying := Step.retry startedCut rfl
example : Step retrying (.reclassify .b) reclassified := Step.reclassify retrying .b (Or.inr (Or.inr rfl))
example : Step reclassified (.tick 1) retryTick := Step.tick reclassified 1 (by decide)
example : Step retryTick (.wake 3) retryWaiting := Step.wake retryTick 3 rfl (by decide) (by decide)
example : Step retryWaiting .grant retryGranted := Step.grant retryWaiting rfl
example : Step retryGranted .transfer retryTransferred := Step.transfer retryGranted rfl rfl rfl (by decide)
example : Step retryTransferred .start retryStarted := Step.start retryTransferred (Or.inl ⟨Or.inl rfl,rfl⟩) rfl (by decide)
-- Caller-selected identifier can equal prior identifier; generation changes.
example : Step retryStarted .success rotated := Step.success retryStarted rfl
example : rotated.draftId = retryStarted.draftId ∧ rotated.generation = retryStarted.generation+1 := by decide
example : Step retryStarted .reject rejected := Step.reject retryStarted rfl
example : rejected.generation = retryStarted.generation ∧ rejected.draftId = retryStarted.draftId := by decide
example : Step retryStarted .uncertain ambiguous := Step.uncertain retryStarted rfl
example : ambiguous.generation = retryStarted.generation := rfl
def mismatched : State := {granted with requested := .b}
example : Step granted (.reclassify .b) mismatched := Step.reclassify granted .b (Or.inr (Or.inl (Or.inl rfl)))
example : ∀ t, ¬ Step mismatched .transfer t := by
  intro t h; cases h; simp [mismatched,granted,seed] at *
def legacyGranted : State := {granted with schedulerAware := false}
def legacyStarted : State := {legacyGranted with phase := .started, backendStarted := 1}
example : Step legacyGranted .start legacyStarted := Step.start legacyGranted (Or.inr ⟨rfl,rfl⟩) rfl (by decide)
example : ∀ t, ¬ Step legacyGranted .transfer t := by intro t h; cases h; simp [legacyGranted] at *

-- Compose the full retry/class/transfer/confirmed-native history.
example : History seed rotated := by
  have p1 := History.next (History.empty seed) (Step.grant seed rfl)
  have p2 := History.next p1 (Step.transfer granted rfl rfl rfl (by decide))
  have p3 := History.next p2 (Step.start transferred (Or.inl ⟨Or.inl rfl,rfl⟩) rfl (by decide))
  have p4 := History.next p3 (Step.retry startedCut rfl)
  have p5 := History.next p4 (Step.reclassify retrying .b (Or.inr (Or.inr rfl)))
  have p6 := History.next p5 (Step.tick reclassified 1 (by decide))
  have p7 := History.next p6 (Step.wake retryTick 3 rfl (by decide) (by decide))
  have p8 := History.next p7 (Step.grant retryWaiting rfl)
  have p9 := History.next p8 (Step.transfer retryGranted rfl rfl rfl (by decide))
  have p10 := History.next p9 (Step.start retryTransferred (Or.inl ⟨Or.inl rfl,rfl⟩) rfl (by decide))
  exact History.next p10 (Step.success retryStarted rfl)
