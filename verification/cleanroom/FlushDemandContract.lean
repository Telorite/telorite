import Lean

/- Reference contract for finite sets of locally observed flush waiters.
   Each observation carries receiver liveness and an unmet target. Pruning
   is not a remote delivery event; a closed receiver is not live demand.
   This model does not assert notification fairness, thread scheduling,
   a hard cap on concurrent live callers, or revocation of started effects. -/
namespace FlushDemandContract

structure Observation where
  openReceiver : Bool
  unmetTarget : Bool
  deriving DecidableEq

def retainLive (xs : List Observation) : List Observation :=
  xs.filter (fun w => w.openReceiver)

def demand (xs : List Observation) : Bool :=
  xs.any (fun w => w.openReceiver && w.unmetTarget)

theorem retained_are_live (xs : List Observation) (w : Observation)
    (h : w ∈ retainLive xs) : w.openReceiver = true := by
  have observed : w ∈ xs ∧ w.openReceiver = true := by
    simpa [retainLive] using h
  exact observed.2

theorem live_observations_retained (xs : List Observation) (w : Observation)
    (h : w ∈ xs) (live : w.openReceiver = true) : w ∈ retainLive xs := by
  simp [retainLive, h, live]

theorem prune_preserves_live_demand (xs : List Observation) :
    demand (retainLive xs) = demand xs := by
  simp [demand, retainLive]

/-- An already pending preview admission remains justified if it was not
    created solely by flush urgency, or if live urgency or the ordinary
    coalescing deadline still supplies demand. -/
def retainAdmission (wasFlushOnly liveDemand ordinaryDue : Bool) : Bool :=
  if wasFlushOnly then
    match liveDemand with
    | true => true
    | false => ordinaryDue
  else true

theorem abandoned_urgency_withdrawn :
    retainAdmission true false false = false := by decide

theorem ordinary_admission_preserved (liveDemand ordinaryDue : Bool) :
    retainAdmission false liveDemand ordinaryDue = true := by rfl

theorem any_live_demand_preserved (wasFlushOnly ordinaryDue : Bool) :
    retainAdmission wasFlushOnly true ordinaryDue = true := by
  cases wasFlushOnly <;> rfl

theorem coalesced_demand_preserved (wasFlushOnly liveDemand : Bool) :
    retainAdmission wasFlushOnly liveDemand true = true := by
  cases wasFlushOnly <;> cases liveDemand <;> rfl

#print axioms retained_are_live
#print axioms live_observations_retained
#print axioms prune_preserves_live_demand
#print axioms abandoned_urgency_withdrawn
#print axioms ordinary_admission_preserved
#print axioms any_live_demand_preserved
#print axioms coalesced_demand_preserved
end FlushDemandContract
