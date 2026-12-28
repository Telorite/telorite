/- Independent best-effort abort contract.
   No Telegram, HTTP, Rust implementation, or scheduling details in this model.
   State separates external existence, local address and acknowledgement.
   Pending deletion includes the time before result and after an external
   effect whose acknowledgement has not arrived.
-/

namespace DrafterAbortContract

structure State where
  remote : Option (Nat × Nat)
  address : Option Nat
  receipt : Option Nat
  saved : Option Nat
  pending : Bool
  applied : Bool
  deriving DecidableEq, Repr

def initial : State := ⟨some (7, 0), some 7, some 0, none, false, false⟩

def ReceiptSound (s : State) (r : Option Nat) : Prop :=
  ∀ p, r = some p → ∃ id, s.address = some id ∧ s.remote = some (id, p)

def Invariant (s : State) : Prop :=
  ReceiptSound s s.receipt ∧
  (s.applied = false → ReceiptSound s s.saved) ∧
  (s.pending = true → s.receipt = none) ∧
  (s.applied = true → s.remote = none)

inductive Step : State → State → Prop
  | keep (s : State) : Step s s
  | begin (s : State) (h : s.pending = false) :
    Step s {s with pending := true, saved := s.receipt, receipt := none, applied := false}
  | serverDelete (s : State) (h : s.pending = true) :
    Step s {s with remote := none, applied := true}
  | acknowledge (s : State) (h : s.pending = true) (deleted : s.applied = true) :
    Step s {s with remote := none, address := none, receipt := none, saved := none, pending := false, applied := false}
  | reject (s : State) (h : s.pending = true) (notDeleted : s.applied = false) :
    Step s {s with receipt := s.saved, saved := none, pending := false, applied := false}
  | uncertain (s : State) (h : s.pending = true) :
    Step s {s with receipt := none, saved := none, pending := false, applied := false}
  | insufficientIdentity (s : State) (h : s.pending = true) :
    Step s {s with receipt := none, saved := none, pending := false, applied := false}
  | explicitNew (s : State) (idle : s.pending = false) (unaddressed : s.address = none)
      (noRemote : s.remote = none) (id p : Nat) :
    Step s ⟨some (id,p), some id, some p, none, false, false⟩

theorem initOK : Invariant initial := by
  simp [Invariant, ReceiptSound, initial]

theorem preserves (s t : State) (hi : Invariant s) (h : Step s t) : Invariant t := by
  obtain ⟨hr, hs, hp, ha⟩ := hi
  cases h with
  | keep => exact ⟨hr, hs, hp, ha⟩
  | begin =>
      simpa [Invariant, ReceiptSound] using hr
  | serverDelete pending =>
      have hnone := hp pending
      simp [Invariant, ReceiptSound, hnone]
  | acknowledge =>
      simp [Invariant, ReceiptSound]
  | reject pending notDeleted =>
      simpa [Invariant, ReceiptSound] using hs notDeleted
  | uncertain =>
      simp [Invariant, ReceiptSound]
  | insufficientIdentity =>
      simp [Invariant, ReceiptSound]
  | explicitNew =>
      simp [Invariant, ReceiptSound]

inductive Reach : State → Prop
  | init : Reach initial
  | next {s t : State} : Reach s → Step s t → Reach t

theorem reachableSound {s : State} (h : Reach s) : Invariant s := by
  induction h with
  | init => exact initOK
  | next _ step ih => exact preserves _ _ ih step

def maySkip (s : State) (p : Nat) : Prop := s.receipt = some p

theorem noFabricatedReceipt {s : State} (h : Reach s) (p : Nat) (skip : maySkip s p) :
    ∃ id, s.address = some id ∧ s.remote = some (id,p) :=
  (reachableSound h).1 p skip

theorem pendingNotSkippable {s : State} (h : Reach s)
    (pending : s.pending = true) (p : Nat) : ¬ maySkip s p := by
  have hn := (reachableSound h).2.2.1 pending
  simp [maySkip, hn]

theorem absentAddressNotSkippable {s : State} (h : Reach s)
    (noAddr : s.address = none) (p : Nat) : ¬ maySkip s p := by
  intro skip
  rcases noFabricatedReceipt h p skip with ⟨id, haddr, _⟩
  simp [noAddr] at haddr

def begun : State := {initial with pending := true, receipt := none, saved := initial.receipt, applied := false}
def deleted : State := {begun with remote := none, applied := true}
def ack : State := {deleted with remote := none, address := none, receipt := none, saved := none, pending := false, applied := false}
def lost : State := {deleted with receipt := none, saved := none, pending := false, applied := false}
def refused : State := {begun with receipt := begun.saved, saved := none, pending := false, applied := false}

theorem canAcknowledgeDeletion : Reach ack := by
  exact Reach.next (Reach.next (Reach.next Reach.init
    (Step.begin initial (by decide))) (Step.serverDelete begun (by decide)))
    (Step.acknowledge deleted (by decide) (by decide))

theorem canLoseDeletionAcknowledgement : Reach lost := by
  exact Reach.next (Reach.next (Reach.next Reach.init
    (Step.begin initial (by decide))) (Step.serverDelete begun (by decide)))
    (Step.uncertain deleted (by decide))

theorem canRefuseBeforeMutation : Reach refused := by
  exact Reach.next (Reach.next Reach.init (Step.begin initial (by decide)))
    (Step.reject begun (by decide) (by decide))

theorem successRevokesAddressConfirmation : ack.address = none ∧ ack.receipt = none := by decide
theorem unknownRevokesReceiptRetainsAddress : lost.address = some 7 ∧ lost.receipt = none := by decide
theorem rejectedRetainsPriorReceipt : refused.address = some 7 ∧ refused.receipt = some 0 := by decide

-- A best-effort public result and retry guidance are independent channels.
-- The request completion owner handles guidance exactly once. A worker
-- applies guidance only if no completion owner has already done so.
def completionObserves (completionOwned guidance : Bool) : Nat :=
  if completionOwned && guidance then 1 else 0

def workerObserves (completionOwned guidance : Bool) : Nat :=
  if !completionOwned && guidance then 1 else 0

theorem retryGuidanceOwnership (owner guidance : Bool) :
    completionObserves owner guidance + workerObserves owner guidance =
      if guidance then 1 else 0 := by
  cases owner <;> cases guidance <;> decide

def takeGuidance (slot : Option Nat) : Option Nat × Option Nat := (slot, none)

theorem oneShotGuidance (slot : Option Nat) :
    (takeGuidance (takeGuidance slot).2).1 = none := by rfl

#print axioms initOK
#print axioms preserves
#print axioms reachableSound
#print axioms noFabricatedReceipt
#print axioms pendingNotSkippable
#print axioms absentAddressNotSkippable
#print axioms canAcknowledgeDeletion
#print axioms canLoseDeletionAcknowledgement
#print axioms canRefuseBeforeMutation
#print axioms successRevokesAddressConfirmation
#print axioms unknownRevokesReceiptRetainsAddress
#print axioms rejectedRetainsPriorReceipt
#print axioms retryGuidanceOwnership
#print axioms oneShotGuidance

end DrafterAbortContract

-- Independent finite observations for the runtime refinement adapter.
-- Format: payload mode, case, address after abort, valid payload receipt,
-- cleanup failure observation, request count before explicit reuse, new id.
-- No observed Rust values were used to choose these expected rows.
def abortExpected : List (List String) := [
  ["Deleted", "-", "0", "0", "2", "8"],
  ["Rejected", "7", "1", "1", "2", "-"],
  ["Missing", "7", "0", "1", "2", "-"],
  ["Unknown", "7", "0", "1", "2", "-"],
  ["Cancelled", "7", "0", "0", "2", "-"],
  ["Keep", "7", "1", "0", "1", "-"],
  ["NoTarget", "-", "0", "0", "0", "-"]
]

def main : IO Unit := do
  for mode in ["text", "rich"] do
    for row in abortExpected do
      IO.println ("DRAFTER_ABORT_MODEL " ++ String.intercalate "\t" (mode :: row))
