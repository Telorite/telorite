import PollingReceiptContract
open DurablePolling

-- Literal named cuts: owner, live, actual durable prefix, local confirmed
-- prefix, available prefix, ACK watermark, pending hook.
def zero : State := ⟨0,true,0,0,0,none,false⟩
def fetchedTwo : State := ⟨0,true,0,0,2,none,false⟩
def pendingOne : State := ⟨0,true,0,0,2,none,true⟩
def receiptOne : State := ⟨0,true,1,1,2,none,false⟩
def ackOne : State := ⟨0,true,1,1,2,some 1,false⟩
def pendingTwo : State := ⟨0,true,1,1,2,some 1,true⟩
def unknownCommitted : State := ⟨0,false,2,1,2,some 1,false⟩
def unknownNotCommitted : State := ⟨0,false,1,1,2,some 1,false⟩

-- Empty fetch and untouched ACK retain None. Explicit zero stays Some 0.
example : Step zero (.fetched 0 0) zero := Step.fetch zero 0 rfl rfl
example : Step zero (.ack 0) zero := Step.ack zero rfl rfl
def explicitZero : State := ⟨0,true,0,0,0,some 0,false⟩
example : Step explicitZero (.ack 0) explicitZero := Step.ack explicitZero rfl rfl

-- Two fetched entries, one confirmed and ACKed, second pending.
example : Step zero (.fetched 0 2) fetchedTwo := Step.fetch zero 2 rfl rfl
example : Step fetchedTwo (.begin 0) pendingOne := Step.begin fetchedTwo rfl rfl (by decide)
example : Step pendingOne (.receipt 0) receiptOne := Step.receipt pendingOne rfl rfl
example : Step receiptOne (.ack 0) ackOne := Step.ack receiptOne rfl rfl
example : Step ackOne (.ack 0) ackOne := Step.ack ackOne rfl rfl
example : Step ackOne (.fetched 0 0) ackOne := Step.fetch ackOne 0 rfl rfl
example : Step ackOne (.begin 0) pendingTwo := Step.begin ackOne rfl rfl (by decide)
example : ¬ Step pendingTwo (.ack 0) unknownCommitted := by intro h; cases h <;> contradiction

-- All three interruption causes, both physical persistence possibilities.
example : Step pendingTwo (.interrupt 0 .unknownOutcome true) unknownCommitted :=
  Step.interrupt pendingTwo .unknownOutcome true rfl rfl
example : Step pendingTwo (.interrupt 0 .unknownOutcome false) unknownNotCommitted :=
  Step.interrupt pendingTwo .unknownOutcome false rfl rfl
example : Step pendingTwo (.interrupt 0 .stop true) unknownCommitted :=
  Step.interrupt pendingTwo .stop true rfl rfl
example : Step pendingTwo (.interrupt 0 .stop false) unknownNotCommitted :=
  Step.interrupt pendingTwo .stop false rfl rfl
example : Step pendingTwo (.interrupt 0 .drop true) unknownCommitted :=
  Step.interrupt pendingTwo .drop true rfl rfl
example : Step pendingTwo (.interrupt 0 .drop false) unknownNotCommitted :=
  Step.interrupt pendingTwo .drop false rfl rfl
example : ∀ t, ¬ Step unknownCommitted (.receipt 0) t := by
  intro t h
  have hn := deadCannotAct h (show unknownCommitted.live = false from rfl)
  contradiction
example : ∀ t, ¬ Step unknownCommitted (.ack 0) t := by
  intro t h
  have hn := deadCannotAct h (show unknownCommitted.live = false from rfl)
  contradiction
example : ∀ t, ¬ Step unknownNotCommitted (.begin 0) t := by
  intro t h
  have hn := deadCannotAct h (show unknownNotCommitted.live = false from rfl)
  contradiction

-- Recreation at confirmed baseline, not actual unconfirmed persistence.
def freshCommitted : State := ⟨1,true,2,1,1,some 1,false⟩
def freshNotCommitted : State := ⟨1,true,1,1,1,some 1,false⟩
def freshFetched : State := ⟨1,true,2,1,2,some 1,false⟩
def freshPending : State := ⟨1,true,2,1,2,some 1,true⟩
def freshFetchedMissing : State := ⟨1,true,1,1,2,some 1,false⟩
def freshPendingMissing : State := ⟨1,true,1,1,2,some 1,true⟩
def freshReceipt : State := ⟨1,true,2,2,2,some 1,false⟩
def freshAck : State := ⟨1,true,2,2,2,some 2,false⟩

example : Step unknownCommitted (.newOwner (some 1)) freshCommitted :=
  Step.fresh unknownCommitted (some 1) rfl (by decide)
example : Step unknownNotCommitted (.newOwner (some 1)) freshNotCommitted :=
  Step.fresh unknownNotCommitted (some 1) rfl (by decide)
example : ∀ t, ¬ Step unknownCommitted (.newOwner (some 2)) t := by
  intro t h
  have hno := freshNoSkipUnconfirmed unknownCommitted t (some 2) h
  cases h
  simp [unknownCommitted] at *
example : Step freshCommitted (.fetched 1 1) freshFetched :=
  Step.fetch freshCommitted 1 rfl rfl
example : Step freshFetched (.begin 1) freshPending :=
  Step.begin freshFetched rfl rfl (by decide)
example : ∀ t, ¬ Step freshPending (.receipt 0) t := by
  intro t h
  have stale := eventOwner h 0 rfl
  contradiction
-- Same receipt identity 2 is replayed; actual prefix stays 2.
example : Step freshPending (.receipt 1) freshReceipt :=
  Step.receipt freshPending rfl rfl
-- If first owner did not persist, the replay inserts it.
example : Step freshNotCommitted (.fetched 1 1) freshFetchedMissing :=
  Step.fetch freshNotCommitted 1 rfl rfl
example : Step freshFetchedMissing (.begin 1) freshPendingMissing :=
  Step.begin freshFetchedMissing rfl rfl (by decide)
example : Step freshPendingMissing (.receipt 1) freshReceipt :=
  Step.receipt freshPendingMissing rfl rfl
example : Step freshReceipt (.ack 1) freshAck :=
  Step.ack freshReceipt rfl rfl
example : Step freshAck (.fetched 1 0) freshAck := Step.fetch freshAck 0 rfl rfl
example : Step freshAck (.ack 1) freshAck := Step.ack freshAck rfl rfl

-- Explicit owner recreation baseline may regress; it does not invent an epoch.
def ended : State := ⟨0,false,1,1,2,some 1,false⟩
def resetBaseline : State := ⟨1,true,1,0,0,none,false⟩
example : Step ackOne (.halt 0 .stop) ended := Step.halt ackOne .stop rfl rfl
example : Step ackOne (.halt 0 .drop) ended := Step.halt ackOne .drop rfl rfl
example : Step ended (.newOwner none) resetBaseline := Step.fresh ended none rfl (by decide)
example : issued resetBaseline < issued ended := by decide
example : resetBaseline.persisted = ended.persisted := rfl
-- Subscription still respects explicit empty independent of mode.
example : subscription (some []) [2,3] = [] := rfl
example : subscription (some [7,9]) [2,3] = [7,9] := rfl
example : subscription none [2,3] = [2,3] := rfl

-- Concrete admission witnesses: actual durability alone does not permit yield.
example : mayYield receiptOne 1 := by simp [mayYield,receiptOne]
example : ¬ mayYield pendingTwo 2 := by simp [mayYield,pendingTwo]
example : ¬ mayYield unknownCommitted 2 := by simp [mayYield,unknownCommitted]
example : ¬ mayYield freshPending 2 := by simp [mayYield,freshPending]
example : mayYield freshReceipt 2 := by simp [mayYield,freshReceipt]

-- Check end-to-end composability for both unknown-result histories.
theorem reachablePendingTwo : Reach pendingTwo := by
  have r0 : Reach zero := Reach.init
  have r1 := Reach.next r0 (Step.fetch zero 2 rfl rfl)
  have r2 := Reach.next r1 (Step.begin fetchedTwo rfl rfl (by decide))
  have r3 := Reach.next r2 (Step.receipt pendingOne rfl rfl)
  have r4 := Reach.next r3 (Step.ack receiptOne rfl rfl)
  exact Reach.next r4 (Step.begin ackOne rfl rfl (by decide))

example : Reach freshAck := by
  have r1 := Reach.next reachablePendingTwo (Step.interrupt pendingTwo .unknownOutcome true rfl rfl)
  have r2 := Reach.next r1 (Step.fresh unknownCommitted (some 1) rfl (by decide))
  have r3 := Reach.next r2 (Step.fetch freshCommitted 1 rfl rfl)
  have r4 := Reach.next r3 (Step.begin freshFetched rfl rfl (by decide))
  have r5 := Reach.next r4 (Step.receipt freshPending rfl rfl)
  exact Reach.next r5 (Step.ack freshReceipt rfl rfl)

example : Reach freshAck := by
  have r1 := Reach.next reachablePendingTwo (Step.interrupt pendingTwo .unknownOutcome false rfl rfl)
  have r2 := Reach.next r1 (Step.fresh unknownNotCommitted (some 1) rfl (by decide))
  have r3 := Reach.next r2 (Step.fetch freshNotCommitted 1 rfl rfl)
  have r4 := Reach.next r3 (Step.begin freshFetchedMissing rfl rfl (by decide))
  have r5 := Reach.next r4 (Step.receipt freshPendingMissing rfl rfl)
  exact Reach.next r5 (Step.ack freshReceipt rfl rfl)
