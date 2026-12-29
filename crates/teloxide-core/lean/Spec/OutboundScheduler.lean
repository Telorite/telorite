import Spec.AxiomAudit

namespace Teloxide.OutboundScheduler

/-- Shift is defined exactly when the original ordinal can be reconstructed
from the origin plus a nonnegative offset. -/
def offset (sequence minimum : Nat) : Option Nat :=
  if minimum ≤ sequence then some (sequence - minimum) else none

@[utf16_audit]
theorem offset_characterization (sequence minimum shifted : Nat) :
    offset sequence minimum = some shifted ↔ minimum + shifted = sequence := by
  unfold offset
  split <;> simp_all <;> omega

@[utf16_audit]
theorem shift_preserves_fifo (x y minimum : Nat) (hx : minimum ≤ x)
    (hy : minimum ≤ y) : x - minimum < y - minimum ↔ x < y := by omega

@[utf16_audit]
theorem shift_fresh_after_live (sequence minimum largest : Nat)
    (hmin : minimum ≤ sequence) (hmax : sequence ≤ largest) :
    sequence - minimum < largest - minimum + 1 := by omega

/-- The dense path enumerates a strictly increasing array of live keys.
The comparison contract of the sorted array and the live-ID association
are embedding premises, not theorems about the Rust standard library. -/
@[utf16_audit]
theorem dense_rank_preserves_fifo {size : Nat} (old : Fin size → Nat)
    (ordered : ∀ i j, i.val < j.val → old i < old j) (i j : Fin size) :
    old i < old j ↔ i.val < j.val := by
  constructor
  · intro h
    by_cases hlt : i.val < j.val
    · exact hlt
    · by_cases heq : i.val = j.val
      · have hEq : i = j := Fin.ext heq
        subst j
        exact False.elim (Nat.lt_irrefl _ h)
      · have hreverse : j.val < i.val := by omega
        exact False.elim (Nat.lt_asymm h (ordered j i hreverse))
  · exact ordered i j

@[utf16_audit]
theorem dense_fresh_after_live {size : Nat} (i : Fin size) : i.val < size := i.isLt

/-- Retirement is legal only for a lane with neither a pending head nor
an active permit. Cardinality is supplied by the owning Rust state. -/
def laneRetirable (pendingEmpty : Bool) (permits : Nat) : Bool :=
  if permits > 0 then false else pendingEmpty

@[utf16_audit]
theorem active_lane_never_retires (pendingEmpty : Bool) (permits : Nat)
    (active : 0 < permits) : laneRetirable pendingEmpty permits = false := by
  simp [laneRetirable, active]

@[utf16_audit]
theorem drained_lane_retires (permits : Nat) :
    laneRetirable true permits = true ↔ permits = 0 := by
  unfold laneRetirable
  split <;> simp_all <;> omega

/-- A class-chat window with an empty surviving ledger can be forgotten.
In this model a debit is a ledger entry even if its weight happens to be zero. -/
def windowRetirable (remainingDebits : Nat) : Bool :=
  decide (¬ 0 < remainingDebits)

@[utf16_audit]
theorem retired_window_has_no_live_debt (ledgers : List (List Nat)) :
    ledgers.all (fun history => windowRetirable history.length) = true →
    ∀ history ∈ ledgers, history.sum = 0 := by
  intro h history hh
  have empty := List.all_eq_true.mp h history hh
  cases history <;> simp_all [windowRetirable]

@[utf16_audit]
theorem live_entry_keeps_window (ledgers : List (List Nat)) (ledger : List Nat)
    (hmem : ledger ∈ ledgers) (hne : ledger ≠ []) :
    ledgers.all (fun history => windowRetirable history.length) = false := by
  cases h : ledgers.all (fun history => windowRetirable history.length)
  · rfl
  · have empty := List.all_eq_true.mp h ledger hmem
    cases ledger <;> simp_all [windowRetirable]

/-- Assuming clock offsets have a monotone representability cutoff, the
binary-search midpoint is strictly internal whenever another step is needed. -/
@[utf16_audit]
theorem deadline_search_midpoint_progress (lo hi : Nat) (running : lo + 1 < hi) :
    lo < lo + (hi - lo) / 2 ∧ lo + (hi - lo) / 2 < hi := by
  omega

/-- The runtime search keeps a representable lower offset and a nonrepresentable
upper offset. When adjacent, the lower one is the maximal safe offset. -/
@[utf16_audit]
theorem deadline_search_exits_at_max (lo cap hi : Nat) (safe : lo ≤ cap)
    (unsafeUpper : cap < hi) (adjacent : hi ≤ lo + 1) :
    lo = cap := by
  omega

/-- A timer recheck before the penalty horizon cannot satisfy the admission
predicate. The horizon itself is not replaced by the timer target. -/
@[utf16_audit]
theorem deadline_recheck_does_not_expire (deadline recheck : Nat)
    (early : recheck < deadline) : ¬deadline ≤ min deadline recheck := by
  rw [Nat.min_eq_right (Nat.le_of_lt early)]
  omega

/-- If a server delay ends at or after the operation's own deadline, the
terminal wait reaches the deadline branch on the tie, not a new attempt. -/
@[utf16_audit]
theorem terminal_retry_at_deadline (observed duration deadline : Nat)
    (late : deadline ≤ observed + duration) :
    min (observed + duration) deadline = deadline :=
  Nat.min_eq_right late

/-- Reusing an existing position requires both ordering keys to survive. -/
def ticketStable (delayed samePriority : Bool) : Bool :=
  if samePriority then !delayed else false

/-- Instants are monotone offsets. The first failing window is rechecked
when its own debt clears, even when the candidate also has a later pause.
The later pause remains an admission constraint on that recheck. -/
@[utf16_audit]
theorem scoped_wait_preserves_release (window pause : Nat) :
    min window (max window pause) = window ∧ pause ≤ max window pause := by
  omega


/-- An eligible promotion has an exact live identity, a ready heap entry,
available lane capacity and no parked state. The state owner supplies these
observations; this policy does not prove a map lookup. -/
def livePromotedWeight {α : Type} (parked inHeap canStart exactIdentity : Bool)
    (weight : α) : Option α :=
  if exactIdentity then
    if canStart then
      if inHeap then
        if parked then none else some weight
      else none
    else none
  else none

/-- The promoted ticket is deliberately absent from the retirement rule. -/
def reservationRetirable (stale queued : Nat) (ownerMissing : Bool) : Bool :=
  if ownerMissing then decide (queued = stale) else false

/-- An eligible promoted head logically precedes the remaining parked tail. -/
def reservationWeight {α : Type} (promoted parkedHead : Option α) : Option α :=
  if promoted.isSome then promoted else parkedHead

@[utf16_audit]
theorem livePromotedWeight_exact_identity {α : Type} (p h c : Bool) (weight : α) :
    livePromotedWeight p h c false weight = none := by rfl

@[utf16_audit]
theorem livePromotedWeight_parked {α : Type} (h c e : Bool) (weight : α) :
    livePromotedWeight true h c e weight = none := by
  cases h <;> cases c <;> cases e <;> rfl

@[utf16_audit]
theorem livePromotedWeight_ready {α : Type} (weight : α) :
    livePromotedWeight false true true true weight = some weight := by rfl

@[utf16_audit]
theorem reservationRetirable_live_tail (stale queued : Nat) (ownerMissing : Bool)
    (live : stale < queued) : reservationRetirable stale queued ownerMissing = false := by
  have different : queued ≠ stale := Nat.ne_of_gt live
  cases ownerMissing <;> simp [reservationRetirable, different]

@[utf16_audit]
theorem reservationRetirable_dead_owner_empty (stale : Nat) :
    reservationRetirable stale stale true = true := by simp [reservationRetirable]

@[utf16_audit]
theorem reservationRetirable_waiting_owner (stale queued : Nat) :
    reservationRetirable stale queued false = false := by rfl

@[utf16_audit]
theorem reservationWeight_live_front {α : Type} (weight : α) (tail : Option α) :
    reservationWeight (some weight) tail = some weight := by rfl

@[utf16_audit]
theorem reservationWeight_absent_front {α : Type} (tail : Option α) :
    reservationWeight none tail = tail := by rfl

/-- Exact owner ticket and live scheduling identity are both required.
The state owner supplies these observations; no map or lane lookup is
claimed by this pure relation. -/
def reservationOwns (sameIdentity exactTicket : Bool) : Bool :=
  if exactTicket then sameIdentity else false

end Teloxide.OutboundScheduler
