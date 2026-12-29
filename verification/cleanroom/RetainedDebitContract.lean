import Std

/- Independent finite-scope debit retention contract. A key contains a
   fresh immutable JobId, grant time and accounting weight. The model
   uses a partial map; production storage, clock and actor scheduling
   are outside the abstraction. A finite source support bounds retained
   cardinality independently of the number of configuration transitions. -/
namespace RetainedDebit

structure Key where
  job : Nat
  grant : Nat
  weight : Nat
  deriving DecidableEq, BEq, Repr

abbrev Ledger := Key → Option Nat

-- Identical event identities merge at the longer prior natural horizon;
-- there is one map entry, not one balance per configuration update.
def merge (a b : Ledger) : Ledger := fun k =>
  match a k, b k with
  | none, y => y
  | x, none => x
  | some x, some y => some (max x y)

-- A restored active debit requires BOTH strict old liveness and new
-- rolling-window coverage. A disabled window never admits a debit.
def carry (l : Ledger) (now : Nat) (width : Option Nat) : Ledger := fun k =>
  match l k, width with
  | some old, some w =>
      if now < old then
        if now < k.grant + w then some (k.grant + w) else none
      else none
  | _, _ => none

-- Only retain the old horizon when the new active longest window
-- does not fully cover it. This operation never extends a detached
-- debit just because a configuration is toggled.
def detached (l : Ledger) (now : Nat) (width : Option Nat) : Ledger := fun k =>
  match l k with
  | none => none
  | some old =>
      if now < old then
        match width with
        | none => some old
        | some w => if k.grant + w < old then some old else none
      else none

def refund (l : Ledger) (k : Key) : Ledger := fun q =>
  if q = k then none else l q

def Supported (l : Ledger) (keys : List Key) : Prop :=
  ∀ k, l k ≠ none → k ∈ keys

theorem merge_support (a b : Ledger) (k : Key) :
    merge a b k ≠ none → a k ≠ none ∨ b k ≠ none := by
  cases ha : a k <;> cases hb : b k <;> simp [merge, ha, hb]

theorem merge_finite_support (a b : Ledger) (as bs : List Key)
    (ha : Supported a as) (hb : Supported b bs) :
    Supported (merge a b) (as ++ bs) := by
  intro k hk
  apply List.mem_append.mpr
  rcases merge_support a b k hk with h | h
  · exact Or.inl (ha k h)
  · exact Or.inr (hb k h)

theorem duplicate_same_debit (l : Ledger) :
    merge l l = l := by
  funext k
  cases h : l k <;> simp [merge, h]

theorem disabled_has_no_active_debit (l : Ledger) (now : Nat) (k : Key) :
    carry l now none k = none := by
  cases h : l k <;> simp [carry, h]

theorem expired_prior_cannot_come_back (l : Ledger) (k : Key)
    (old now : Nat) (width : Option Nat)
    (hl : l k = some old) (expired : old ≤ now) :
    carry l now width k = none := by
  cases width <;> simp [carry, hl, Nat.not_lt.mpr expired]

theorem carry_requires_new_window (l : Ledger) (k : Key)
    (old now w : Nat) (hl : l k = some old) (expired : k.grant + w ≤ now) :
    carry l now (some w) k = none := by
  simp [carry, hl, Nat.not_lt.mpr expired]

theorem live_same_window_restored (l : Ledger) (k : Key)
    (now w : Nat) (hl : l k = some (k.grant + w)) (live : now < k.grant + w) :
    carry l now (some w) k = some (k.grant + w) := by
  simp [carry, hl, live]

theorem detached_at_old_horizon (l : Ledger) (k : Key)
    (old now : Nat) (width : Option Nat)
    (hl : l k = some old) (expired : old ≤ now) :
    detached l now width k = none := by
  simp [detached, hl, Nat.not_lt.mpr expired]

theorem detached_keeps_only_original_horizon (l : Ledger) (k : Key)
    (now deadline : Nat) (width : Option Nat)
    (h : detached l now width k = some deadline) :
    l k = some deadline ∧ now < deadline := by
  cases hl : l k with
  | none => simp [detached, hl] at h
  | some old =>
    by_cases live : now < old
    · cases width with
      | none =>
        simp [detached, hl, live] at h
        subst deadline
        exact ⟨rfl, live⟩
      | some w =>
        by_cases short : k.grant + w < old
        · simp [detached, hl, live, short] at h
          subst deadline
          exact ⟨rfl, live⟩
        · simp [detached, hl, live, short] at h
    · simp [detached, hl, live] at h

theorem detached_finite_support (l : Ledger) (keys : List Key)
    (h : Supported l keys) (now : Nat) (width : Option Nat) :
    Supported (detached l now width) keys := by
  intro k hk
  cases hd : detached l now width k with
  | none => exact False.elim (hk hd)
  | some deadline =>
    obtain ⟨old, _live⟩ := detached_keeps_only_original_horizon l k now deadline width hd
    exact h k (by simp [old])

theorem exact_refund (l : Ledger) (k : Key) :
    refund l k k = none := by
  simp [refund]

theorem unrelated_refund_unchanged (l : Ledger) (k q : Key) (neq : q ≠ k) :
    refund l k q = l q := by
  simp [refund, neq]

theorem refunded_cannot_be_restored (l : Ledger) (k : Key) (now : Nat)
    (width : Option Nat) :
    carry (refund l k) now width k = none := by
  cases width <;> simp [carry, refund]

-- Remove the same event from both active and detached maps; merging later
-- cannot recreate it, even if it had existed in both copies.
theorem refunded_merge_never_restores (a b : Ledger) (k : Key) (now : Nat)
    (width : Option Nat) :
    carry (merge (refund a k) (refund b k)) now width k = none := by
  cases width <;> simp [carry, merge, refund]

theorem full_active_horizon_needs_no_detached_copy (l : Ledger) (k : Key)
    (now w : Nat) (hl : l k = some (k.grant + w)) :
    detached l now (some w) k = none := by
  simp [detached, hl]

#print axioms merge_support
#print axioms merge_finite_support
#print axioms duplicate_same_debit
#print axioms disabled_has_no_active_debit
#print axioms expired_prior_cannot_come_back
#print axioms carry_requires_new_window
#print axioms live_same_window_restored
#print axioms detached_at_old_horizon
#print axioms detached_keeps_only_original_horizon
#print axioms detached_finite_support
#print axioms exact_refund
#print axioms unrelated_refund_unchanged
#print axioms refunded_cannot_be_restored
#print axioms refunded_merge_never_restores
#print axioms full_active_horizon_needs_no_detached_copy

end RetainedDebit
