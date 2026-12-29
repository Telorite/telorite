import Std
namespace ReservationProgress

/-- Only the exact waiting ticket may own the reservation, even when the
lane lifetime is unchanged. The two observed identity facts are external. -/
def owns (sameIdentity exactTicket : Bool) : Bool :=
  if exactTicket then sameIdentity else false

theorem successor_is_not_owner (sameIdentity : Bool) :
    owns sameIdentity false = false := by rfl

theorem owner_requires_lifetime (exactTicket : Bool) :
    owns false exactTicket = false := by
  cases exactTicket <;> rfl

theorem exact_owner_retains_exemption :
    owns true true = true := by rfl

/-- Independent fixed rolling-window accounting: a debit exists in the
window only until its grant time plus window duration. -/
def usedAt (now window : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (issued, weight) :: rest =>
    (if now < issued + window then weight else 0) + usedAt now window rest

theorem prior_debits_expire (last window : Nat) (debits : List (Nat × Nat))
    (prior : ∀ d ∈ debits, d.1 ≤ last) :
    usedAt (last + window) window debits = 0 := by
  induction debits with
  | nil => rfl
  | cons debit rest ih =>
    rcases debit with ⟨issued, weight⟩
    have earlier : issued ≤ last := prior (issued, weight) (by simp)
    have expired : ¬ last + window < issued + window :=
      Nat.not_lt_of_ge (Nat.add_le_add_right earlier window)
    have remaining : ∀ d ∈ rest, d.1 ≤ last := by
      intro d h
      exact prior d (List.mem_cons_of_mem _ h)
    simp [usedAt, expired, ih remaining]

theorem selected_ticket_fits_by_expiry (last window capacity weight : Nat)
    (debits : List (Nat × Nat))
    (prior : ∀ d ∈ debits, d.1 ≤ last) (feasible : weight ≤ capacity) :
    usedAt (last + window) window debits + weight ≤ capacity := by
  rw [prior_debits_expire last window debits prior, Nat.zero_add]
  exact feasible

/-- Each selected full-window ticket is offered an admission turn by its
deadline. The step premise assumes no other blocking constraints, no new
competing debits while selected, and timely runtime polling/completion. -/
inductive BoundedProgress (window : Nat) : Nat → Nat → Nat → Prop where
  | empty (start : Nat) : BoundedProgress window 0 start start
  | next {count start previous finish : Nat}
      (prior : BoundedProgress window count start previous)
      (step : finish ≤ previous + window) :
      BoundedProgress window (count + 1) start finish

theorem finite_selected_prefix_bound (window count start finish : Nat)
    (trace : BoundedProgress window count start finish) :
    finish ≤ start + count * window := by
  induction trace with
  | empty start => simp
  | @next count start previous finish prior step ih =>
    calc
      finish ≤ previous + window := step
      _ ≤ (start + count * window) + window := Nat.add_le_add_right ih window
      _ = start + (count + 1) * window := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- At most one window is removed from the bound by cancellation of an
earlier full-window ticket. Newer successors are not an input. -/
theorem cancelled_prefix_not_later (window start remaining : Nat) :
    start + remaining * window ≤ start + (remaining + 1) * window := by
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  exact Nat.le_add_right _ _

end ReservationProgress

#print axioms ReservationProgress.successor_is_not_owner
#print axioms ReservationProgress.owner_requires_lifetime
#print axioms ReservationProgress.exact_owner_retains_exemption
#print axioms ReservationProgress.prior_debits_expire
#print axioms ReservationProgress.selected_ticket_fits_by_expiry
#print axioms ReservationProgress.finite_selected_prefix_bound
#print axioms ReservationProgress.cancelled_prefix_not_later
