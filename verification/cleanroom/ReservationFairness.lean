import Std

/- Independent logical ticket ordering, not a model of heaps or Rust maps.
   A promoted ready ticket still precedes later equal-priority tickets.
   A stale identity has no right to its previous ticket. -/
namespace ReservationFairness

structure Ticket where
  identity : Nat
  weight : Nat

def headWeight : List Ticket → Option Nat
  | [] => none
  | t :: _ => some t.weight

-- The exact identity is supplied by the independently validated
-- admission-order relation, not inferred from a lane key.
def logicalQueue (selected : Nat) (current : Option Ticket) (later : List Ticket) :
    List Ticket :=
  match current with
  | some t => if t.identity = selected then t :: later else later
  | none => later

theorem liveTicketIgnoresTail (t : Ticket) (later₁ later₂ : List Ticket) :
    headWeight (logicalQueue t.identity (some t) later₁) =
      headWeight (logicalQueue t.identity (some t) later₂) := by
  simp [logicalQueue, headWeight]

theorem liveTicketWeightIsProtected (t : Ticket) (later : List Ticket) :
    headWeight (logicalQueue t.identity (some t) later) = some t.weight := by
  simp [logicalQueue, headWeight]

theorem wrongIdentityHasNoOldPlace (selected : Nat) (t : Ticket) (later : List Ticket)
    (different : t.identity ≠ selected) :
    logicalQueue selected (some t) later = later := by
  simp [logicalQueue, different]

theorem twoEarlierFittingTickets (used capacity : Nat) (first second : Ticket)
    (bothFit : used + first.weight + second.weight ≤ capacity) :
    used + first.weight ≤ capacity ∧
      second.weight ≤ capacity - (used + first.weight) := by
  constructor
  · exact Nat.le_trans (Nat.le_add_right (used + first.weight) second.weight) bothFit
  · apply Nat.le_sub_of_add_le
    rw [Nat.add_comm second.weight (used + first.weight)]
    exact bothFit

end ReservationFairness

#print axioms ReservationFairness.liveTicketIgnoresTail
#print axioms ReservationFairness.liveTicketWeightIsProtected
#print axioms ReservationFairness.wrongIdentityHasNoOldPlace
#print axioms ReservationFairness.twoEarlierFittingTickets
