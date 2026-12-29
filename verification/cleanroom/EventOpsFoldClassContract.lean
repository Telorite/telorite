/-- Abstract input classes after external normalization and scalar case mapping.
Mark has classification priority over Letter; Unavailable is a separate barrier. -/
inductive Glyph where
  | letter | mark | separator | unavailable
  deriving DecidableEq, Repr

open Glyph

/-- Abstract streaming equivalent of independent per-run contract.
Payload, Unicode data and normalization are out of scope. -/
def retain (base : Bool) : List Glyph → List Glyph
  | [] => []
  | letter :: xs => letter :: retain true xs
  | mark :: xs => if base then mark :: retain true xs else retain false xs
  | separator :: xs => retain false xs
  | unavailable :: xs => retain false xs

/-- Grammar: only letters or marks following a valid letter/mark prefix. -/
inductive Shape : Bool → List Glyph → Prop where
  | empty (b) : Shape b []
  | letter (b) (xs) : Shape true xs → Shape b (.letter :: xs)
  | mark (xs) : Shape true xs → Shape true (.mark :: xs)

theorem shape_weaken {xs : List Glyph} (h : Shape false xs) : Shape true xs := by
  cases h with
  | empty => exact Shape.empty true
  | letter _ xs h => exact Shape.letter true xs h

theorem retain_shape (xs : List Glyph) (b : Bool) :
    Shape b (retain b xs) := by
  induction xs generalizing b with
  | nil => exact Shape.empty b
  | cons g xs ih =>
    cases g with
    | letter =>
      exact Shape.letter b _ (ih true)
    | mark =>
      cases b
      · exact ih false
      · exact Shape.mark _ (ih true)
    | separator =>
      cases b
      · exact ih false
      · exact shape_weaken (ih false)
    | unavailable =>
      cases b
      · exact ih false
      · exact shape_weaken (ih false)

theorem valid_fixed {b : Bool} {xs : List Glyph} (h : Shape b xs) :
    retain b xs = xs := by
  induction h with
  | empty b => rfl
  | letter b xs h ih => simp [retain, ih]
  | mark xs h ih => simp [retain, ih]

theorem retain_idempotent (xs : List Glyph) (b : Bool) :
    retain b (retain b xs) = retain b xs :=
  valid_fixed (retain_shape xs b)

theorem retain_no_barriers {b : Bool} {xs : List Glyph} (h : Shape b xs) :
    separator ∉ xs ∧ unavailable ∉ xs := by
  induction h with
  | empty => simp
  | letter b xs h ih => simp [ih]
  | mark xs h ih => simp [ih]

theorem no_orphan_head {xs : List Glyph} (h : Shape false xs) :
    xs = [] ∨ ∃ ys, xs = .letter :: ys := by
  cases h with
  | empty => exact Or.inl rfl
  | letter _ xs h => exact Or.inr ⟨xs, rfl⟩

theorem separator_resets (xs : List Glyph) (b : Bool) :
    retain b (.separator :: .mark :: xs) = retain false xs := rfl

theorem unavailable_resets (xs : List Glyph) (b : Bool) :
    retain b (.unavailable :: .mark :: xs) = retain false xs := rfl

/-- Empty needle admission at the abstract post-filter boundary only. -/
def admitted (needle : List Glyph) : Bool := !needle.isEmpty

theorem empty_rejected : admitted [] = false := rfl

theorem retained_admission_stable (xs : List Glyph) :
    admitted (retain false (retain false xs)) = admitted (retain false xs) := by
  rw [retain_idempotent]

#print axioms retain_shape
#print axioms retain_idempotent
#print axioms retain_no_barriers
#print axioms no_orphan_head
#print axioms separator_resets
#print axioms unavailable_resets
#print axioms empty_rejected
#print axioms retained_admission_stable

/-- Conditional prepared matching agreement. The abstract class proof does not
establish stability of a full Unicode fold. Both APIs must use the same matcher,
same folded haystack, and same empty-needle admission policy. -/
theorem prepared_agrees_if_stable {Text : Type} (fold : Text → Text)
    (doesMatch : Text → Text → Bool) (hay raw prepared : Text)
    (hprepare : prepared = fold raw)
    (hstable : fold prepared = prepared) :
    doesMatch (fold hay) (fold raw) = doesMatch (fold hay) (fold prepared) := by
  rw [← hprepare, hstable]

#print axioms prepared_agrees_if_stable
