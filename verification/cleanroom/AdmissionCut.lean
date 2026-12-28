import Init

/- Independently specified admission cutoff: captured FIFO front applies
   before new permits. An absolute observed deadline is data, never restarted.
   The channel and Rust actor are a runtime refinement boundary. -/
namespace AdmissionCut

def applyDeadlines : Nat → List Nat → Nat
  | old, [] => old
  | old, deadline :: rest => applyDeadlines (max old deadline) rest

theorem retained (old : Nat) (deadlines : List Nat) :
    old ≤ applyDeadlines old deadlines := by
  induction deadlines generalizing old with
  | nil => exact Nat.le_refl old
  | cons deadline rest ih =>
    exact Nat.le_trans (Nat.le_max_left old deadline) (ih (max old deadline))

theorem capturedDeadline (old : Nat) (deadlines : List Nat) (d : Nat)
    (h : d ∈ deadlines) : d ≤ applyDeadlines old deadlines := by
  induction deadlines generalizing old with
  | nil => simp at h
  | cons first rest ih =>
    rcases List.mem_cons.mp h with same | remaining
    · subst d
      exact Nat.le_trans (Nat.le_max_right old first)
        (retained (max old first) rest)
    · exact ih (max old first) remaining

theorem prefixIndependentOfSuffix (front suffix : List Nat) :
    (front ++ suffix).take front.length = front := by
  induction front with
  | nil => rfl
  | cons first rest ih => simp [ih]

theorem grantOnlyAfterCapturedDeadline (old now : Nat) (front suffix : List Nat)
    (d : Nat) (h : d ∈ front)
    (ready : applyDeadlines old ((front ++ suffix).take front.length) ≤ now) :
    d ≤ now := by
  rw [prefixIndependentOfSuffix] at ready
  exact Nat.le_trans (capturedDeadline old front d h) ready

end AdmissionCut

#print axioms AdmissionCut.retained
#print axioms AdmissionCut.capturedDeadline
#print axioms AdmissionCut.prefixIndependentOfSuffix
#print axioms AdmissionCut.grantOnlyAfterCapturedDeadline
