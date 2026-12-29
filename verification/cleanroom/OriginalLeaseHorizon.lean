import Init

/- Source-blind F13 observation horizon, not lease ownership or write permission.
   Monotonic and wall observations are supplied by an independently justified
   paired-sample adapter at original acknowledgement / observation boundaries.
   No resampling of remaining wall time is used to establish a later horizon. -/
namespace OriginalLeaseHorizon

structure Horizon where
  cutoff : Nat -- immutable original observation cutoff
  effectiveCutoff : Nat -- may tighten, never extend within this horizon
  wallExpiry : Nat
  closed : Bool
  deriving DecidableEq, Repr

def establish (start duration sampleMono sampleWall wallExpiry : Nat) : Horizon :=
  let cutoff := min (start + duration) (sampleMono + (wallExpiry - sampleWall))
  ⟨cutoff, cutoff, wallExpiry, decide (wallExpiry < sampleWall)⟩

def observeClock (h : Horizon) (nowMono nowWall : Nat) : Horizon :=
  { h with
    effectiveCutoff := min h.effectiveCutoff
      (min h.cutoff (nowMono + (h.wallExpiry - nowWall)))
    closed := h.closed || decide (h.cutoff < nowMono) ||
                  decide (h.effectiveCutoff < nowMono) ||
                  decide (h.wallExpiry < nowWall) }

def permitsObservation (h : Horizon) (nowMono nowWall : Nat) : Bool :=
  !(observeClock h nowMono nowWall).closed

-- Only a newly authenticated successful renewal may propose replacement.
-- After failure this function must not be used to admit another observation.
-- The valid flag covers receipt identity, backend lease semantics and clock
-- premises; the raw wall expiry must not shorten. A fresh valid
-- conservative local projection may be shorter.
def adoptSuccessful (old candidate : Horizon) (valid : Bool) : Horizon :=
  if valid && !old.closed && !candidate.closed &&
      decide (old.wallExpiry <= candidate.wallExpiry) then candidate else old

-- Error or invalid offer cannot change original deadlines. A fresh wall
-- observation may only tighten the local effective cutoff or close it.
def afterFailure (old : Horizon) (nowMono nowWall : Nat) (_offer : Horizon) : Horizon :=
  observeClock old nowMono nowWall

theorem established_duration_bound (s d m w expiry : Nat) :
    (establish s d m w expiry).cutoff <= s+d := by
  exact Nat.min_le_left _ _

theorem established_wall_remaining_bound (s d m w expiry : Nat) :
    (establish s d m w expiry).cutoff <= m+(expiry-w) := by
  exact Nat.min_le_right _ _

theorem failure_never_moves_cutoff (h offer : Horizon) (m w : Nat) :
    (afterFailure h m w offer).cutoff = h.cutoff := rfl

theorem failure_never_moves_wall_expiry (h offer : Horizon) (m w : Nat) :
    (afterFailure h m w offer).wallExpiry = h.wallExpiry := rfl

theorem invalid_offer_not_adopted (h offer : Horizon) :
    adoptSuccessful h offer false = h := rfl

theorem shorter_raw_wall_expiry_not_adopted (h offer : Horizon)
    (lt : offer.wallExpiry < h.wallExpiry) :
    adoptSuccessful h offer true = h := by
  simp [adoptSuccessful, Nat.not_le_of_lt lt]

theorem closed_is_sticky (h : Horizon) (m w : Nat) (hc : h.closed = true) :
    (observeClock h m w).closed = true := by simp [observeClock, hc]

theorem strict_after_mono_is_closed (h : Horizon) (m w : Nat) (lt : h.cutoff < m) :
    permitsObservation h m w = false := by simp [permitsObservation, observeClock, lt]

theorem strict_after_wall_is_closed (h : Horizon) (m w : Nat) (lt : h.wallExpiry < w) :
    permitsObservation h m w = false := by simp [permitsObservation, observeClock, lt]

-- Exact equality is permitted only if the other bound and prior history
-- permit it. This is observation of an already-issued reply, not admission
-- of a new request.
theorem equal_both_open (h : Horizon) (hc : h.closed = false)
    (he : h.effectiveCutoff = h.cutoff) :
    permitsObservation h h.cutoff h.wallExpiry = true := by
  simp [permitsObservation, observeClock, hc, he]

theorem effective_no_later_than_original (h : Horizon) (m w : Nat) :
    (observeClock h m w).effectiveCutoff <= h.cutoff := by
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

theorem effective_never_extends (h : Horizon) (m w : Nat) :
    (observeClock h m w).effectiveCutoff <= h.effectiveCutoff := by
  exact Nat.min_le_left _ _

-- Valid raw renewal can tighten a conservative mono projection.
example : adoptSuccessful ⟨10, 10, 110, false⟩ ⟨8, 8, 111, false⟩ true =
    ⟨8, 8, 111, false⟩ := rfl
-- Fresh wall sample tightens before expiry, rollback cannot undo the tightening.
def tightened := observeClock (establish 0 20 0 100 110) 4 109
example : tightened.effectiveCutoff = 5 := rfl
example : (observeClock tightened 5 101).effectiveCutoff = 5 := rfl
example : permitsObservation tightened 6 101 = false := rfl

-- A late sample with remaining=0 cannot reset the original cutoff.
def exampleOriginal := establish 0 15 0 100 110
def exampleLateOffer := establish 0 99 11 110 110
example : (afterFailure exampleOriginal 11 110 exampleLateOffer).cutoff = 10 := rfl
example : permitsObservation (afterFailure exampleOriginal 11 110 exampleLateOffer) 11 109 = false := rfl

-- Wall crossed its expiry before monotonic cap; later rollback cannot reopen.
def rollbackExample := observeClock (establish 0 20 0 100 110) 4 111
example : permitsObservation rollbackExample 5 102 = false := rfl

end OriginalLeaseHorizon

#print axioms OriginalLeaseHorizon.established_duration_bound
#print axioms OriginalLeaseHorizon.established_wall_remaining_bound
#print axioms OriginalLeaseHorizon.failure_never_moves_cutoff
#print axioms OriginalLeaseHorizon.failure_never_moves_wall_expiry
#print axioms OriginalLeaseHorizon.invalid_offer_not_adopted
#print axioms OriginalLeaseHorizon.shorter_raw_wall_expiry_not_adopted
#print axioms OriginalLeaseHorizon.closed_is_sticky
#print axioms OriginalLeaseHorizon.strict_after_mono_is_closed
#print axioms OriginalLeaseHorizon.strict_after_wall_is_closed
#print axioms OriginalLeaseHorizon.equal_both_open

#print axioms OriginalLeaseHorizon.effective_no_later_than_original
#print axioms OriginalLeaseHorizon.effective_never_extends
