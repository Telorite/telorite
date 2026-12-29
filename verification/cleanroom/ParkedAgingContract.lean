import Std
namespace ParkedAging

-- Logical identity is the original enqueue sequence. readyAt is the
-- public aging origin; parking never gives a new age or FIFO sequence.
structure Ticket where
  seq : Nat
  base : Nat
  readyAt : Nat
  weight : Nat
  deriving DecidableEq, Repr

-- Published configuration requires boost spanning the complete range.
-- For u8 priorities, 255 is the least such cap; a larger cap has the
-- same observable saturated result.
def effective (quantum now : Nat) (t : Ticket) : Nat :=
  min (t.base + min ((now - t.readyAt) / quantum) 255) 255

def rankLE (quantum now : Nat) (a b : Ticket) : Prop :=
  effective quantum now a > effective quantum now b ∨
    (effective quantum now a = effective quantum now b ∧ a.seq ≤ b.seq)

instance (quantum now : Nat) (a b : Ticket) : Decidable (rankLE quantum now a b) := by
  unfold rankLE
  infer_instance

theorem priorityBound (q now : Nat) (t : Ticket) : effective q now t ≤ 255 := by
  unfold effective
  omega

theorem priorityMonotone (q earlier now : Nat) (t : Ticket) (h : earlier ≤ now) :
    effective q earlier t ≤ effective q now t := by
  have hd : (earlier-t.readyAt)/q ≤ (now-t.readyAt)/q :=
    Nat.div_le_div_right (Nat.sub_le_sub_right h _)
  unfold effective
  omega

theorem matureAt (q now : Nat) (t : Ticket)
    (h : 255 - t.base ≤ (now-t.readyAt)/q) : effective q now t = 255 := by
  unfold effective
  omega

theorem rankRefl (q now : Nat) (a : Ticket) : rankLE q now a a := by
  unfold rankLE
  omega

theorem rankTotal (q now : Nat) (a b : Ticket) :
    rankLE q now a b ∨ rankLE q now b a := by
  unfold rankLE
  omega

theorem rankTrans (q now : Nat) (a b c : Ticket)
    (ab : rankLE q now a b) (bc : rankLE q now b c) : rankLE q now a c := by
  unfold rankLE at *
  omega

theorem rankAntisym (q now : Nat) (a b : Ticket)
    (ab : rankLE q now a b) (ba : rankLE q now b a) :
    a.seq = b.seq ∧ effective q now a = effective q now b := by
  unfold rankLE at *
  omega

theorem distinctPriorityWins (q now : Nat) (a b : Ticket)
    (h : effective q now a > effective q now b) :
    rankLE q now a b ∧ ¬rankLE q now b a := by
  unfold rankLE
  omega

theorem tieOlderWins (q now : Nat) (a b : Ticket)
    (tie : effective q now a = effective q now b) (older : a.seq < b.seq) :
    rankLE q now a b ∧ ¬rankLE q now b a := by
  unfold rankLE
  omega

theorem matureOlderWins (q now : Nat) (a b : Ticket)
    (mature : effective q now a = 255) (older : a.seq < b.seq) :
    rankLE q now a b ∧ ¬rankLE q now b a := by
  have bound := priorityBound q now b
  unfold rankLE
  omega

theorem rankIndependentOfWeight (q now w z : Nat) (a b : Ticket) :
    rankLE q now {a with weight := w} {b with weight := z} ↔ rankLE q now a b := by
  rfl

-- Selection examines the current rank of every otherwise eligible
-- contender; the physical list order is deliberately irrelevant.
def best (q now : Nat) (first : Ticket) : List Ticket → Ticket
  | [] => first
  | t::ts =>
      let winner := best q now t ts
      if rankLE q now first winner then first else winner

theorem bestMember (q now : Nat) (first : Ticket) (rest : List Ticket) :
    best q now first rest ∈ first::rest := by
  induction rest generalizing first with
  | nil => simp [best]
  | cons t ts ih =>
    simp only [best]
    split
    · simp
    · exact List.mem_cons_of_mem _ (ih t)

theorem bestDominates (q now : Nat) (first : Ticket) (rest : List Ticket)
    (x : Ticket) (hx : x ∈ first::rest) : rankLE q now (best q now first rest) x := by
  induction rest generalizing first with
  | nil =>
    simp at hx
    subst x
    exact rankRefl q now first
  | cons t ts ih =>
    simp only [best]
    by_cases win : rankLE q now first (best q now t ts)
    · rw [ite_eq_left win]
      rcases List.mem_cons.mp hx with rfl | tail
      · exact rankRefl q now x
      · exact rankTrans q now first (best q now t ts) x win (ih t tail)
    · rw [ite_eq_right win]
      rcases List.mem_cons.mp hx with rfl | tail
      · exact (rankTotal q now x (best q now t ts)).resolve_left win
      · exact ih t tail

-- Same members in a different physical container order give the same
-- rank and sequence; distinct sequence numbers identify one logical ticket.
theorem bestPermutation (q now : Nat) (a b : Ticket) (as bs : List Ticket)
    (p : (a::as).Perm (b::bs)) :
    (best q now a as).seq = (best q now b bs).seq ∧
    effective q now (best q now a as) = effective q now (best q now b bs) := by
  have mab := p.mem_iff.mp (bestMember q now a as)
  have mba := p.mem_iff.mpr (bestMember q now b bs)
  exact rankAntisym q now _ _ (bestDominates q now a as _ mba) (bestDominates q now b bs _ mab)

-- If candidate x has matured and predates every other contender,
-- the winner's logical identity is x (not merely any priority-255 offer).
theorem matureOldestSelected (q now : Nat) (x first : Ticket) (rest : List Ticket)
    (mem : x ∈ first::rest) (mature : effective q now x = 255)
    (old : ∀ t ∈ first::rest, x.seq ≤ t.seq) :
    (best q now first rest).seq = x.seq := by
  let winner := best q now first rest
  have hw := bestMember q now first rest
  have hd := bestDominates q now first rest x mem
  have oldw : x.seq ≤ winner.seq := old winner hw
  have bound := priorityBound q now winner
  change rankLE q now winner x at hd
  change winner.seq = x.seq
  unfold rankLE at hd
  omega

-- A priority-converged older ticket may have been behind a higher
-- priority younger ticket at initial park time. The later comparison
-- is against now, not a rank cached at either parking or rearm.
theorem twoConverged (q now : Nat) (a b : Ticket)
    (tie : effective q now a = effective q now b) (old : a.seq < b.seq) :
    best q now b [a] = a := by
  have h := (tieOlderWins q now a b tie old).2
  simp [best, h]

structure Hold where
  parked : List Ticket
  openAt : Nat
  now : Nat
  parkedAt : Nat
  deriving DecidableEq, Repr

def elapse (h : Hold) (now : Nat) : Hold := {h with now := now}
def arrive (h : Hold) (t : Ticket) : Hold := {h with parked := h.parked ++ [t]}
def selectAtExpiry (q : Nat) (h : Hold) : Option Ticket :=
  if h.openAt ≤ h.now then
    match h.parked with
    | [] => none
    | first::rest => some (best q h.now first rest)
  else none

theorem noEarlySelection (q : Nat) (h : Hold) (before : h.now < h.openAt) :
    selectAtExpiry q h = none := by
  simp [selectAtExpiry, show ¬ h.openAt ≤ h.now by omega]

theorem expiryUsesCurrentRank (q : Nat) (h : Hold) (chosen x : Ticket)
    (sel : selectAtExpiry q h = some chosen) (mem : x ∈ h.parked) :
    rankLE q h.now chosen x := by
  cases h with
  | mk ps deadline now atPark =>
    cases ps with
    | nil => simp at mem
    | cons t ts =>
      simp [selectAtExpiry] at sel
      obtain ⟨_,rfl⟩ := sel
      exact bestDominates q now t ts x mem

theorem expiryOlderAfterArrival (q : Nat) (h : Hold) (chosen x t : Ticket)
    (sel : selectAtExpiry q (arrive h t) = some chosen)
    (mem : x ∈ h.parked) (old : ∀ u ∈ h.parked, x.seq ≤ u.seq)
    (later : x.seq < t.seq) (mature : effective q h.now x = 255) :
    chosen.seq = x.seq := by
  cases h with
  | mk ps deadline now atPark =>
    cases ps with
    | nil => simp at mem
    | cons a rest =>
      have opened : deadline ≤ now := by
        by_cases ok : deadline ≤ now
        · exact ok
        · simp [selectAtExpiry, arrive, ok] at sel
      simp [selectAtExpiry, arrive, opened] at sel
      subst chosen
      apply matureOldestSelected q now x a (rest ++ [t])
      · simp at mem ⊢
        rcases mem with rfl | hit
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hit)
      · exact mature
      · intro u hu
        simp at hu
        rcases hu with rfl | tail
        · exact old u (by simp)
        · rcases tail with hit | rfl
          · exact old u (by simp [hit])
          · omega

-- Arbitrary finite wait intervals: these abstract transitions only
-- advance monotone time and append logically younger arrivals. They
-- neither grant, cancel nor change a ticket's original sequence/age.
inductive WaitTrace : Hold → Hold → Prop
 | refl (h) : WaitTrace h h
 | time {h k} (prev : WaitTrace h k) (now : Nat) (forward : k.now ≤ now) :
   WaitTrace h (elapse k now)
 | add {h k} (prev : WaitTrace h k) (t : Ticket)
     (younger : ∀ u ∈ k.parked, u.seq < t.seq) :
   WaitTrace h (arrive k t)

theorem waitTimeMonotone {h k : Hold} (trace : WaitTrace h k) :
    h.now ≤ k.now := by
  induction trace with
  | refl => exact Nat.le_refl _
  | time _ _ forward ih => exact Nat.le_trans ih forward
  | add _ _ _ ih => exact ih

theorem waitRetains {h k : Hold} (trace : WaitTrace h k) (x : Ticket)
    (mem : x ∈ h.parked) : x ∈ k.parked := by
  induction trace with
  | refl => exact mem
  | time _ _ _ ih => exact ih
  | add _ _ _ ih => exact List.mem_append_left _ ih

theorem waitOldestRetains {h k : Hold} (trace : WaitTrace h k) (x : Ticket)
    (mem : x ∈ h.parked) (old : ∀ u ∈ h.parked, x.seq ≤ u.seq) :
    ∀ u ∈ k.parked, x.seq ≤ u.seq := by
  induction trace with
  | refl => exact old
  | time _ _ _ ih => exact ih
  | @add k prev t later ih =>
      intro u hu
      change u ∈ k.parked ++ [t] at hu
      rcases List.mem_append.mp hu with left | right
      · exact ih u left
      · simp at right
        subst u
        exact Nat.le_of_lt (later x (waitRetains prev x mem))

theorem waitMatureRemains {h k : Hold} (trace : WaitTrace h k) (q : Nat) (x : Ticket)
    (mature : effective q h.now x = 255) : effective q k.now x = 255 := by
  have monotone := priorityMonotone q h.now k.now x (waitTimeMonotone trace)
  have bound := priorityBound q k.now x
  omega

-- At arbitrary later expiry, even if the previous physical order
-- reflected lower priority, the oldest matured contender wins.
theorem waitExpiryMatureOldest {h k : Hold} (trace : WaitTrace h k)
    (q : Nat) (x chosen : Ticket)
    (mem : x ∈ h.parked) (old : ∀ u ∈ h.parked, x.seq ≤ u.seq)
    (mature : effective q k.now x = 255)
    (sel : selectAtExpiry q k = some chosen) : chosen.seq = x.seq := by
  have memk := waitRetains trace x mem
  have oldk := waitOldestRetains trace x mem old
  have hd := expiryUsesCurrentRank q k chosen x sel memk
  have hc : chosen ∈ k.parked := by
    cases k with
    | mk ps deadline now atPark =>
      cases ps with
      | nil => simp at memk
      | cons a rest =>
        simp [selectAtExpiry] at sel
        obtain ⟨_,rfl⟩ := sel
        exact bestMember q now a rest
  have oldc := oldk chosen hc
  have bound := priorityBound q k.now chosen
  unfold rankLE at hd
  omega

def older : Ticket := ⟨2,254,2,2⟩
def younger : Ticket := ⟨3,255,3,2⟩
-- The physical order [younger,older] can be correct at time 10 but not
-- at expiry 20. No rank sorting performed at 10 establishes order at 20.
def parked : Hold := ⟨[younger,older],20,10,10⟩
theorem reviewOldOrderInitially : best 10 10 younger [older] = younger := by decide
theorem reviewNoEarly : selectAtExpiry 10 parked = none := by decide
theorem reviewConvergence : effective 10 20 older = 255 ∧ effective 10 20 younger = 255 := by decide
theorem reviewExpiry : selectAtExpiry 10 (elapse parked 20) = some older := by decide
theorem reviewDistinctHigher : selectAtExpiry 10 ⟨[older,younger],11,11,10⟩ = some younger := by decide

-- Finite independent oracle: compute the documented priority with
-- saturating base+age directly (positive quantum, u8 bases), filter
-- all maxima, take the minimum original sequence among those maxima.
-- This does not reuse either best or rankLE.
def oraclePriority (q now : Nat) (t : Ticket) : Nat :=
  min 255 (t.base + ((now-t.readyAt)/q))

def oracleSeq (q now : Nat) (ts : List Ticket) : Nat :=
  let maxRank := ts.foldl (fun r t => max r (oraclePriority q now t)) 0
  ((ts.filter (fun t => oraclePriority q now t == maxRank)).map Ticket.seq)
    |>.foldl min 100

def finiteCheck : IO Unit := do
  let mut pairCount := 0
  let mut arrivalCount := 0
  let mut convergence := 0
  let mut distinct := 0
  for q in [1,3,10] do
    for pA in [0,1,128,250,253,254,255] do
      for pB in [0,1,128,250,253,254,255] do
        for readyA in [0,1,2,3] do
          for readyB in [0,1,2,3] do
            let a : Ticket := ⟨1,pA,readyA,1+pA%3⟩
            let b : Ticket := ⟨2,pB,readyB,1+pB%3⟩
            for atPark in [3,5,10,20] do
              for deadline in [atPark,atPark+1,atPark+q,atPark+2*q,atPark+255*q] do
                let h : Hold := ⟨[b,a],deadline,atPark,atPark⟩
                if atPark < deadline then
                  unless selectAtExpiry q h == none do
                    throw (IO.userError "selection before hold expiry")
                let expect := oracleSeq q deadline [a,b]
                for physical in [[a,b],[b,a]] do
                  let st : Hold := {h with parked := physical}
                  let w := selectAtExpiry q (elapse st deadline)
                  unless (w.map Ticket.seq) == some expect do
                    throw (IO.userError "expiry rank disagrees with independent maximum/filter/min oracle")
                  pairCount := pairCount + 1
                if oraclePriority q atPark b > oraclePriority q atPark a &&
                    oraclePriority q deadline a == oraclePriority q deadline b then
                  convergence := convergence+1
                if oraclePriority q deadline a != oraclePriority q deadline b then
                  distinct := distinct+1
                for pC in [0,254,255] do
                  let c : Ticket := ⟨3,pC,deadline,1+pC%3⟩
                  let withArrival := arrive (elapse h deadline) c
                  let expected := oracleSeq q deadline [a,b,c]
                  unless (selectAtExpiry q withArrival |>.map Ticket.seq) == some expected do
                    throw (IO.userError "later arrival altered selected dynamic rank")
                  arrivalCount := arrivalCount+1
  unless convergence > 0 && distinct > 0 do
    throw (IO.userError "vacuous convergence or distinct-priority strata")
  IO.println s!"PASS: {pairCount} permutation expiry cases; {arrivalCount} later-arrival expiry cases; {convergence} unequal-to-equal convergence strata; {distinct} distinct-priority strata"

#print axioms priorityBound
#print axioms priorityMonotone
#print axioms matureAt
#print axioms rankRefl
#print axioms rankTotal
#print axioms rankTrans
#print axioms rankAntisym
#print axioms distinctPriorityWins
#print axioms tieOlderWins
#print axioms matureOlderWins
#print axioms rankIndependentOfWeight
#print axioms bestMember
#print axioms bestDominates
#print axioms bestPermutation
#print axioms matureOldestSelected
#print axioms twoConverged
#print axioms noEarlySelection
#print axioms expiryUsesCurrentRank
#print axioms expiryOlderAfterArrival
#print axioms waitTimeMonotone
#print axioms waitRetains
#print axioms waitOldestRetains
#print axioms waitMatureRemains
#print axioms waitExpiryMatureOldest
#print axioms reviewOldOrderInitially
#print axioms reviewNoEarly
#print axioms reviewConvergence
#print axioms reviewExpiry
#print axioms reviewDistinctHigher
end ParkedAging
def main : IO Unit := ParkedAging.finiteCheck
