import Std
namespace WholePass

-- Independent model of a single mature priority class and one global
-- rolling window. Queue order is ticket identity (not lane identity).
structure Ticket where
  id : Nat
  weight : Nat
  deriving DecidableEq, Repr

structure Drain where
  granted : List Ticket
  credit : Nat
  blocked : List Ticket
  deriving DecidableEq, Repr

-- A submission cannot jump the first older ticket that lacks credit.
-- An already fitting older ticket must not lose its opportunity to a
-- younger offer while the implementation promotes/rearms bookkeeping.
def drain (credit : Nat) : List Ticket → Drain
  | [] => ⟨[],credit,[]⟩
  | t::ts =>
      if t.weight ≤ credit then
        let r := drain (credit - t.weight) ts
        ⟨t::r.granted,r.credit,r.blocked⟩
      else ⟨[],credit,t::ts⟩

def appendDrain (r : Drain) (later : List Ticket) : Drain :=
  if r.blocked.isEmpty then
    let s := drain r.credit later
    ⟨r.granted ++ s.granted,s.credit,s.blocked⟩
  else ⟨r.granted,r.credit,r.blocked ++ later⟩

-- Arbitrary later weighted offers do not alter any grant of a blocked
-- prefix; if the older prefix completes, only its residual credit can
-- be used by the later sequence.
theorem cut (credit : Nat) (older later : List Ticket) :
    drain credit (older ++ later) = appendDrain (drain credit older) later := by
  induction older generalizing credit with
  | nil =>
      simp [drain, appendDrain]
  | cons t ts ih =>
      by_cases h : t.weight ≤ credit
      · simp only [List.cons_append, drain, ite_eq_left h]
        rw [ih]
        unfold appendDrain
        cases drain (credit - t.weight) ts with
        | mk g c b =>
          split <;> simp [List.cons_append]
      · simp [drain, h, appendDrain]

def weightSum : List Ticket → Nat
 | [] => 0
 | t::ts => t.weight + weightSum ts

theorem feasibleAll (older : List Ticket) (credit : Nat)
    (h : weightSum older ≤ credit) :
    drain credit older = ⟨older, credit - weightSum older, []⟩ := by
  induction older generalizing credit with
  | nil => simp [weightSum, drain]
  | cons t ts ih =>
      simp only [weightSum] at h ⊢
      have h1 : t.weight ≤ credit := by omega
      have h2 : weightSum ts ≤ credit - t.weight := by omega
      simp only [drain, ite_eq_left h1, ih _ h2]
      rw [show credit - t.weight - weightSum ts = credit - (t.weight + weightSum ts) by omega]

theorem feasiblePrefix (older later : List Ticket) (credit : Nat)
    (h : weightSum older ≤ credit) :
    (drain credit (older ++ later)).granted =
      older ++ (drain (credit-weightSum older) later).granted := by
  rw [cut, feasibleAll older credit h]
  rfl

theorem blockedPrefix (older later : List Ticket) (credit : Nat)
    (h : (drain credit older).blocked.isEmpty = false) :
    (drain credit (older ++ later)).granted = (drain credit older).granted := by
  rw [cut]
  simp [appendDrain, h]

-- Bookkeeping microsteps of a *single* admission pass. A ticket can
-- be physically parked although already logically eligible. Rearm is
-- represented explicitly and does not change mathematical credit.
inductive Phase where
 | rearm | parked | ready
 deriving DecidableEq, Repr

structure State where
  credit : Nat
  older : List Ticket
  later : List Ticket
  phase : Phase
  emitted : List Ticket
  deriving DecidableEq, Repr

def phaseRank : Phase → Nat
 | .rearm => 2
 | .parked => 1
 | .ready => 0

def potential (s : State) : Nat := 3 * s.older.length + phaseRank s.phase

-- These transitions have structural preconditions independent of any
-- Rust heap, lane lifetime, or pass counters. Arrival does not change
-- credit. A physical rearm cannot itself retire logical priority.
def arrive (s : State) (t : Ticket) : State :=
  {s with later := s.later ++ [t]}

def advanceOld (s : State) : Option State :=
  match s.older with
  | [] => none
  | t::ts =>
    match s.phase with
    | .rearm => some {s with phase := .parked}
    | .parked =>
      if t.weight ≤ s.credit then some {s with phase := .ready} else none
    | .ready =>
      if t.weight ≤ s.credit then
        some {s with credit := s.credit - t.weight, older := ts, phase := .rearm, emitted := s.emitted ++ [t]}
      else none

-- Late grants are considered only after the priority-protected prefix
-- is resolved. This is the normative same-window FIFO reservation
-- obligation, not a claim about a candidate implementation.
def admitLate (s : State) : Option State :=
  match s.older, s.later with
  | [], t::ts =>
    if t.weight ≤ s.credit then some {s with credit := s.credit - t.weight, later := ts, emitted := s.emitted ++ [t]} else none
  | _, _ => none

theorem arrivalKeepsPotential (s : State) (t : Ticket) :
    potential (arrive s t) = potential s := rfl

-- Arrival commutes with every possible promotion/rearm/older grant,
-- including the equal-deadline immediate rearm state.
theorem arrivalCommutes (s : State) (t : Ticket) :
    advanceOld (arrive s t) = (advanceOld s).map (fun q => arrive q t) := by
  cases s with
  | mk c o l p e =>
    cases o with
    | nil => rfl
    | cons h ts =>
      cases p <;> by_cases fit : h.weight ≤ c <;> simp [advanceOld, arrive, fit]

theorem lateBlocked (s : State) (h : s.older ≠ []) : admitLate s = none := by
  cases s with
  | mk c o l p e =>
    cases o with
    | nil => contradiction
    | cons a xs => cases l <;> rfl

-- Every actual internal progress step strictly decreases a rank over
-- outstanding protected work. Thus if a runtime schedules these enabled
-- steps fairly, finite stuttering later arrivals cannot stop this prefix.
theorem advanceDecreases (s q : State) (h : advanceOld s = some q) :
    potential q < potential s := by
  cases s with
  | mk c o l p e =>
    cases o with
    | nil => simp [advanceOld] at h
    | cons t ts =>
      cases p
      · simp [advanceOld] at h; subst q; simp [potential, phaseRank]
      · simp [advanceOld] at h; obtain ⟨_,rfl⟩ := h; simp [potential, phaseRank]
      · simp [advanceOld] at h; obtain ⟨_,rfl⟩ := h; simp [potential, phaseRank]; omega

theorem feasibleEnabled (s : State) (t : Ticket) (ts : List Ticket)
    (h : s.older = t::ts) (fit : t.weight ≤ s.credit) :
    ∃ q, advanceOld s = some q := by
  cases s with
  | mk c o l p e =>
    simp at h
    subst o
    cases p <;> simp [advanceOld, fit]

-- Explicit projection to the canonical final pass result. Rearm and
-- promotion preserve it; grant removes exactly the head and consumes
-- exactly its weight, preserving the projection after recording the grant.
def outcome (s : State) : Drain :=
  let d := drain s.credit s.older
  ⟨s.emitted ++ d.granted,d.credit,d.blocked⟩

theorem outcomeArrival (s : State) (t : Ticket) :
    outcome (arrive s t) = outcome s := rfl

theorem outcomeAdvance (s q : State) (h : advanceOld s = some q) :
    outcome q = outcome s := by
  cases s with
  | mk c o l p e =>
    cases o with
    | nil => simp [advanceOld] at h
    | cons t ts =>
      cases p
      · simp [advanceOld] at h; subst q; rfl
      · simp [advanceOld] at h; obtain ⟨_,rfl⟩ := h; rfl
      · simp [advanceOld] at h; obtain ⟨fit,rfl⟩ := h; simp [outcome, drain, fit, List.append_assoc]

inductive Trace : State → State → Prop
 | refl (s) : Trace s s
 | arriving {s q} (h : Trace s q) (t : Ticket) : Trace s (arrive q t)
 | progressing {s q r} (h : Trace s q) (step : advanceOld q = some r) : Trace s r

theorem arbitraryTraceOutcome {s q : State} (h : Trace s q) :
    outcome q = outcome s := by
  induction h with
  | refl => rfl
  | arriving _ t ih => rw [outcomeArrival, ih]
  | progressing _ step ih => rw [outcomeAdvance _ _ step, ih]

-- Count genuine progress transitions, not arbitrary event-loop iterations.
-- Later arrivals may be arbitrarily numerous, and this result remains true.
inductive CountedTrace : Nat → State → State → Prop
 | refl (st) : CountedTrace 0 st st
 | arriving {n st q} (h : CountedTrace n st q) (t : Ticket) :
   CountedTrace n st (arrive q t)
 | progressing {n st q r} (h : CountedTrace n st q) (step : advanceOld q = some r) :
   CountedTrace (n+1) st r

theorem countedProgressBound {n : Nat} {st q : State} (h : CountedTrace n st q) :
    n + potential q ≤ potential st := by
  induction h with
  | refl => simp
  | arriving _ t ih => rw [arrivalKeepsPotential]; exact ih
  | progressing _ step ih =>
    have dec := advanceDecreases _ _ step
    omega

-- Trace endpoint under fair servicing of the prefix: at quiescence no
-- eligible older head can remain. No arbitrary step limit is assumed.
theorem quiescentNoFit (s : State) (t : Ticket) (ts : List Ticket)
    (h : s.older = t :: ts) (q : advanceOld s = none) :
    s.credit < t.weight := by
  by_cases fit : t.weight ≤ s.credit
  · obtain ⟨next,hn⟩ := feasibleEnabled s t ts h fit
    rw [q] at hn
    contradiction
  · omega

def a : Ticket := ⟨1,1⟩
def b : Ticket := ⟨2,1⟩
def c : Ticket := ⟨3,1⟩
def h : Ticket := ⟨4,3⟩
def s : Ticket := ⟨5,1⟩
theorem reviewerControl :
    drain 3 [a,b,c,h] = ⟨[a,b,c],0,[h]⟩ ∧
    drain 3 [a,b,c,h,s] = ⟨[a,b,c],0,[h,s]⟩ := by decide

-- Finite executable checks use a separate maximal-prefix oracle (sum
-- of each prefix), not a copy of the drain recursion.
def maximalPrefix (credit : Nat) (tickets : List Ticket) : Drain :=
  let n := ((List.range (tickets.length+1)).filter
      (fun i => weightSum (tickets.take i) ≤ credit)).getLast!
  ⟨tickets.take n,credit-weightSum (tickets.take n),tickets.drop n⟩

def weights (cap : Nat) : Nat → List (List Nat)
 | 0 => [[]]
 | n+1 => [] :: (List.range cap).flatMap (fun w => (weights cap n).map (fun ws => (w+1)::ws))

def tickets (offset : Nat) (ws : List Nat) : List Ticket :=
  ws.zipIdx.map (fun (w,i) => ⟨offset+i,w⟩)

def finish : Nat → State → State
 | 0, st => st
 | n+1, st => match advanceOld st with
   | none => st
   | some q => finish n q

def finiteCheck : IO Unit := do
  let mut count := 0
  for cap in [1,2,3,4] do
    for credit in List.range (cap+1) do
      for ow in weights cap 4 do
        let older := tickets 1 ow
        let expected := maximalPrefix credit older
        unless drain credit older == expected do
          throw (IO.userError "canonical prefix disagrees with prefix-sum oracle")
        for lw in weights cap 2 do
          let later := tickets (1+older.length) lw
          let allExpected := maximalPrefix credit (older ++ later)
          unless drain credit (older ++ later) == allExpected do
            throw (IO.userError "later arrivals changed greedy prefix")
          for phase in [Phase.rearm,Phase.parked,Phase.ready] do
            let st : State := ⟨credit,older,later,phase,[]⟩
            let q := finish (3*older.length+3) st
            unless advanceOld q == none do
              throw (IO.userError "prefix failed to quiesce")
            unless q.emitted == expected.granted && q.credit == expected.credit &&
                q.older == expected.blocked do
              throw (IO.userError "microstep result differs from prefix-sum oracle")
            if !q.older.isEmpty then
              unless admitLate q == none do
                throw (IO.userError "late admission during blocked prefix")
            count := count + 1
  IO.println s!"PASS: {count} finite mixed-weight prefix/phase/later cases"

#print axioms cut
#print axioms feasibleAll
#print axioms feasiblePrefix
#print axioms blockedPrefix
#print axioms arrivalKeepsPotential
#print axioms arrivalCommutes
#print axioms lateBlocked
#print axioms advanceDecreases
#print axioms feasibleEnabled
#print axioms outcomeArrival
#print axioms outcomeAdvance
#print axioms arbitraryTraceOutcome
#print axioms countedProgressBound
#print axioms quiescentNoFit
#print axioms reviewerControl
end WholePass
def main : IO Unit := WholePass.finiteCheck
