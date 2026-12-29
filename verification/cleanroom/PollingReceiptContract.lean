import Std
namespace DurablePolling

/-- Prefix lengths are positions in a fixed ordered logical receipt sequence,
not contiguous Telegram update IDs. Actual store and locally confirmed state
are distinct; the watermark records only a locally issued ACK prefix. -/
structure State where
  owner : Nat := 0
  live : Bool := true
  persisted : Nat := 0
  confirmed : Nat := 0
  available : Nat := 0
  watermark : Option Nat := none
  pending : Bool := false
  deriving DecidableEq, BEq, Repr

def issued (s : State) : Nat := s.watermark.getD 0
def initial : State := {}

def insert (p identity : Nat) : Nat := max p identity
def unknownPersist (s : State) (didPersist : Bool) : Nat :=
  if didPersist then insert s.persisted (s.confirmed+1) else s.persisted

def Inv (s : State) : Prop :=
  issued s ≤ s.confirmed ∧ s.confirmed ≤ s.persisted ∧
  s.confirmed ≤ s.available ∧
  (s.pending = true → s.live = true ∧ s.confirmed < s.available)

inductive Interrupt
  | unknownOutcome | stop | drop
  deriving DecidableEq, BEq, Repr

inductive Event
  | fetched (owner n : Nat)
  | begin (owner : Nat)
  | receipt (owner : Nat)
  | interrupt (owner : Nat) (cause : Interrupt) (didPersist : Bool)
  | halt (owner : Nat) (cause : Interrupt)
  | ack (owner : Nat)
  | newOwner (baseline : Option Nat)
  deriving DecidableEq, BEq, Repr

def tag : Event → Option Nat
  | .fetched o _ | .begin o | .receipt o | .interrupt o _ _ | .halt o _ | .ack o => some o
  | .newOwner _ => none

/-- Successful receipt admits exactly the next identity. An interrupted storage
operation may or may not persist but does not confer local confirmation.
Halt without pending work differs from an interrupted pending hook.
A fresh owner enters only with an explicit, externally trusted baseline. -/
inductive Step : State → Event → State → Prop where
  | fetch (s : State) (n : Nat) (hl : s.live = true) (hp : s.pending = false) :
      Step s (.fetched s.owner n)
        {s with available := max s.available (s.confirmed+n)}
  | begin (s : State) (hl : s.live = true) (hp : s.pending = false)
      (nextAvailable : s.confirmed < s.available) :
      Step s (.begin s.owner) {s with pending := true}
  | receipt (s : State) (hl : s.live = true) (hp : s.pending = true) :
      Step s (.receipt s.owner)
        {s with persisted := insert s.persisted (s.confirmed+1),
                confirmed := s.confirmed+1, pending := false}
  | interrupt (s : State) (cause : Interrupt) (didPersist : Bool)
      (hl : s.live = true) (hp : s.pending = true) :
      Step s (.interrupt s.owner cause didPersist)
        {s with persisted := unknownPersist s didPersist, live := false, pending := false}
  | halt (s : State) (cause : Interrupt) (hl : s.live = true) (hp : s.pending = false) :
      Step s (.halt s.owner cause) {s with live := false}
  | ack (s : State) (hl : s.live = true) (hp : s.pending = false) :
      Step s (.ack s.owner)
        {s with watermark := if issued s < s.confirmed then some s.confirmed else s.watermark}
  | fresh (s : State) (baseline : Option Nat) (dead : s.live = false)
      (trusted : baseline.getD 0 ≤ s.confirmed) :
      Step s (.newOwner baseline)
        ⟨s.owner+1,true,s.persisted,baseline.getD 0,baseline.getD 0,baseline,false⟩

theorem initialInv : Inv initial := by simp [Inv,issued,initial]

theorem stepInv {s t : State} {e : Event} (hi : Inv s) (h : Step s e t) :
    Inv t := by
  rcases hi with ⟨ha,hp,hf,hpending⟩
  cases h with
  | fetch n hl hnp =>
    simp [Inv,issued,hnp] at *
    omega
  | begin hl hnp hn =>
    simp [Inv,issued,hl,hn] at *
    omega
  | receipt hl hpend =>
    have hn := hpending hpend
    simp [Inv,issued,insert] at *
    omega
  | interrupt cause didPersist hl hpend =>
    cases didPersist <;> simp [Inv,issued,unknownPersist,insert] at * <;> omega
  | halt cause hl hnp =>
    simp [Inv,issued,hnp] at *
    omega
  | ack hl hnp =>
    by_cases hlt : s.watermark.getD 0 < s.confirmed <;>
      simp [Inv,issued,hnp,hlt] at * <;> omega
  | fresh baseline dead trusted =>
    simp [Inv,issued]
    omega

inductive Reach : State → Prop
  | init : Reach initial
  | next {s t : State} {e : Event} : Reach s → Step s e t → Reach t

theorem reachableInvariant (s : State) (h : Reach s) : Inv s := by
  induction h with
  | init => exact initialInv
  | next _ step ih => exact stepInv ih step

theorem noAckBeyondConfirmed (s : State) (h : Reach s) :
    issued s ≤ s.confirmed ∧ s.confirmed ≤ s.persisted :=
  ⟨(reachableInvariant s h).1,(reachableInvariant s h).2.1⟩

/-- A locally permitted yield is bounded by the current confirmed prefix.
This is an admission predicate, not an exactly-once handler guarantee. -/
def mayYield (s : State) (identity : Nat) : Prop :=
  s.live = true ∧ 0 < identity ∧ identity ≤ s.confirmed

theorem yieldRequiresDurable (s : State) (identity : Nat) (r : Reach s)
    (h : mayYield s identity) : identity ≤ s.persisted :=
  Nat.le_trans h.2.2 (reachableInvariant s r).2.1

theorem deadCannotYield (s : State) (identity : Nat) (dead : s.live = false) :
    ¬ mayYield s identity := by simp [mayYield,dead]

theorem eventOwner {s t : State} {e : Event} (h : Step s e t) (o : Nat)
    (ht : tag e = some o) : o = s.owner := by
  cases h <;> simp [tag] at ht <;> omega

theorem deadCannotAct {s t : State} {e : Event} (h : Step s e t)
    (dead : s.live = false) : tag e = none := by
  cases h <;> simp_all [tag]

theorem freshOwnerChangesId (s t : State) (b : Option Nat)
    (h : Step s (.newOwner b) t) : t.owner = s.owner+1 := by cases h; rfl

theorem freshNoSkipUnconfirmed (s t : State) (b : Option Nat)
    (h : Step s (.newOwner b) t) :
    t.confirmed ≤ s.confirmed ∧ t.watermark = b ∧ t.available = t.confirmed := by
  cases h
  simp_all

theorem oldOwnerCannotActAfterFresh {s t q : State} {b : Option Nat} {e : Event}
    (h : Step s (.newOwner b) t) (h' : Step t e q)
    (old : tag e = some s.owner) : False := by
  have fresh := freshOwnerChangesId s t b h
  have owns := eventOwner h' s.owner old
  omega

theorem persistedNeverShrinks {s t : State} {e : Event} (h : Step s e t) :
    s.persisted ≤ t.persisted := by
  cases h <;> simp [insert,unknownPersist] <;> try omega
  split <;> omega

theorem watermarkMonotoneWithinOwner {s t : State} {e : Event} (h : Step s e t)
    (same : s.owner = t.owner) : issued s ≤ issued t := by
  cases h <;> simp [issued] at *
  by_cases hlt : s.watermark.getD 0 < s.confirmed <;> simp [hlt] <;> omega

theorem confirmedMonotoneWithinOwner {s t : State} {e : Event} (h : Step s e t)
    (same : s.owner = t.owner) : s.confirmed ≤ t.confirmed := by
  cases h <;> simp_all <;> omega

theorem confirmedOnlyReceipt {s t : State} {e : Event} (h : Step s e t)
    (same : s.owner = t.owner) (advanced : s.confirmed < t.confirmed) :
    e = .receipt s.owner ∧ t.confirmed = s.confirmed+1 := by
  cases h <;> simp_all <;> omega

theorem interruptionPoisons {s t : State} {o : Nat} {c : Interrupt} {p : Bool}
    (h : Step s (.interrupt o c p) t) :
    t.live = false ∧ t.pending = false ∧ t.confirmed = s.confirmed ∧
    t.watermark = s.watermark ∧ t.owner = s.owner := by cases h; simp

theorem replayIdempotent (persisted identity : Nat) (already : identity ≤ persisted) :
    insert persisted identity = persisted := by simp [insert,already]

theorem emptyFetchUntouched {s t : State} {o : Nat}
    (h : Step s (.fetched o 0) t) (hi : Inv s) : t = s := by
  cases h
  rcases hi with ⟨_,_,hf,_⟩
  simp [Nat.max_eq_left hf]

theorem pendingAckImpossible (s t : State) (o : Nat) (pending : s.pending = true) :
    ¬ Step s (.ack o) t := by
  intro h
  cases h
  simp_all

theorem noProgressAckUntouched {s t : State} {o : Nat}
    (h : Step s (.ack o) t) (same : issued s = s.confirmed) :
    t.watermark = s.watermark := by
  cases h
  simp [same]

theorem ackIfProgressExact {s t : State} {o : Nat}
    (h : Step s (.ack o) t) (progress : issued s < s.confirmed) :
    t.watermark = some s.confirmed := by
  cases h
  simp [progress]

/-- Selection of subscriptions is explicit value priority, not a test of
non-emptiness. None derives automatically; Some [] remains Some []. -/
def subscription (explicit : Option (List Nat)) (derived : List Nat) : List Nat :=
  explicit.getD derived

theorem explicit_empty (derived : List Nat) :
    subscription (some []) derived = [] := rfl
theorem explicit_exact (xs derived : List Nat) :
    subscription (some xs) derived = xs := rfl
theorem automatic_only_unset (derived : List Nat) :
    subscription none derived = derived := rfl

#print axioms initialInv
#print axioms stepInv
#print axioms reachableInvariant
#print axioms noAckBeyondConfirmed
#print axioms yieldRequiresDurable
#print axioms deadCannotYield
#print axioms eventOwner
#print axioms deadCannotAct
#print axioms freshOwnerChangesId
#print axioms freshNoSkipUnconfirmed
#print axioms oldOwnerCannotActAfterFresh
#print axioms persistedNeverShrinks
#print axioms watermarkMonotoneWithinOwner
#print axioms confirmedMonotoneWithinOwner
#print axioms confirmedOnlyReceipt
#print axioms interruptionPoisons
#print axioms replayIdempotent
#print axioms emptyFetchUntouched
#print axioms pendingAckImpossible
#print axioms noProgressAckUntouched
#print axioms ackIfProgressExact
#print axioms explicit_empty
#print axioms explicit_exact
#print axioms automatic_only_unset
end DurablePolling
