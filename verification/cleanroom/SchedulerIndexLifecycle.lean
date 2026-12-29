import Std
namespace SchedulerIndexLifecycle

-- Logical positions, not physical heap nodes. A parked unsaturated
-- ticket carries its independently computed next age deadline.
inductive Position where
 | candidate
 | parked (scope : Nat) (nextAge : Option Nat)
 | blocked (scope deadline : Nat)
 | delayed
 | inFlight
 deriving DecidableEq, Repr

structure Ticket where
 id : Nat
 seq : Nat
 readyAt : Nat
 priority : Nat -- effective rank sampled for this arbitration cut
 generation : Nat
 pos : Position
 deriving DecidableEq, Repr

structure Key where
 id : Nat
 seq : Nat
 priority : Nat
 deriving DecidableEq, Repr

def key (t : Ticket) : Key := ⟨t.id,t.seq,t.priority⟩

-- The canonical lane FIFO and effective externally arbitrated key.
structure Lane where
 pending : List Ticket
 free : Bool
 representative : Option Key
 deriving DecidableEq, Repr

def expectedLane (pending : List Ticket) (free : Bool) : Option Key :=
  if free then
    match pending with
    | t::_ => if t.pos == .candidate then some (key t) else none
    | [] => none
  else none

def laneValid (l : Lane) : Prop :=
  l.representative = expectedLane l.pending l.free

def offer (free : Bool) (t : Ticket) : Option Key :=
  if free && t.pos == .candidate then some (key t) else none

def queue (l : Lane) (t : Ticket) : Lane :=
  match l.pending with
  | [] => {l with pending := [t], representative := offer l.free t}
  | _::_ => {l with pending := l.pending ++ [t]}

def withdraw (l : Lane) (id : Nat) : Lane :=
  match l.pending with
  | [] => l
  | t::ts =>
      if t.id == id then
        {l with pending := ts, representative := ts.head?.bind (offer l.free)}
      else l

-- Replacement considers only a ready pending head already selected
-- by the coalesce identity. The caller-side validator excludes delayed,
-- incompatible, or in-flight replacements. Queue position/age inherited.
def replacement (old : Ticket) (newId newPriority newGen : Nat) : Ticket :=
  {old with id := newId, priority := newPriority, generation := newGen, pos := if old.priority == newPriority then old.pos else .candidate}

def replaceHead (l : Lane) (oldId newId newPriority newGen : Nat) : Lane :=
  match l.pending with
  | [] => l
  | t::ts =>
      if t.id == oldId then
        let n := replacement t newId newPriority newGen
        -- One atomic edit of canonical head, and effective representative;
        -- no successor is published between old removal and final head.
        {l with pending := n::ts, representative := offer l.free n}
      else l

def setFree (l : Lane) (free : Bool) : Lane :=
  {l with free := free, representative := l.pending.head?.bind (offer free)}

def editHead (l : Lane) (p : Position) (priority : Nat) : Lane :=
  match l.pending with
  | [] => l
  | t::ts =>
      let n := {t with pos := p, priority := priority}
      {l with pending := n::ts, representative := offer l.free n}

-- Rebase function is assumed injective/order-preserving over all live
-- logical sequences; this proves the key refresh, not rebase arithmetic.
def rebaseLane (l : Lane) (f : Nat → Nat) : Lane :=
  let pending := l.pending.map fun t => {t with seq := f t.seq}
  {l with pending := pending, representative := pending.head?.bind (offer l.free)}

theorem offerExpected (t : Ticket) (ts : List Ticket) (free : Bool) :
    offer free t = expectedLane (t::ts) free := by
  cases free <;> simp [offer, expectedLane]

theorem headExpected (ts : List Ticket) (free : Bool) :
    ts.head?.bind (offer free) = expectedLane ts free := by
  cases ts with
  | nil => cases free <;> rfl
  | cons t ts => exact offerExpected t ts free

theorem queuePreserves (l : Lane) (t : Ticket) (h : laneValid l) :
    laneValid (queue l t) := by
  cases l with
  | mk pending free rep =>
    cases pending with
    | nil => exact offerExpected t [] free
    | cons a xs =>
      simpa [queue, laneValid, expectedLane] using h

theorem withdrawPreserves (l : Lane) (id : Nat) (h : laneValid l) :
    laneValid (withdraw l id) := by
  cases l with
  | mk pending free rep =>
    cases pending with
    | nil => exact h
    | cons t ts =>
      by_cases hit : t.id = id
      · simp [withdraw, hit, laneValid, headExpected]
      · simp [withdraw, hit, laneValid] at *; exact h

theorem replacePreserves (l : Lane) (a b p g : Nat) (h : laneValid l) :
    laneValid (replaceHead l a b p g) := by
  cases l with
  | mk pending free rep =>
    cases pending with
    | nil => exact h
    | cons t ts =>
      by_cases hit : t.id = a
      · simp [replaceHead, hit, laneValid]
        exact offerExpected _ _ _
      · simp [replaceHead, hit, laneValid] at *; exact h

theorem freePreserves (l : Lane) (free : Bool) : laneValid (setFree l free) := by
  simp [setFree, laneValid, headExpected]

theorem editPreserves (l : Lane) (p : Position) (priority : Nat) (h : laneValid l) :
    laneValid (editHead l p priority) := by
  cases l with
  | mk pending free rep =>
    cases pending with
    | nil => exact h
    | cons t ts => exact offerExpected _ _ _

theorem rebasePreserves (l : Lane) (f : Nat → Nat) : laneValid (rebaseLane l f) := by
  exact headExpected _ _

-- Changed-priority ready replacement always arbitrates using its own
-- key, old position and ready origin, independently of any successor.
theorem replaceHeadIdentity (t : Ticket) (ts : List Ticket) (oldRep : Option Key)
    (newId p g : Nat) (changed : t.priority ≠ p) :
    let l : Lane := ⟨t::ts,true,oldRep⟩
    let r := replaceHead l t.id newId p g
    r.pending = ({t with id:=newId,priority:=p,generation:=g,pos:=.candidate}::ts)
      ∧ r.representative = some ⟨newId,t.seq,p⟩ := by
  simp [replaceHead, replacement, changed, offer, key]

theorem samePriorityPreservesPosition (t : Ticket) (ts : List Ticket) (free : Bool)
    (rep : Option Key) (newId g : Nat) :
    (replaceHead ⟨t::ts,free,rep⟩ t.id newId t.priority g).pending =
      {t with id:=newId,generation:=g}::ts := by
  simp [replaceHead, replacement]

theorem lateOldCancelNoop (t : Ticket) (ts : List Ticket) (free : Bool) (rep : Option Key)
    (newId p g : Nat) (fresh : t.id ≠ newId) :
    let r := replaceHead ⟨t::ts,free,rep⟩ t.id newId p g
    withdraw r t.id = r := by
  simp [replaceHead, replacement, withdraw, show newId ≠ t.id by exact Ne.symm fresh]

theorem lowerPrioritySuccessorCannotRepresent (l : Lane) (t : Ticket) (ts : List Ticket)
    (h : laneValid l) (head : l.pending = t::ts) (free : l.free = true)
    (eligible : t.pos = .candidate) : l.representative = some (key t) := by
  unfold laneValid at h
  simp [head, free, eligible, expectedLane] at h
  exact h

-- Invariant induction over arbitrary finite lifecycle cuts, with no
-- assumptions on the previous physical representative at new key edits.
inductive LaneTrace : Lane → Lane → Prop
 | refl (l) : LaneTrace l l
 | queued {a b} (prev : LaneTrace a b) (t : Ticket) : LaneTrace a (queue b t)
 | withdrawn {a b} (prev : LaneTrace a b) (id : Nat) : LaneTrace a (withdraw b id)
 | replaced {a b} (prev : LaneTrace a b) (oldId newId p g : Nat) :
     LaneTrace a (replaceHead b oldId newId p g)
 | freed {a b} (prev : LaneTrace a b) (free : Bool) : LaneTrace a (setFree b free)
 | edited {a b} (prev : LaneTrace a b) (p : Position) (rank : Nat) :
     LaneTrace a (editHead b p rank)
 | rebased {a b} (prev : LaneTrace a b) (f : Nat → Nat) : LaneTrace a (rebaseLane b f)

theorem laneTraceValid {a b : Lane} (trace : LaneTrace a b) (h : laneValid a) :
    laneValid b := by
  induction trace with
  | refl => exact h
  | queued _ _ ih => exact queuePreserves _ _ ih
  | withdrawn _ _ ih => exact withdrawPreserves _ _ ih
  | replaced _ _ _ _ _ ih => exact replacePreserves _ _ _ _ _ ih
  | freed _ _ _ => exact freePreserves _ _
  | edited _ _ _ ih => exact editPreserves _ _ _ ih
  | rebased _ _ _ => exact rebasePreserves _ _

-- Logical canonical live jobs vs the exact indexed age relation. The
-- index can contain arbitrary stale deadlines for an ID, unlike an
-- Option-valued map. This models set membership, not duplicate heap
-- nodes. The independent physical blocked heap may contain stale refs.
abbrev Live := Nat → Option Ticket
abbrev AgeIndex := Nat → Nat → Bool

structure Store where
 live : Live
 age : AgeIndex

def expectedAge (t : Option Ticket) : Option Nat :=
  match t with
  | some ⟨_,_,_,rank,_,.parked _ next⟩ => if rank < 255 then next else none
  | _ => none

def indexValid (st : Store) : Prop :=
  ∀ id deadline, st.age id deadline = (expectedAge (st.live id) == some deadline)

def eraseId (idx : AgeIndex) (id : Nat) : AgeIndex :=
  fun i d => if i == id then false else idx i d

def insertAge (idx : AgeIndex) (id deadline : Nat) : AgeIndex :=
  fun i d => if i == id && deadline == d then true else idx i d

def setLive (live : Live) (id : Nat) (new : Option Ticket) : Live :=
  fun i => if i == id then new else live i

-- Retire ALL previously indexed deadlines for the modified exact job
-- identity, irrespective of stale position or scope metadata, then insert
-- the specific deadline required by the new logical parked position.
def put (st : Store) (id : Nat) (new : Option Ticket) : Store :=
  let retired := eraseId st.age id
  let idx := match new with
    | some ⟨_,_,_,rank,_,.parked _ (some d)⟩ => if rank < 255 then insertAge retired id d else retired
    | _ => retired
  ⟨setLive st.live id new, idx⟩

theorem putPreserves (st : Store) (id : Nat) (new : Option Ticket) (h : indexValid st) :
    indexValid (put st id new) := by
  intro i d
  by_cases same : i = id
  · subst i
    cases new with
    | none => simp [put, expectedAge, setLive, eraseId]
    | some t =>
      cases t with
      | mk tid seq age p g pos =>
        cases pos
        case parked scope next =>
          cases next
          · simp [put, expectedAge, setLive, eraseId]
          · rename_i deadline
            by_cases unsat : p < 255
            · simp [put, expectedAge, setLive, eraseId, insertAge, unsat]
              by_cases eq : deadline = d <;> simp [eq]
            · simp [put, expectedAge, setLive, eraseId, unsat]
        all_goals simp [put, expectedAge, setLive, eraseId]
  · cases new with
    | none => simpa [put, setLive, eraseId, same] using h i d
    | some t =>
      cases t with
      | mk tid seq age p g pos =>
        cases pos
        case parked scope next =>
          cases next
          · simpa [put, setLive, eraseId, same] using h i d
          · by_cases unsat : p < 255
            · simpa [put, setLive, eraseId, insertAge, same, unsat] using h i d
            · simpa [put, setLive, eraseId, same, unsat] using h i d
        all_goals simpa [put, setLive, eraseId, same] using h i d

-- Repair of one identity is exact even when the input index is malformed.
-- No global invariant premise is required for the touched index slot.
theorem putLocalExact (st : Store) (id d : Nat) (new : Option Ticket) :
    (put st id new).age id d = (expectedAge new == some d) := by
  cases new with
  | none => simp [put, expectedAge, eraseId]
  | some t =>
    cases t with
    | mk tid seq age p g pos =>
      cases pos
      case parked scope next =>
        cases next
        · simp [put, expectedAge, eraseId]
        · rename_i deadline
          by_cases unsat : p < 255
          · simp [put, expectedAge, eraseId, insertAge, unsat]
            by_cases eq : deadline = d <;> simp [eq]
          · simp [put, expectedAge, eraseId, unsat]
      all_goals simp [put, expectedAge, eraseId]

theorem putFrame (st : Store) (id i d : Nat) (new : Option Ticket) (other : i ≠ id) :
    (put st id new).age i d = st.age i d := by
  cases new with
  | none => simp [put, eraseId, other]
  | some t =>
    cases t with
    | mk tid seq age p g pos =>
      cases pos
      case parked scope next =>
        cases next
        · simp [put, eraseId, other]
        · by_cases unsat : p < 255
          · simp [put, eraseId, insertAge, other, unsat]
          · simp [put, eraseId, other, unsat]
      all_goals simp [put, eraseId, other]

theorem putRetiresOldDeadline (st : Store) (id deadline : Nat) :
    (put st id none).age id deadline = false := by simp [put, eraseId]

theorem oneDeadlinePerLiveTicket (st : Store) (h : indexValid st) (i a b : Nat)
    (ha : st.age i a = true) (hb : st.age i b = true) : a = b := by
  rw [h] at ha hb
  simp at ha hb
  rw [ha] at hb
  exact Option.some.inj hb

theorem saturatedParkedHasNoAge (st : Store) (h : indexValid st)
    (id deadline : Nat) (t : Ticket) (scope : Nat) (next : Option Nat)
    (live : st.live id = some t) (parked : t.pos = .parked scope next)
    (mature : 255 ≤ t.priority) :
    st.age id deadline = false := by
  rw [h, live]
  cases t with
  | mk tid seq age p g pos =>
    simp at parked
    subst pos
    change 255 ≤ p at mature
    simp [expectedAge, show ¬ p < 255 by omega]

theorem putLive (st : Store) (id : Nat) (new : Option Ticket) :
    (put st id new).live id = new := by
  simp [put, setLive]

theorem putLiveFrame (st : Store) (id other : Nat) (new : Option Ticket)
    (neq : other ≠ id) : (put st id new).live other = st.live other := by
  simp [put, setLive, neq]

-- A physical blocked node is a historical reference, not authority to
-- clear position. The logical job must still match both incarnation
-- and exact blocked scope/deadline. Refund effects otherwise stutter.
structure BlockedRef where
 id : Nat
 generation : Nat
 scope : Nat
 deadline : Nat
 deriving DecidableEq, Repr

def refundWake (st : Store) (b : BlockedRef) : Store :=
  match st.live b.id with
  | none => st
  | some t =>
      if t.generation == b.generation && t.pos == .blocked b.scope b.deadline then
        put st b.id (some {t with pos := .candidate})
      else st

theorem refundPreserves (st : Store) (b : BlockedRef) (h : indexValid st) :
    indexValid (refundWake st b) := by
  unfold refundWake
  split
  · exact h
  · split
    · exact putPreserves _ _ _ h
    · exact h

theorem obsoleteBlockedCannotClearParked (st : Store) (b : BlockedRef) (t : Ticket)
    (scope : Nat) (next : Option Nat)
    (live : st.live b.id = some t) (parked : t.pos = .parked scope next) :
    refundWake st b = st := by
  simp [refundWake, live, parked]

theorem obsoleteGenerationCannotWake (st : Store) (b : BlockedRef) (t : Ticket)
    (live : st.live b.id = some t) (old : t.generation ≠ b.generation) :
    refundWake st b = st := by
  simp [refundWake, live, old]

-- Rebuild invalidates previous reservations and re-arbitrates surviving
-- blocked/parked jobs. No stale physical blocked node is authoritative.
def rebuiltPos : Position → Position
 | .parked _ _ | .blocked _ _ => .candidate
 | p => p

def rebuild (st : Store) : Store :=
  ⟨fun i => (st.live i).map (fun t => {t with pos := rebuiltPos t.pos}),
    fun _ _ => false⟩

theorem rebuildPreserves (st : Store) : indexValid (rebuild st) := by
  intro id d
  simp [rebuild]
  cases st.live id with
  | none => simp [expectedAge]
  | some t =>
    cases t with
    | mk tid seq age p g pos => cases pos <;> simp [expectedAge, rebuiltPos]

theorem rebuildNoPhantomDeadline (st : Store) (id deadline : Nat) :
    (rebuild st).age id deadline = false := rfl

def rebaseStore (st : Store) (f : Nat → Nat) : Store :=
  ⟨fun i => (st.live i).map (fun t => {t with seq := f t.seq}), st.age⟩

theorem rebaseIndexPreserves (st : Store) (f : Nat → Nat) (h : indexValid st) :
    indexValid (rebaseStore st f) := by
  intro id d
  simp [rebaseStore]
  have hi := h id d
  cases he : st.live id with
  | none => rw [he] at hi; simpa [expectedAge] using hi
  | some t =>
    rw [he] at hi
    cases t with
    | mk tid seq age p g pos => cases pos <;> simpa [expectedAge] using hi

-- Atomic identity replacement: remove old index records *before* adding
-- the new job. No old ID may be reissued while referenced.
def replaceStore (st : Store) (oldId newId p g : Nat) : Store :=
  match st.live oldId with
  | none => st
  | some t => put (put st oldId none) newId (some (replacement t newId p g))

theorem replaceIndexPreserves (st : Store) (oldId newId p g : Nat) (h : indexValid st) :
    indexValid (replaceStore st oldId newId p g) := by
  unfold replaceStore
  split
  · exact h
  · exact putPreserves _ _ _ (putPreserves _ _ _ h)

theorem replaceOldDeadlineRetired (st : Store) (oldId newId p g d : Nat) (t : Ticket)
    (live : st.live oldId = some t) (fresh : oldId ≠ newId) :
    (replaceStore st oldId newId p g).age oldId d = false := by
  unfold replaceStore
  rw [live]
  rw [putFrame _ _ _ _ _ fresh]
  exact putRetiresOldDeadline _ _ _

-- One joint transition commits the new canonical head and its live job
-- identity together. No temporary successor candidate can be observed
-- between them. The old ID is retired, and the same-priority path transfers
-- its parked deadline; when priority changes, fresh arbitration has none.
structure World where
 lane : Lane
 store : Store

def replaceWorld (w : World) (oldId newId p g : Nat) : World :=
  ⟨replaceHead w.lane oldId newId p g, replaceStore w.store oldId newId p g⟩

theorem worldReplacementAtomic (w : World) (t : Ticket) (rest : List Ticket)
    (newId p g : Nat) (head : w.lane.pending = t::rest)
    (live : w.store.live t.id = some t) (fresh : t.id ≠ newId) :
    let r := replaceWorld w t.id newId p g
    r.lane.pending = replacement t newId p g :: rest ∧
    r.store.live newId = some (replacement t newId p g) ∧ r.store.live t.id = none := by
  simp only [replaceWorld]
  constructor
  · simp [replaceHead, head]
  · unfold replaceStore
    rw [live]
    constructor
    · exact putLive _ _ _
    · rw [putLiveFrame _ _ _ _ fresh]
      exact putLive _ _ _

theorem worldReplacementPreserves (w : World) (a b p g : Nat)
    (lv : laneValid w.lane) (iv : indexValid w.store) :
    laneValid (replaceWorld w a b p g).lane ∧ indexValid (replaceWorld w a b p g).store :=
  ⟨replacePreserves _ _ _ _ _ lv, replaceIndexPreserves _ _ _ _ _ iv⟩

inductive StoreTrace : Store → Store → Prop
 | refl (st) : StoreTrace st st
 | changed {a b} (prev : StoreTrace a b) (id : Nat) (new : Option Ticket) :
     StoreTrace a (put b id new)
 | refunded {a b} (prev : StoreTrace a b) (ref : BlockedRef) : StoreTrace a (refundWake b ref)
 | rebuilt {a b} (prev : StoreTrace a b) : StoreTrace a (rebuild b)
 | rebased {a b} (prev : StoreTrace a b) (f : Nat → Nat) : StoreTrace a (rebaseStore b f)
 | replaced {a b} (prev : StoreTrace a b) (oldId newId p g : Nat) :
     StoreTrace a (replaceStore b oldId newId p g)

theorem storeTraceValid {a b : Store} (trace : StoreTrace a b) (h : indexValid a) :
    indexValid b := by
  induction trace with
  | refl => exact h
  | changed _ _ _ ih => exact putPreserves _ _ _ ih
  | refunded _ _ ih => exact refundPreserves _ _ ih
  | rebuilt _ _ => exact rebuildPreserves _
  | rebased _ _ ih => exact rebaseIndexPreserves _ _ ih
  | replaced _ _ _ _ _ ih => exact replaceIndexPreserves _ _ _ _ _ ih

def oldHead : Ticket := ⟨1,1,1,200,0,.parked 0 (some 30)⟩
def successor : Ticket := ⟨2,2,2,0,0,.candidate⟩
def peer : Key := ⟨3,3,128⟩
def sampleLane : Lane := ⟨[oldHead,successor],true,none⟩
def pref (a b : Key) : Bool := a.priority > b.priority || (a.priority == b.priority && a.seq < b.seq)
theorem reviewReplacement :
    let r := replaceHead sampleLane 1 4 254 1
    r.representative = some ⟨4,1,254⟩ ∧ r.representative.any (fun k => pref k peer) = true := by decide

def emptyStore : Store := ⟨fun _ => none, fun _ _ => false⟩
def xBlocked : Ticket := ⟨9,9,1,100,2,.blocked 1 10⟩
def oldRef : BlockedRef := ⟨9,2,1,10⟩
def xParked : Ticket := {xBlocked with pos:=.parked 0 (some 30)}
def reviewState : Store := put (refundWake (put emptyStore 9 (some xBlocked)) oldRef) 9 (some xParked)
theorem reviewStaleNode : (refundWake reviewState oldRef).age 9 30 = true := by decide
theorem reviewRefundRebuildGrant :
    (put (rebuild (refundWake reviewState oldRef)) 9 none).age 9 30 = false := by decide

theorem reviewRebuildImmediately : (rebuild reviewState).age 9 30 = false := by decide
theorem reviewMovedDeadline :
    let r := put reviewState 9 (some {xParked with pos:=.parked 2 (some 31)})
    r.age 9 30 = false ∧ r.age 9 31 = true := by decide
theorem reviewSaturatedNoEntry :
    (put reviewState 9 (some {xParked with priority:=255})).age 9 30 = false := by decide

theorem reviewRebaseKey :
    (rebaseLane (replaceHead sampleLane 1 4 254 1) (fun n => n+10)).representative =
      some ⟨4,11,254⟩ := by decide
theorem reviewObsoleteIncarnation :
    (refundWake (put emptyStore 9 (some xBlocked)) {oldRef with generation:=1}).live 9 =
      some xBlocked := by decide

-- Explicit malformed states are representable. Neither the lane field
-- nor the age-set field is definitionally computed from canonical jobs.
def staleLane : Lane := ⟨[{oldHead with id:=4,priority:=254,pos:=.candidate},successor],
  true, some (key successor)⟩
theorem staleRepresentationRejected : ¬laneValid staleLane := by unfold laneValid; decide

def staleIndex : Store :=
  ⟨fun _ => none, fun i d => i == 9 && (d == 30 || d == 31)⟩
theorem ghostIndexRejected : ¬indexValid staleIndex := by
  intro valid
  have v := valid 9 30
  contradiction
theorem staleIdentityRepaired :
    (put staleIndex 9 (some xParked)).age 9 30 = true ∧
    (put staleIndex 9 (some xParked)).age 9 31 = false := by decide

-- Finite independent observers use the logical head or independently
-- decoded live position/priority; the index is queried as stored.
def checkLane (l : Lane) : Bool :=
  match l.pending, l.free with
  | t::_, true =>
    match t.pos with
    | .candidate => l.representative == some ⟨t.id,t.seq,t.priority⟩
    | _ => l.representative == none
  | _, _ => l.representative == none

def checkStore (st : Store) : Bool :=
  [1,2,3,4,9].all fun id =>
    [0,5,10,20,30,31,40].all fun deadline =>
      let observed := st.age id deadline
      let expected := match st.live id with
        | none => false
        | some t =>
          if 255 ≤ t.priority then false else
            match t.pos with
            | .parked _ (some when) => deadline == when
            | _ => false
      observed == expected

def positions : List Position :=
  [.candidate,.parked 0 (some 30),.parked 1 (some 31),.parked 2 none,.blocked 1 10,.delayed,.inFlight]

def finiteCheck : IO Unit := do
  let mut laneCount := 0
  let mut storeCount := 0
  let mut jointCount := 0
  -- Vary head state, rank, capacity, successor and replacement rank.
  for pos in positions do
    for p in [0,128,200,254,255] do
      for free in [false,true] do
        for tail in [[],[successor]] do
          let t := {oldHead with pos:=pos,priority:=p}
          let l := setFree ⟨t::tail,false,none⟩ free
          unless checkLane l do throw (IO.userError "bad initial lane")
          for newP in [0,128,200,254,255] do
            let r := replaceHead l 1 4 newP 1
            unless checkLane r && (withdraw r 1).pending == r.pending &&
                (withdraw r 1).representative == r.representative &&
                checkLane (withdraw r 4) &&
                checkLane (rebaseLane r (fun x => x+10)) do
              throw (IO.userError "head replacement/withdraw/rebase observer mismatch")
            laneCount := laneCount+1
            let st := put emptyStore 1 (some t)
            let w : World := ⟨l,st⟩
            let w' := replaceWorld w 1 4 newP 1
            unless checkLane w'.lane && checkStore w'.store &&
                w'.store.live 1 == none && w'.store.live 4 == w'.lane.pending.head? do
              throw (IO.userError "atomic lane/live replacement mismatch")
            jointCount := jointCount+1
  -- Independent exact-index witness for two jobs through position/rank
  -- changes, stale/current refund, replacement, rebase and full rebuild.
  for p0 in positions do
    for p1 in positions do
      for rank0 in [0,254,255] do
        for rank1 in [0,254,255] do
          let t1 : Ticket := ⟨1,1,1,rank0,2,p0⟩
          let t2 : Ticket := ⟨2,2,1,rank1,3,p1⟩
          let initial := put (put emptyStore 1 (some t1)) 2 (some t2)
          for newPos in positions do
            let changed := put initial 1 (some {t1 with pos:=newPos})
            for ref in [BlockedRef.mk 1 1 1 10, BlockedRef.mk 1 2 1 10,
                        BlockedRef.mk 1 2 0 10, BlockedRef.mk 2 3 1 10] do
              let woken := refundWake changed ref
              let replaced := replaceStore woken 1 3 rank1 4
              let rebased := rebaseStore replaced (fun n => n+10)
              let rebuilt := rebuild rebased
              let gone := put rebuilt 3 none
              unless [initial,changed,woken,replaced,rebased,rebuilt,gone].all checkStore do
                throw (IO.userError "stale age after lifecycle cut")
              storeCount := storeCount+1
  unless !checkLane staleLane && !checkStore staleIndex &&
    checkStore (put staleIndex 9 (some xParked)) do
      throw (IO.userError "malformed state observer or local repair is vacuous")
  IO.println s!"PASS: {laneCount} lane histories; {jointCount} joint replacement histories; {storeCount} index lifecycle histories; 2 malformed state observers rejected and touched-slot repair passed"

#print axioms offerExpected
#print axioms headExpected
#print axioms queuePreserves
#print axioms withdrawPreserves
#print axioms replacePreserves
#print axioms freePreserves
#print axioms editPreserves
#print axioms rebasePreserves
#print axioms replaceHeadIdentity
#print axioms samePriorityPreservesPosition
#print axioms lateOldCancelNoop
#print axioms lowerPrioritySuccessorCannotRepresent
#print axioms laneTraceValid
#print axioms putPreserves
#print axioms putLocalExact
#print axioms putFrame
#print axioms putRetiresOldDeadline
#print axioms oneDeadlinePerLiveTicket
#print axioms saturatedParkedHasNoAge
#print axioms putLive
#print axioms putLiveFrame
#print axioms refundPreserves
#print axioms obsoleteBlockedCannotClearParked
#print axioms obsoleteGenerationCannotWake
#print axioms rebuildPreserves
#print axioms rebuildNoPhantomDeadline
#print axioms rebaseIndexPreserves
#print axioms replaceIndexPreserves
#print axioms replaceOldDeadlineRetired
#print axioms worldReplacementAtomic
#print axioms worldReplacementPreserves
#print axioms storeTraceValid
#print axioms reviewReplacement
#print axioms reviewStaleNode
#print axioms reviewRefundRebuildGrant
#print axioms reviewRebuildImmediately
#print axioms reviewMovedDeadline
#print axioms reviewSaturatedNoEntry
#print axioms reviewRebaseKey
#print axioms reviewObsoleteIncarnation
#print axioms staleRepresentationRejected
#print axioms ghostIndexRejected
#print axioms staleIdentityRepaired
end SchedulerIndexLifecycle
def main : IO Unit := SchedulerIndexLifecycle.finiteCheck
