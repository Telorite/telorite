import Std
namespace LaneLifetime

-- Public lane keys can be reused. Internal origin is allocated fresh.
-- Head/member and generation identify a particular current representative
-- within that origin. Numeric generations may repeat across lifetimes.
inductive Kind where
 | blocked | aging | candidate
 deriving DecidableEq, Repr

structure Stamp where
 generation : Nat
 deadline : Nat
 deriving DecidableEq, Repr

structure Lane where
 origin : Nat
 job : Nat
 member : Nat
 generation : Nat
 blocked : Option Stamp
 aging : Option Stamp
 candidate : Option Stamp
 deriving DecidableEq, Repr

def slot (l : Lane) : Kind → Option Stamp
 | .blocked => l.blocked
 | .aging => l.aging
 | .candidate => l.candidate

def setSlot (l : Lane) (k : Kind) (s : Option Stamp) : Lane :=
  match k with
  | .blocked => {l with blocked := s}
  | .aging => {l with aging := s}
  | .candidate => {l with candidate := s}

theorem setSlotExact (l : Lane) (k : Kind) (s : Option Stamp) :
    slot (setSlot l k s) k = s := by cases k <;> rfl

theorem setSlotFrame (l : Lane) (k other : Kind) (s : Option Stamp) (h : other ≠ k) :
    slot (setSlot l k s) other = slot l other := by
  cases k <;> cases other <;> simp_all [slot, setSlot]

structure Ref where
 key : Nat
 origin : Nat
 job : Nat
 member : Nat
 kind : Kind
 stamp : Stamp
 deriving DecidableEq, Repr

structure State where
 nextOrigin : Nat
 live : Nat → Option Lane
 records : List Ref

def update (live : Nat → Option Lane) (key : Nat) (val : Option Lane) : Nat → Option Lane :=
  fun i => if i == key then val else live i

def matchRef (l : Lane) (r : Ref) : Bool :=
  l.origin == r.origin && l.job == r.job && l.member == r.member &&
    slot l r.kind == some r.stamp

def valid (s : State) (r : Ref) : Bool :=
  match s.live r.key with
  | none => false
  | some l => matchRef l r

def exactMatch (l : Lane) (r : Ref) : Prop :=
  l.origin = r.origin ∧ l.job = r.job ∧ l.member = r.member ∧ slot l r.kind = some r.stamp

theorem matchingIff (l : Lane) (r : Ref) : matchRef l r = true ↔ exactMatch l r := by
  simp [matchRef, exactMatch, and_assoc]

theorem validCurrent (s : State) (r : Ref) (l : Lane) (live : s.live r.key = some l) :
    valid s r = true ↔ exactMatch l r := by
  simp [valid, live, matchingIff]

-- Explicit lifetime and head boundaries. On new origin or new head all
-- three current slots are empty, and local generation may start at zero.
def fresh (origin job member : Nat) : Lane := ⟨origin,job,member,0,none,none,none⟩

def create (s : State) (key job member : Nat) : State :=
  if (s.live key).isNone then
    ⟨s.nextOrigin+1, update s.live key (some (fresh s.nextOrigin job member)), s.records⟩
  else s

def retire (s : State) (key : Nat) : State :=
  {s with live := update s.live key none}

def rehead (s : State) (key job member : Nat) : State :=
  match s.live key with
  | none => s
  | some l => if l.job == job && l.member == member then s
              else {s with live := update s.live key (some (fresh l.origin job member))}

-- Issue a current node atomically and retain prior records. Generation
-- is local to this lifetime/head and monotonically increases here.
def node (l : Lane) (key : Nat) (k : Kind) (deadline : Nat) : Ref :=
  ⟨key,l.origin,l.job,l.member,k,⟨l.generation+1,deadline⟩⟩

def install (l : Lane) (r : Ref) : Lane :=
  setSlot {l with generation := r.stamp.generation} r.kind (some r.stamp)

def issue (s : State) (key : Nat) (k : Kind) (deadline : Nat) : State :=
  match s.live key with
  | none => s
  | some l =>
      let r := node l key k deadline
      {s with live := update s.live key (some (install l r)), records := s.records ++ [r]}

-- Due wake/grant-selection token consumption; stale records stutter
-- and cannot authorize admission. Budget/remote effects external.
def consume (s : State) (r : Ref) (now : Nat) : State × Bool :=
  match s.live r.key with
  | none => (s,false)
  | some l =>
      if matchRef l r && r.stamp.deadline ≤ now then
        ({s with live := update s.live r.key (some (setSlot l r.kind none))},true)
      else (s,false)

def effectiveRecords (s : State) : List Ref := s.records.filter (valid s)
def compact (s : State) : State := {s with records := effectiveRecords s}

def timed (r : Ref) : Bool := r.kind != .candidate
def nextDeadline (s : State) : Option Nat :=
  (effectiveRecords s |>.filter timed |>.map (fun r => r.stamp.deadline)).min?

-- Allocator bound is about origins, not generations. All retained
-- records (live or stale) predate the next origin. No global unique
-- generation assumption is needed.
def originBound (s : State) : Prop :=
  (∀ key l, s.live key = some l → l.origin < s.nextOrigin) ∧
  (∀ r ∈ s.records, r.origin < s.nextOrigin)

theorem originCreate (s : State) (key job member : Nat) (h : originBound s) :
    originBound (create s key job member) := by
  unfold create
  split
  · constructor
    · intro i l hi
      by_cases same : i = key
      · subst i
        simp [update] at hi
        subst l
        simp [fresh]
      · simp [update, same] at hi
        have old := h.1 i l hi
        change l.origin < s.nextOrigin+1
        omega
    · intro r hr
      have old := h.2 r hr
      change r.origin < s.nextOrigin+1
      omega
  · exact h

theorem originRetire (s : State) (key : Nat) (h : originBound s) :
    originBound (retire s key) := by
  constructor
  · intro i l hi
    by_cases same : i = key
    · subst i
      simp [retire, update] at hi
    · simp [retire, update, same] at hi
      exact h.1 i l hi
  · exact h.2

theorem originRehead (s : State) (key job member : Nat) (h : originBound s) :
    originBound (rehead s key job member) := by
  unfold rehead
  split
  · exact h
  · rename_i old live
    split
    · exact h
    · constructor
      · intro i l hi
        by_cases same : i = key
        · subst i
          simp [update] at hi
          subst l
          exact h.1 key old live
        · simp [update, same] at hi
          exact h.1 i l hi
      · exact h.2

theorem installOrigin (l : Lane) (r : Ref) : (install l r).origin = l.origin := by
  cases r with
  | mk key origin job member kind stamp => cases kind <;> rfl

theorem originIssue (s : State) (key : Nat) (k : Kind) (deadline : Nat) (h : originBound s) :
    originBound (issue s key k deadline) := by
  unfold issue
  split
  · exact h
  · rename_i old live
    constructor
    · intro i l hi
      by_cases same : i = key
      · subst i
        simp [update] at hi
        subst l
        rw [installOrigin]
        exact h.1 key old live
      · simp [update, same] at hi
        exact h.1 i l hi
    · intro r hr
      simp at hr
      rcases hr with prior | isnew
      · exact h.2 r prior
      · subst r
        exact h.1 key old live

theorem setSlotOrigin (l : Lane) (k : Kind) (s : Option Stamp) :
    (setSlot l k s).origin = l.origin := by cases k <;> rfl

theorem originConsume (s : State) (r : Ref) (now : Nat) (h : originBound s) :
    originBound (consume s r now).1 := by
  unfold consume
  split
  · exact h
  · rename_i old live
    split
    · constructor
      · intro i l hi
        by_cases same : i = r.key
        · subst i
          simp [update] at hi
          subst l
          rw [setSlotOrigin]
          exact h.1 r.key old live
        · simp [update, same] at hi
          exact h.1 i l hi
      · exact h.2
    · exact h

theorem originCompact (s : State) (h : originBound s) : originBound (compact s) := by
  constructor
  · exact h.1
  · intro r hr
    exact h.2 r (List.mem_filter.mp hr).1

-- Arbitrary finite lifecycle traces retain all allocator premises.
inductive Trace : State → State → Prop
 | refl (s) : Trace s s
 | created {a b} (prev : Trace a b) (key job member : Nat) : Trace a (create b key job member)
 | retired {a b} (prev : Trace a b) (key : Nat) : Trace a (retire b key)
 | headed {a b} (prev : Trace a b) (key job member : Nat) : Trace a (rehead b key job member)
 | issued {a b} (prev : Trace a b) (key : Nat) (k : Kind) (deadline : Nat) : Trace a (issue b key k deadline)
 | consumed {a b} (prev : Trace a b) (r : Ref) (now : Nat) : Trace a (consume b r now).1
 | compacted {a b} (prev : Trace a b) : Trace a (compact b)

theorem traceOriginBound {a b : State} (t : Trace a b) (h : originBound a) :
    originBound b := by
  induction t with
  | refl => exact h
  | created _ _ _ _ ih => exact originCreate _ _ _ _ ih
  | retired _ _ ih => exact originRetire _ _ ih
  | headed _ _ _ _ ih => exact originRehead _ _ _ _ ih
  | issued _ _ _ _ ih => exact originIssue _ _ _ _ ih
  | consumed _ _ _ ih => exact originConsume _ _ _ ih
  | compacted _ ih => exact originCompact _ ih

-- Once a public key is absent at an epoch floor, all future live
-- incarnations of that key have origins >= that floor. This persists
-- through arbitrary later issue, consumption, retirement and recreation,
-- not merely the moment when freshly created slots are empty.
def originFloor (s : State) (watched floor : Nat) : Prop :=
  floor ≤ s.nextOrigin ∧ ∀ l, s.live watched = some l → floor ≤ l.origin

theorem floorModify (s : State) (watched key floor next : Nat) (value : Option Lane)
    (records : List Ref) (h : originFloor s watched floor) (forward : s.nextOrigin ≤ next)
    (new : ∀ l, value = some l → key = watched → floor ≤ l.origin) :
    originFloor ⟨next, update s.live key value,records⟩ watched floor := by
  constructor
  · exact Nat.le_trans h.1 forward
  · intro l live
    by_cases same : watched = key
    · subst watched
      simp [update] at live
      exact new l live rfl
    · simp [update, same] at live
      exact h.2 l live

theorem floorCreate (s : State) (watched floor key job member : Nat)
    (h : originFloor s watched floor) : originFloor (create s key job member) watched floor := by
  unfold create
  split
  · apply floorModify _ _ _ _ _ _ _ h (by omega)
    intro l eq _
    simp at eq
    subst l
    exact h.1
  · exact h

theorem floorRetire (s : State) (watched floor key : Nat) (h : originFloor s watched floor) :
    originFloor (retire s key) watched floor := by
  apply floorModify _ _ _ _ _ _ _ h (Nat.le_refl _)
  intro l eq _
  contradiction

theorem floorRehead (s : State) (watched floor key job member : Nat)
    (h : originFloor s watched floor) : originFloor (rehead s key job member) watched floor := by
  unfold rehead
  split
  · exact h
  · rename_i old live
    split
    · exact h
    · apply floorModify _ _ _ _ _ _ _ h (Nat.le_refl _)
      intro l eq same
      simp at eq
      subst l
      subst key
      exact h.2 old live

theorem floorIssue (s : State) (watched floor key : Nat) (k : Kind) (deadline : Nat)
    (h : originFloor s watched floor) : originFloor (issue s key k deadline) watched floor := by
  unfold issue
  split
  · exact h
  · rename_i old live
    apply floorModify _ _ _ _ _ _ _ h (Nat.le_refl _)
    intro l eq same
    simp at eq
    subst l
    rw [installOrigin]
    subst key
    exact h.2 old live

theorem floorConsume (s : State) (watched floor : Nat) (r : Ref) (now : Nat)
    (h : originFloor s watched floor) : originFloor (consume s r now).1 watched floor := by
  unfold consume
  split
  · exact h
  · rename_i old live
    split
    · apply floorModify _ _ _ _ _ _ _ h (Nat.le_refl _)
      intro l eq same
      simp at eq
      subst l
      rw [setSlotOrigin]
      rw [← same] at h
      exact h.2 old live
    · exact h

theorem floorCompact (s : State) (watched floor : Nat) (h : originFloor s watched floor) :
    originFloor (compact s) watched floor := h

theorem traceFloor {a b : State} (t : Trace a b) (watched floor : Nat)
    (h : originFloor a watched floor) : originFloor b watched floor := by
  induction t with
  | refl => exact h
  | created _ _ _ _ ih => exact floorCreate _ _ _ _ _ _ ih
  | retired _ _ ih => exact floorRetire _ _ _ _ ih
  | headed _ _ _ _ ih => exact floorRehead _ _ _ _ _ _ ih
  | issued _ _ _ _ ih => exact floorIssue _ _ _ _ _ _ ih
  | consumed _ _ _ ih => exact floorConsume _ _ _ _ _ ih
  | compacted _ ih => exact floorCompact _ _ _ ih

theorem oldOriginCannotReturn {a b : State} (t : Trace a b) (r : Ref)
    (bound : originBound a) (prior : r ∈ a.records) (absent : a.live r.key = none) :
    valid b r = false := by
  have floor : originFloor a r.key a.nextOrigin := by
    constructor
    · exact Nat.le_refl _
    · intro l live
      rw [absent] at live
      contradiction
  have later := traceFloor t r.key a.nextOrigin floor
  have older := bound.2 r prior
  cases live : b.live r.key with
  | none => simp [valid, live]
  | some l =>
    have ge := later.2 l live
    simp [valid, live, matchRef, show l.origin ≠ r.origin by omega]

theorem retirementInvalidates (s : State) (r : Ref) :
    valid (retire s r.key) r = false := by simp [retire, valid, update]

theorem createFreshLive (s : State) (key job member : Nat) (absent : s.live key = none) :
    (create s key job member).live key = some (fresh s.nextOrigin job member) := by
  simp [create, absent, update]

theorem createRetainsRecords (s : State) (key job member : Nat) :
    (create s key job member).records = s.records := by unfold create; split <;> rfl

-- Any record from before creation, same external key, is rejected by
-- that fresh origin, even when all other numeric fields repeat.
theorem previousRecordCannotWakeFresh (s : State) (r : Ref) (job member : Nat)
    (bound : originBound s) (prior : r ∈ s.records) (absent : s.live r.key = none) :
    valid (create s r.key job member) r = false := by
  have old := bound.2 r prior
  have live := createFreshLive s r.key job member absent
  simp [valid, live, matchRef, fresh, show s.nextOrigin ≠ r.origin by omega]

theorem issueCurrentValid (s : State) (key : Nat) (k : Kind) (deadline : Nat) (l : Lane)
    (live : s.live key = some l) :
    valid (issue s key k deadline) (node l key k deadline) = true := by
  cases k <;> simp [issue, live, valid, update, node, install, setSlot, matchRef, slot]

theorem sameHeadRearmNoReset (s : State) (key : Nat) (l : Lane)
    (live : s.live key = some l) : rehead s key l.job l.member = s := by
  simp [rehead, live]

theorem issueCurrentPublished (s : State) (key : Nat) (k : Kind) (deadline : Nat) (l : Lane)
    (live : s.live key = some l) : node l key k deadline ∈ (issue s key k deadline).records := by
  simp [issue, live]

def localBound (l : Lane) : Prop :=
  ∀ k stamp, slot l k = some stamp → stamp.generation ≤ l.generation

theorem freshLocalBound (o j m : Nat) : localBound (fresh o j m) := by
  intro k stamp h
  cases k <;> simp [slot, fresh] at h

theorem installLocalBound (l : Lane) (key : Nat) (k : Kind) (due : Nat)
    (h : localBound l) : localBound (install l (node l key k due)) := by
  intro other stamp eq
  cases k <;> cases other <;> simp [install, node, slot, setSlot] at eq ⊢
  all_goals try (subst stamp; simp)
  all_goals first | exact Nat.le_succ_of_le (h .blocked stamp eq) | exact Nat.le_succ_of_le (h .aging stamp eq) | exact Nat.le_succ_of_le (h .candidate stamp eq)

theorem issueInvalidatesPriorSameKind (s : State) (r : Ref) (l : Lane) (due : Nat)
    (live : s.live r.key = some l) (ok : valid s r = true) (bound : localBound l) :
    valid (issue s r.key r.kind due) r = false := by
  have matchOld := (validCurrent s r l live).mp ok
  have prev := bound r.kind r.stamp matchOld.2.2.2
  have diff : l.generation + 1 ≠ r.stamp.generation := by omega
  cases r with
  | mk key origin job member kind stamp =>
    cases l with
    | mk lo lj lm gen blocked aging candidate =>
      cases kind <;> simp [issue, live, valid, update, matchRef, node, install, setSlot, slot]
      all_goals intro _ _ _ he
      all_goals exact diff (congrArg Stamp.generation he)

theorem clearLocalBound (l : Lane) (k : Kind) (h : localBound l) :
    localBound (setSlot l k none) := by
  intro other stamp eq
  cases k <;> cases other <;> simp [setSlot, slot] at eq ⊢
  all_goals first | exact h .blocked stamp eq | exact h .aging stamp eq | exact h .candidate stamp eq

def stateLocalBound (s : State) : Prop := ∀ key l, s.live key = some l → localBound l

theorem localModify (s : State) (key next : Nat) (val : Option Lane) (records : List Ref)
    (h : stateLocalBound s) (new : ∀ l, val = some l → localBound l) :
    stateLocalBound ⟨next,update s.live key val,records⟩ := by
  intro i l live
  by_cases same : i = key
  · subst i
    simp [update] at live
    exact new l live
  · simp [update,same] at live
    exact h i l live

theorem localCreate (s : State) (key job member : Nat) (h : stateLocalBound s) :
    stateLocalBound (create s key job member) := by
  unfold create
  split
  · apply localModify _ _ _ _ _ h
    intro l eq
    simp at eq
    subst l
    exact freshLocalBound _ _ _
  · exact h

theorem localRetire (s : State) (key : Nat) (h : stateLocalBound s) :
    stateLocalBound (retire s key) := by
  apply localModify _ _ _ _ _ h
  intro l eq
  contradiction

theorem localRehead (s : State) (key job member : Nat) (h : stateLocalBound s) :
    stateLocalBound (rehead s key job member) := by
  unfold rehead
  split
  · exact h
  · split
    · exact h
    · apply localModify _ _ _ _ _ h
      intro l eq
      simp at eq
      subst l
      exact freshLocalBound _ _ _

theorem localIssue (s : State) (key : Nat) (k : Kind) (deadline : Nat) (h : stateLocalBound s) :
    stateLocalBound (issue s key k deadline) := by
  unfold issue
  split
  · exact h
  · rename_i old live
    apply localModify _ _ _ _ _ h
    intro l eq
    simp at eq
    subst l
    exact installLocalBound _ _ _ _ (h key old live)

theorem localConsume (s : State) (r : Ref) (now : Nat) (h : stateLocalBound s) :
    stateLocalBound (consume s r now).1 := by
  unfold consume
  split
  · exact h
  · rename_i old live
    split
    · apply localModify _ _ _ _ _ h
      intro l eq
      simp at eq
      subst l
      exact clearLocalBound _ _ (h r.key old live)
    · exact h

theorem traceLocalBound {a b : State} (t : Trace a b) (h : stateLocalBound a) :
    stateLocalBound b := by
  induction t with
  | refl => exact h
  | created _ _ _ _ ih => exact localCreate _ _ _ _ ih
  | retired _ _ ih => exact localRetire _ _ ih
  | headed _ _ _ _ ih => exact localRehead _ _ _ _ ih
  | issued _ _ _ _ ih => exact localIssue _ _ _ _ ih
  | consumed _ _ _ ih => exact localConsume _ _ _ ih
  | compacted _ ih => exact ih

-- A new head may reset numeric generation within the same lifetime. A
-- stale node cannot match when either exact head identity field differs.
theorem mismatchHeadInvalid (l : Lane) (r : Ref)
    (mismatch : l.job ≠ r.job ∨ l.member ≠ r.member) : matchRef l r = false := by
  rcases mismatch with job | member
  · simp [matchRef, job]
  · simp [matchRef, member]

theorem mismatchOriginInvalid (l : Lane) (r : Ref) (h : l.origin ≠ r.origin) :
    matchRef l r = false := by simp [matchRef, h]

theorem staleConsumeStutters (s : State) (r : Ref) (now : Nat)
    (bad : valid s r = false) : consume s r now = (s,false) := by
  unfold consume valid at *
  split <;> simp_all

theorem futureConsumeStutters (s : State) (r : Ref) (now : Nat)
    (future : now < r.stamp.deadline) : consume s r now = (s,false) := by
  unfold consume
  split
  · rfl
  · simp [show ¬r.stamp.deadline ≤ now by omega]

theorem validDueConsume (s : State) (r : Ref) (now : Nat)
    (ok : valid s r = true) (due : r.stamp.deadline ≤ now) :
    (consume s r now).2 = true := by
  unfold consume valid at *
  split at ok
  · contradiction
  · rename_i l self
    simp [ok, due]

theorem consumedRecordInvalid (s : State) (r : Ref) (now : Nat)
    (ok : (consume s r now).2 = true) : valid (consume s r now).1 r = false := by
  cases live : s.live r.key with
  | none => simp [consume, live] at ok
  | some l =>
    by_cases hit : matchRef l r = true
    · by_cases due : r.stamp.deadline ≤ now
      · have result : consume s r now = ({s with live := update s.live r.key (some (setSlot l r.kind none))},true) := by simp [consume, live, hit, due]
        rw [result]
        simp [valid, update, matchRef, setSlotExact]
      · simp [consume, live, hit, due] at ok
    · simp [consume, live, hit] at ok

-- Explicit retained obsolete nodes can be a minority; filtering by
-- current identity is required irrespective of compaction threshold.
theorem filterStale (s : State) (old : List Ref)
    (bad : ∀ r ∈ old, valid s r = false) : old.filter (valid s) = [] := by
  induction old with
  | nil => rfl
  | cons r rs ih =>
    have br := bad r (by simp)
    simp [br, ih (fun x hx => bad x (by simp [hx]))]

theorem stalePrefixNoEffect (s : State) (old : List Ref)
    (bad : ∀ r ∈ old, valid s r = false) :
    effectiveRecords {s with records := old ++ s.records} = effectiveRecords s := by
  change List.filter (valid s) (old ++ s.records) = List.filter (valid s) s.records
  rw [List.filter_append, filterStale s old bad]
  rfl

theorem staleMiddleNoEffect (s : State) (left old right : List Ref)
    (bad : ∀ r ∈ old, valid s r = false) :
    effectiveRecords {s with records := left ++ old ++ right} =
      effectiveRecords {s with records := left ++ right} := by
  change List.filter (valid s) (left ++ old ++ right) = List.filter (valid s) (left ++ right)
  simp [List.filter_append, filterStale s old bad]

theorem staleMiddleNoDeadline (s : State) (left old right : List Ref)
    (bad : ∀ r ∈ old, valid s r = false) :
    nextDeadline {s with records := left ++ old ++ right} =
      nextDeadline {s with records := left ++ right} := by
  simp only [nextDeadline, staleMiddleNoEffect s left old right bad]

theorem stalePrefixNoDeadline (s : State) (old : List Ref)
    (bad : ∀ r ∈ old, valid s r = false) :
    nextDeadline {s with records := old ++ s.records} = nextDeadline s := by
  simp only [nextDeadline, stalePrefixNoEffect s old bad]

-- Combine arbitrary-history freshness with actual authorization and
-- arbitrary-position retained-record filtering, not merely predicate
-- inequality at a freshly allocated empty lane.
theorem oldOriginCannotConsume {a b : State} (t : Trace a b) (r : Ref) (now : Nat)
    (bound : originBound a) (prior : r ∈ a.records) (absent : a.live r.key = none) :
    consume b r now = (b,false) :=
  staleConsumeStutters b r now (oldOriginCannotReturn t r bound prior absent)

theorem oldHistoryNoDeadline {a b : State} (t : Trace a b) (old left right : List Ref)
    (bound : originBound a)
    (retired : ∀ r ∈ old, r ∈ a.records ∧ a.live r.key = none) :
    nextDeadline {b with records := left ++ old ++ right} =
      nextDeadline {b with records := left ++ right} := by
  apply staleMiddleNoDeadline
  intro r hr
  exact oldOriginCannotReturn t r bound (retired r hr).1 (retired r hr).2

theorem compactionNoDeadline (s : State) : nextDeadline (compact s) = nextDeadline s := by
  simp [nextDeadline, compact, effectiveRecords, valid, List.filter_filter]

def empty : State := ⟨0,fun _ => none,[]⟩
def firstLife : State := issue (create empty 1 7 9) 1 .blocked 10
def oldBlock : Ref := node (fresh 0 7 9) 1 .blocked 10
-- Recreate same public key, same scoped numeric head/member/generation,
-- same deadline. Old origin alone distinguishes this stronger ABA case.
def secondLife : State := issue (create (retire firstLife 1) 1 7 9) 1 .blocked 10
theorem reviewFreshOrigin : valid secondLife oldBlock = false := by decide
theorem reviewFreshOriginNoWake : (consume secondLife oldBlock 10).2 = false := by decide
def sameOriginNewHead : State := issue (rehead firstLife 1 8 9) 1 .blocked 10
theorem reviewHeadJob : valid sameOriginNewHead oldBlock = false := by decide
def sameOriginNewMember : State := issue (rehead firstLife 1 7 10) 1 .blocked 10
theorem reviewHeadMember : valid sameOriginNewMember oldBlock = false := by decide
def newGeneration : State := issue firstLife 1 .blocked 10
theorem reviewGeneration : valid newGeneration oldBlock = false := by decide
theorem reviewCurrent : valid secondLife (node (fresh 1 7 9) 1 .blocked 10) = true := by decide
theorem reviewCurrentDue : (consume secondLife (node (fresh 1 7 9) 1 .blocked 10) 10).2 = true := by decide
theorem reviewCurrentFuture : (consume secondLife (node (fresh 1 7 9) 1 .blocked 10) 9).2 = false := by decide
-- Minority stale node at 10 lies between valid timer entries at 8 and
-- 40. Recreated lane's actual current blocked timer is 30. After 8 is
-- consumed, the next legal timer is 30, never obsolete 10.
def minority : State :=
  let s0 := issue (create empty 2 20 1) 2 .blocked 8
  let s1 := issue (create s0 1 7 9) 1 .blocked 10
  let s2 := issue (create s1 3 30 1) 3 .blocked 40
  issue (create (retire s2 1) 1 7 9) 1 .blocked 30
def consumedEight : State := (consume minority (node (fresh 0 20 1) 2 .blocked 8) 8).1
theorem reviewMinorityInitial : nextDeadline minority = some 8 := by decide
theorem reviewMinorityAfterFirst : nextDeadline consumedEight = some 30 := by decide
theorem reviewMinorityNoWake : (consume consumedEight (node (fresh 1 7 9) 1 .blocked 10) 10).2 = false := by decide

theorem reviewWrongDeadline : valid firstLife {oldBlock with stamp:=⟨1,11⟩} = false := by decide
theorem reviewWrongKind : valid firstLife {oldBlock with kind:=.aging} = false := by decide
theorem reviewSameHeadKeepsCurrent : valid (rehead firstLife 1 7 9) oldBlock = true := by decide
theorem reviewCandidateNoTimer : nextDeadline (issue (create empty 1 7 9) 1 .candidate 1) = none := by decide

-- Independent finite observer constructs expected validity from known
-- logical lifecycle, not matchRef or generation uniqueness. It checks
-- both fresh and reused public key controls and every record kind.
def kinds : List Kind := [.blocked,.aging,.candidate]
def snapshot (s : State) : List (Option Lane) := [1,2,3,4].map s.live
def unchanged (a b : State) : Bool :=
  a.nextOrigin == b.nextOrigin && a.records == b.records && snapshot a == snapshot b

def finiteCheck : IO Unit := do
  let mut lifetimeCount := 0
  let mut headCount := 0
  let mut tokenCount := 0
  for oldKind in kinds do
    for newKind in kinds do
      for oldDue in [8,10,30] do
        for newDue in [8,10,30] do
          for job in [7,8] do
            for member in [9,10] do
              for newKey in [1,4] do
                let before := issue (create empty 2 20 1) 2 .blocked 8
                let old := node (fresh 1 7 9) 1 oldKind oldDue
                let first := issue (create before 1 7 9) 1 oldKind oldDue
                let after := node (fresh 2 30 1) 3 .blocked 40
                let all := issue (create first 3 30 1) 3 .blocked 40
                let created := create (retire all 1) newKey job member
                let current := node (fresh 3 job member) newKey newKind newDue
                let recreated := issue created newKey newKind newDue
                let firstRef := node (fresh 0 20 1) 2 .blocked 8
                unless recreated.records == [firstRef,old,after,current] &&
                    effectiveRecords recreated == [firstRef,after,current] do
                  throw (IO.userError "retained minority stale record not excluded")
                unless !valid recreated old && valid recreated current &&
                    (nextDeadline recreated == nextDeadline (compact recreated)) do
                  throw (IO.userError "fresh-lifetime identity or timer projection mismatch")
                for now in [0,8,10,30,40] do
                  let result := consume recreated old now
                  unless !result.2 && unchanged result.1 recreated do
                    throw (IO.userError "obsolete lifetime authorized a transition")
                  let control := consume recreated current now
                  unless control.2 == decide (newDue ≤ now) do
                    throw (IO.userError "current token did not match actual deadline")
                  if control.2 then
                    unless !valid control.1 current &&
                        (effectiveRecords control.1 == [firstRef,after]) do
                      throw (IO.userError "consumed current identity survived")
                lifetimeCount := lifetimeCount+1
              -- Same origin, changed head job/member; same numerical
              -- generation deliberately reused after different head.
              let old := node (fresh 0 7 9) 1 oldKind oldDue
              let first := issue (create empty 1 7 9) 1 oldKind oldDue
              let changed := rehead first 1 job member
              let same := job == 7 && member == 9
              unless valid changed old == same do
                throw (IO.userError "head identity reset/retirement mismatch")
              let next := issue changed 1 newKind newDue
              let newGen := if same then 1 else 0
              let current := node {fresh 0 job member with generation:=newGen} 1 newKind newDue
              unless valid next current do throw (IO.userError "new head token invalid")
              unless valid next old == (same && oldKind != newKind) do
                throw (IO.userError "stale head or generation accepted")
              headCount := headCount+1
  for k in kinds do
    let s := issue (create empty 1 7 9) 1 k 10
    let r := node (fresh 0 7 9) 1 k 10
    let other := if k == .blocked then Kind.aging else Kind.blocked
    let wrong := [{r with key:=42},{r with origin:=42},{r with job:=42},
      {r with member:=42},{r with kind:=other},{r with stamp:=⟨2,10⟩},{r with stamp:=⟨1,30⟩}]
    for x in wrong do
      unless !valid s x && !(consume s x 40).2 && unchanged (consume s x 40).1 s do
        throw (IO.userError "single-field wrong identity accepted")
      tokenCount := tokenCount+1
  IO.println s!"PASS: {lifetimeCount} fresh/reused lifetime histories, {headCount} head/generation histories, {tokenCount} single-field wrong token controls (all three record kinds)"

#print axioms setSlotExact
#print axioms setSlotFrame
#print axioms matchingIff
#print axioms validCurrent
#print axioms originCreate
#print axioms originRetire
#print axioms originRehead
#print axioms installOrigin
#print axioms originIssue
#print axioms setSlotOrigin
#print axioms originConsume
#print axioms originCompact
#print axioms traceOriginBound
#print axioms floorModify
#print axioms floorCreate
#print axioms floorRetire
#print axioms floorRehead
#print axioms floorIssue
#print axioms floorConsume
#print axioms floorCompact
#print axioms traceFloor
#print axioms oldOriginCannotReturn
#print axioms retirementInvalidates
#print axioms createFreshLive
#print axioms createRetainsRecords
#print axioms previousRecordCannotWakeFresh
#print axioms issueCurrentValid
#print axioms sameHeadRearmNoReset
#print axioms issueCurrentPublished
#print axioms freshLocalBound
#print axioms installLocalBound
#print axioms issueInvalidatesPriorSameKind
#print axioms clearLocalBound
#print axioms localModify
#print axioms localCreate
#print axioms localRetire
#print axioms localRehead
#print axioms localIssue
#print axioms localConsume
#print axioms traceLocalBound
#print axioms mismatchHeadInvalid
#print axioms mismatchOriginInvalid
#print axioms staleConsumeStutters
#print axioms futureConsumeStutters
#print axioms validDueConsume
#print axioms consumedRecordInvalid
#print axioms filterStale
#print axioms stalePrefixNoEffect
#print axioms staleMiddleNoEffect
#print axioms staleMiddleNoDeadline
#print axioms stalePrefixNoDeadline
#print axioms oldOriginCannotConsume
#print axioms oldHistoryNoDeadline
#print axioms compactionNoDeadline
#print axioms reviewFreshOrigin
#print axioms reviewFreshOriginNoWake
#print axioms reviewHeadJob
#print axioms reviewHeadMember
#print axioms reviewGeneration
#print axioms reviewCurrent
#print axioms reviewCurrentDue
#print axioms reviewCurrentFuture
#print axioms reviewMinorityInitial
#print axioms reviewMinorityAfterFirst
#print axioms reviewMinorityNoWake
#print axioms reviewWrongDeadline
#print axioms reviewWrongKind
#print axioms reviewSameHeadKeepsCurrent
#print axioms reviewCandidateNoTimer
end LaneLifetime
def main : IO Unit := LaneLifetime.finiteCheck
