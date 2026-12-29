import Std
namespace Cleanroom

-- Toy choices: five independent fixed windows, one optional exclusive lane,
-- integer monotone time, positive integral weights, ascending ticket dispatch.
inductive Phase where
  | pending | reserved | running | done
  deriving Repr, DecidableEq, BEq

structure Job where
  slot : Nat
  ticket : Nat
  chat : Nat
  resource : Nat
  weight : Nat
  lane : Bool
  phase : Phase := .pending
  epochs : List Nat := []
  deriving Repr, DecidableEq, BEq

def scopes (j : Job) : List Nat := [0, 1+j.chat, 3+j.resource]

structure State where
  cap : List Nat := [5,3,4,3,4]
  width : List Nat := [7,3,5,4,6]
  now : Nat := 0
  nextTicket : Nat := 0
  jobs : List Job := []
  penalty : List Nat := [0,0,0,0,0]
  spent : List Nat := [0,0,0,0,0]
  grants : List Nat := []
  starts : List (Nat × Job) := []
  deriving Repr, DecidableEq, BEq

def get (xs : List Nat) (k : Nat) : Nat := xs[k]?.getD 0
def epoch (s : State) (k : Nat) : Nat := s.now / get s.width k
def epochs (s : State) (j : Job) : List Nat := (scopes j).map (epoch s)
def active (j : Job) : Bool := j.phase == .running || j.phase == .reserved
def holds (s : State) (k : Nat) : Nat :=
  (s.jobs.filter (fun j => j.phase == .reserved && (scopes j).contains k)).foldl
    (fun n j => n+j.weight) 0
def clearPenalty (s : State) (j : Job) : Bool :=
  (scopes j).all (fun k => decide (get s.penalty k ≤ s.now))
def eligible (s : State) (j : Job) : Bool :=
  j.phase == .pending && clearPenalty s j &&
  (!j.lane || !(s.jobs.any (fun x => x.lane && active x))) &&
  (scopes j).all (fun k => decide (get s.spent k + holds s k + j.weight ≤ get s.cap k))
def put (s : State) (j : Job) : State :=
  {s with jobs := (s.jobs.filter (fun x => x.slot != j.slot)) ++ [j]}
def tickets (s : State) : List Job :=
  s.jobs.mergeSort (fun a b => decide (a.ticket ≤ b.ticket))
def setAt (xs : List Nat) (k : Nat) (value : Nat) : List Nat :=
  xs.zipIdx.map (fun p => if p.2 == k then value else p.1)

inductive Event where
  | submit (slot chat resource weight : Nat) (lane : Bool)
  | dispatch
  | start (slot ticket : Nat)
  | finish (slot ticket : Nat)
  | cancel (slot ticket : Nat)
  | noRequest (slot ticket : Nat)
  | tick (now : Nat)
  | penalty (scope untilTime : Nat)
  deriving Repr, DecidableEq, BEq

def findJob (s : State) (slot ticket : Nat) : Option Job :=
  s.jobs.find? (fun j => j.slot == slot && j.ticket == ticket)

def step (s : State) : Event → State × Option Nat
  | .submit slot chat resource weight lane =>
    if chat ≥ 2 || resource ≥ 2 || weight == 0 then (s,none) else
    if s.jobs.any (fun j => j.slot == slot && j.phase == .running) then (s,none) else
      let t := s.nextTicket+1
      let j : Job := {slot, ticket := t, chat, resource, weight, lane}
      ({ put s j with nextTicket := t}, some t)
  | .dispatch =>
    match (tickets s).find? (eligible s) with
    | none => (s,none)
    | some j =>
      let r := {j with phase := .reserved, epochs := epochs s j}
      ({put s r with grants := s.grants ++ [j.ticket]}, some j.ticket)
  | .start slot ticket =>
    match findJob s slot ticket with
    | some j =>
      if j.phase == .reserved && clearPenalty s j && j.epochs == epochs s j then
        let spend := s.spent.zipIdx.map (fun p =>
          if (scopes j).contains p.2 then p.1+j.weight else p.1)
        let t := put s {j with phase := .running}
        ({t with
          spent := spend
          starts := s.starts ++ [(s.now,j)]}, some ticket)
      else (s,none)
    | none => (s,none)
  | .finish slot ticket =>
    match findJob s slot ticket with
    | some j => if j.phase == .running then (put s {j with phase := .done},some ticket) else (s,none)
    | none => (s,none)
  | .cancel slot ticket =>
    match findJob s slot ticket with
    | some j => if j.phase != .done then (put s {j with phase := .done},some ticket) else (s,none)
    | none => (s,none)
  | .noRequest slot ticket =>
    match findJob s slot ticket with
    | some j => if j.phase == .reserved then (put s {j with phase := .done},some ticket) else (s,none)
    | none => (s,none)
  | .tick now =>
    if now < s.now then (s,none) else
      let t := {s with now := now}
      let spent := s.spent.zipIdx.map (fun p =>
        if epoch s p.2 == epoch t p.2 then p.1 else 0)
      let jobs := s.jobs.map (fun j =>
        if j.phase == .reserved && j.epochs != epochs t j
        then {j with phase := .done} else j)
      ({t with spent := spent, jobs := jobs},some now)
  | .penalty k d =>
    if k ≥ 5 then (s,none) else
      let untilTime := max d (get s.penalty k)
      ({s with penalty := setAt s.penalty k untilTime},some untilTime)

-- Independent accounting from successful starts, not from step's counters.
def accrued (s : State) (k : Nat) : Nat :=
  (s.starts.filter (fun (t,j) =>
    t / get s.width k == epoch s k && (scopes j).contains k)).foldl
    (fun n p => n+p.2.weight) 0

def distinct (xs : List Nat) : Bool := xs.eraseDups.length == xs.length

def invariant (s : State) : Bool :=
  (List.range 5).all (fun k =>
    get s.spent k == accrued s k &&
    decide (accrued s k + holds s k ≤ get s.cap k)) &&
  decide ((s.jobs.filter (fun j => j.lane && active j)).length ≤ 1) &&
  s.jobs.all (fun j => j.phase != .reserved || j.epochs == epochs s j) &&
  distinct s.grants && distinct (s.starts.map fun p => p.2.ticket) &&
  s.starts.all (fun p => s.grants.contains p.2.ticket)

def replay (s : State) (es : List Event) : State :=
  es.foldl (fun x e => (step x e).1) s

def checked (s : State) (es : List Event) : Bool :=
  match es with
  | [] => invariant s
  | e::rest =>
    let (t,r) := step s e
    let hasProgress := s.jobs.any (eligible s)
    invariant s && invariant t && decide (s.now ≤ t.now) &&
    (List.range 5).all (fun k => decide (get s.penalty k ≤ get t.penalty k)) &&
    (r.isSome || s == t) &&
    (match e with | .dispatch => r.isSome == hasProgress | _ => true) &&
    checked t rest

def initial : State := {}
def targeted : List Event :=
  [.submit 0 0 0 2 true, .dispatch, .submit 1 0 1 2 true,
   .submit 2 1 1 2 false, .dispatch, .start 2 3, .start 2 3,
   .noRequest 0 1, .dispatch, .cancel 1 2, .submit 1 0 1 2 false,
   .penalty 1 8, .penalty 1 2, .dispatch, .cancel 2 3,
   .submit 2 1 0 1 false, .dispatch, .submit 2 1 0 1 false, .start 2 5,
   .dispatch, .tick 4, .start 2 6, .dispatch, .tick 8, .dispatch,
   .start 1 4, .finish 1 4]

-- Executable finite checks, intentionally not represented as general theorems.
#guard checked initial targeted
#guard (replay initial [.submit 0 0 0 2 false,.dispatch,.start 0 1]).spent ==
  [2,2,0,2,0]
#guard (replay initial [.submit 0 0 0 2 false,.dispatch,.noRequest 0 1]).spent ==
  [0,0,0,0,0]

#eval checked initial targeted


-- Cross-language projection generated from corpus.jsonl by crosscheck.py.
-- Every job field, counters and ledgers, time, and exact reply are compared.
abbrev JobView := Nat × Nat × Nat × Nat × Nat × Bool × Nat × List Nat
abbrev StateView := Nat × Nat × List JobView × List Nat × List Nat × List Nat × List (Nat × Nat)
def phaseCode : Phase → Nat
  | .pending => 0
  | .reserved => 1
  | .running => 2
  | .done => 3
def project (s : State) : StateView :=
  (s.now,s.nextTicket,
    (s.jobs.mergeSort (fun a b => decide (a.slot ≤ b.slot))).map (fun j =>
      (j.slot,j.ticket,j.chat,j.resource,j.weight,j.lane,phaseCode j.phase,j.epochs)),
    s.penalty,s.spent,s.grants,s.starts.map (fun p => (p.1,p.2.ticket)))
def observations (s : State) : List Event → List (Option Nat × StateView)
  | [] => []
  | e::rest =>
    let (t,r) := step s e
    (r,project t)::observations t rest

def crossInit0 : State := { cap := [5, 3, 4, 3, 4], width := [7, 3, 5, 4, 6] }
def crossEvents0 : List Event := [.submit 0 0 0 2 true, .dispatch, .submit 1 0 1 2 true, .submit 2 1 1 2 false, .dispatch, .start 2 3, .start 2 3, .noRequest 0 1, .dispatch, .cancel 1 2, .submit 1 0 1 2 false, .penalty 1 8, .penalty 1 2, .dispatch, .cancel 2 3, .submit 2 1 0 1 false, .dispatch, .submit 2 1 0 1 false, .start 2 5, .dispatch, .tick 4, .start 2 6, .dispatch, .tick 8, .dispatch, .start 1 4, .finish 1 4]
def crossExpected0 : List (Option Nat × StateView) := [
  (some 1, (0, 1, [(0, 1, 0, 0, 2, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 1, (0, 1, [(0, 1, 0, 0, 2, true, 1, [0, 0, 0])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [])),
  (some 2, (0, 2, [(0, 1, 0, 0, 2, true, 1, [0, 0, 0]), (1, 2, 0, 1, 2, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [])),
  (some 3, (0, 3, [(0, 1, 0, 0, 2, true, 1, [0, 0, 0]), (1, 2, 0, 1, 2, true, 0, []), (2, 3, 1, 1, 2, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [])),
  (some 3, (0, 3, [(0, 1, 0, 0, 2, true, 1, [0, 0, 0]), (1, 2, 0, 1, 2, true, 0, []), (2, 3, 1, 1, 2, false, 1, [0, 0, 0])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 3], [])),
  (some 3, (0, 3, [(0, 1, 0, 0, 2, true, 1, [0, 0, 0]), (1, 2, 0, 1, 2, true, 0, []), (2, 3, 1, 1, 2, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3], [(0, 3)])),
  (none, (0, 3, [(0, 1, 0, 0, 2, true, 1, [0, 0, 0]), (1, 2, 0, 1, 2, true, 0, []), (2, 3, 1, 1, 2, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3], [(0, 3)])),
  (some 1, (0, 3, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 2, 0, 1, 2, true, 0, []), (2, 3, 1, 1, 2, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3], [(0, 3)])),
  (some 2, (0, 3, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 2, 0, 1, 2, true, 1, [0, 0, 0]), (2, 3, 1, 1, 2, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2], [(0, 3)])),
  (some 2, (0, 3, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 2, 0, 1, 2, true, 3, [0, 0, 0]), (2, 3, 1, 1, 2, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2], [(0, 3)])),
  (some 4, (0, 4, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 3, 1, 1, 2, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2], [(0, 3)])),
  (some 8, (0, 4, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 3, 1, 1, 2, false, 2, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2], [(0, 3)])),
  (some 8, (0, 4, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 3, 1, 1, 2, false, 2, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2], [(0, 3)])),
  (none, (0, 4, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 3, 1, 1, 2, false, 2, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2], [(0, 3)])),
  (some 3, (0, 4, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 3, 1, 1, 2, false, 3, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2], [(0, 3)])),
  (some 5, (0, 5, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 5, 1, 0, 1, false, 0, [])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2], [(0, 3)])),
  (some 5, (0, 5, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 5, 1, 0, 1, false, 1, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2, 5], [(0, 3)])),
  (some 6, (0, 6, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 6, 1, 0, 1, false, 0, [])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2, 5], [(0, 3)])),
  (none, (0, 6, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 6, 1, 0, 1, false, 0, [])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2, 5], [(0, 3)])),
  (some 6, (0, 6, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 6, 1, 0, 1, false, 1, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2, 5, 6], [(0, 3)])),
  (some 4, (4, 6, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 6, 1, 0, 1, false, 3, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2, 5, 6], [(0, 3)])),
  (none, (4, 6, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 6, 1, 0, 1, false, 3, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2, 5, 6], [(0, 3)])),
  (none, (4, 6, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 6, 1, 0, 1, false, 3, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 0, 2, 0, 2], [1, 3, 2, 5, 6], [(0, 3)])),
  (some 8, (8, 6, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 0, []), (2, 6, 1, 0, 1, false, 3, [0, 0, 0])], [0, 8, 0, 0, 0], [0, 0, 0, 0, 0], [1, 3, 2, 5, 6], [(0, 3)])),
  (some 4, (8, 6, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 1, [1, 2, 1]), (2, 6, 1, 0, 1, false, 3, [0, 0, 0])], [0, 8, 0, 0, 0], [0, 0, 0, 0, 0], [1, 3, 2, 5, 6, 4], [(0, 3)])),
  (some 4, (8, 6, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 2, [1, 2, 1]), (2, 6, 1, 0, 1, false, 3, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 2, 0, 0, 2], [1, 3, 2, 5, 6, 4], [(0, 3), (8, 4)])),
  (some 4, (8, 6, [(0, 1, 0, 0, 2, true, 3, [0, 0, 0]), (1, 4, 0, 1, 2, false, 3, [1, 2, 1]), (2, 6, 1, 0, 1, false, 3, [0, 0, 0])], [0, 8, 0, 0, 0], [2, 2, 0, 0, 2], [1, 3, 2, 5, 6, 4], [(0, 3), (8, 4)]))]
#guard observations crossInit0 crossEvents0 == crossExpected0
#guard checked crossInit0 crossEvents0

def crossInit1 : State := { cap := [9, 9, 9, 9, 9], width := [8, 9, 10, 11, 12] }
def crossEvents1 : List Event := [.submit 0 0 0 1 true, .dispatch, .submit 1 1 1 1 true, .dispatch, .submit 2 1 0 1 false, .dispatch, .penalty 3 4, .start 0 1, .start 2 3, .tick 4, .start 0 1, .finish 0 1, .dispatch, .start 1 2]
def crossExpected1 : List (Option Nat × StateView) := [
  (some 1, (0, 1, [(0, 1, 0, 0, 1, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 1, (0, 1, [(0, 1, 0, 0, 1, true, 1, [0, 0, 0])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [])),
  (some 2, (0, 2, [(0, 1, 0, 0, 1, true, 1, [0, 0, 0]), (1, 2, 1, 1, 1, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [])),
  (none, (0, 2, [(0, 1, 0, 0, 1, true, 1, [0, 0, 0]), (1, 2, 1, 1, 1, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [])),
  (some 3, (0, 3, [(0, 1, 0, 0, 1, true, 1, [0, 0, 0]), (1, 2, 1, 1, 1, true, 0, []), (2, 3, 1, 0, 1, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [])),
  (some 3, (0, 3, [(0, 1, 0, 0, 1, true, 1, [0, 0, 0]), (1, 2, 1, 1, 1, true, 0, []), (2, 3, 1, 0, 1, false, 1, [0, 0, 0])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 3], [])),
  (some 4, (0, 3, [(0, 1, 0, 0, 1, true, 1, [0, 0, 0]), (1, 2, 1, 1, 1, true, 0, []), (2, 3, 1, 0, 1, false, 1, [0, 0, 0])], [0, 0, 0, 4, 0], [0, 0, 0, 0, 0], [1, 3], [])),
  (none, (0, 3, [(0, 1, 0, 0, 1, true, 1, [0, 0, 0]), (1, 2, 1, 1, 1, true, 0, []), (2, 3, 1, 0, 1, false, 1, [0, 0, 0])], [0, 0, 0, 4, 0], [0, 0, 0, 0, 0], [1, 3], [])),
  (none, (0, 3, [(0, 1, 0, 0, 1, true, 1, [0, 0, 0]), (1, 2, 1, 1, 1, true, 0, []), (2, 3, 1, 0, 1, false, 1, [0, 0, 0])], [0, 0, 0, 4, 0], [0, 0, 0, 0, 0], [1, 3], [])),
  (some 4, (4, 3, [(0, 1, 0, 0, 1, true, 1, [0, 0, 0]), (1, 2, 1, 1, 1, true, 0, []), (2, 3, 1, 0, 1, false, 1, [0, 0, 0])], [0, 0, 0, 4, 0], [0, 0, 0, 0, 0], [1, 3], [])),
  (some 1, (4, 3, [(0, 1, 0, 0, 1, true, 2, [0, 0, 0]), (1, 2, 1, 1, 1, true, 0, []), (2, 3, 1, 0, 1, false, 1, [0, 0, 0])], [0, 0, 0, 4, 0], [1, 1, 0, 1, 0], [1, 3], [(4, 1)])),
  (some 1, (4, 3, [(0, 1, 0, 0, 1, true, 3, [0, 0, 0]), (1, 2, 1, 1, 1, true, 0, []), (2, 3, 1, 0, 1, false, 1, [0, 0, 0])], [0, 0, 0, 4, 0], [1, 1, 0, 1, 0], [1, 3], [(4, 1)])),
  (some 2, (4, 3, [(0, 1, 0, 0, 1, true, 3, [0, 0, 0]), (1, 2, 1, 1, 1, true, 1, [0, 0, 0]), (2, 3, 1, 0, 1, false, 1, [0, 0, 0])], [0, 0, 0, 4, 0], [1, 1, 0, 1, 0], [1, 3, 2], [(4, 1)])),
  (some 2, (4, 3, [(0, 1, 0, 0, 1, true, 3, [0, 0, 0]), (1, 2, 1, 1, 1, true, 2, [0, 0, 0]), (2, 3, 1, 0, 1, false, 1, [0, 0, 0])], [0, 0, 0, 4, 0], [2, 1, 1, 1, 1], [1, 3, 2], [(4, 1), (4, 2)]))]
#guard observations crossInit1 crossEvents1 == crossExpected1
#guard checked crossInit1 crossEvents1

def crossInit2 : State := { cap := [4, 2, 3, 2, 3], width := [5, 2, 3, 4, 6] }
def crossEvents2 : List Event := [.submit 0 0 0 2 false, .dispatch, .start 0 1, .submit 1 0 0 2 false, .dispatch, .start 1 2, .tick 2, .dispatch, .tick 4, .dispatch, .tick 5, .dispatch]
def crossExpected2 : List (Option Nat × StateView) := [
  (some 1, (0, 1, [(0, 1, 0, 0, 2, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 1, (0, 1, [(0, 1, 0, 0, 2, false, 1, [0, 0, 0])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [])),
  (some 1, (0, 1, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1], [(0, 1)])),
  (some 2, (0, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 0, 0, 2, false, 0, [])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1], [(0, 1)])),
  (none, (0, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 0, 0, 2, false, 0, [])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1], [(0, 1)])),
  (none, (0, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 0, 0, 2, false, 0, [])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1], [(0, 1)])),
  (some 2, (2, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 0, 0, 2, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 0, 2, 0], [1], [(0, 1)])),
  (none, (2, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 0, 0, 2, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 0, 2, 0], [1], [(0, 1)])),
  (some 4, (4, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 0, 0, 2, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 0, 0, 0], [1], [(0, 1)])),
  (some 2, (4, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 0, 0, 2, false, 1, [0, 2, 1])], [0, 0, 0, 0, 0], [2, 0, 0, 0, 0], [1, 2], [(0, 1)])),
  (some 5, (5, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 0, 0, 2, false, 3, [0, 2, 1])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 2], [(0, 1)])),
  (none, (5, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 0, 0, 2, false, 3, [0, 2, 1])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 2], [(0, 1)]))]
#guard observations crossInit2 crossEvents2 == crossExpected2
#guard checked crossInit2 crossEvents2

def crossInit3 : State := { cap := [4, 2, 3, 2, 3], width := [5, 2, 3, 4, 6] }
def crossEvents3 : List Event := [.submit 0 0 0 2 false, .dispatch, .start 0 1, .submit 1 1 0 3 false, .dispatch, .start 1 2, .tick 2, .dispatch, .tick 4, .dispatch, .tick 5, .dispatch]
def crossExpected3 : List (Option Nat × StateView) := [
  (some 1, (0, 1, [(0, 1, 0, 0, 2, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 1, (0, 1, [(0, 1, 0, 0, 2, false, 1, [0, 0, 0])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [])),
  (some 1, (0, 1, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1], [(0, 1)])),
  (some 2, (0, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 0, 3, false, 0, [])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1], [(0, 1)])),
  (none, (0, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 0, 3, false, 0, [])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1], [(0, 1)])),
  (none, (0, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 0, 3, false, 0, [])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1], [(0, 1)])),
  (some 2, (2, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 0, 3, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 0, 2, 0], [1], [(0, 1)])),
  (none, (2, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 0, 3, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 0, 2, 0], [1], [(0, 1)])),
  (some 4, (4, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 0, 3, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 0, 0, 0], [1], [(0, 1)])),
  (none, (4, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 0, 3, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 0, 0, 0], [1], [(0, 1)])),
  (some 5, (5, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 0, 3, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [(0, 1)])),
  (none, (5, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 0, 3, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [(0, 1)]))]
#guard observations crossInit3 crossEvents3 == crossExpected3
#guard checked crossInit3 crossEvents3

def crossInit4 : State := { cap := [4, 2, 3, 2, 3], width := [5, 2, 3, 4, 6] }
def crossEvents4 : List Event := [.submit 0 0 0 2 false, .dispatch, .start 0 1, .submit 1 1 1 1 false, .dispatch, .start 1 2, .tick 2, .dispatch, .tick 4, .dispatch, .tick 5, .dispatch]
def crossExpected4 : List (Option Nat × StateView) := [
  (some 1, (0, 1, [(0, 1, 0, 0, 2, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 1, (0, 1, [(0, 1, 0, 0, 2, false, 1, [0, 0, 0])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1], [])),
  (some 1, (0, 1, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1], [(0, 1)])),
  (some 2, (0, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 1, 1, false, 0, [])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1], [(0, 1)])),
  (some 2, (0, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 1, 1, false, 1, [0, 0, 0])], [0, 0, 0, 0, 0], [2, 2, 0, 2, 0], [1, 2], [(0, 1)])),
  (some 2, (0, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 1, 1, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [3, 2, 1, 2, 1], [1, 2], [(0, 1), (0, 2)])),
  (some 2, (2, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 1, 1, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [3, 0, 1, 2, 1], [1, 2], [(0, 1), (0, 2)])),
  (none, (2, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 1, 1, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [3, 0, 1, 2, 1], [1, 2], [(0, 1), (0, 2)])),
  (some 4, (4, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 1, 1, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [3, 0, 0, 0, 1], [1, 2], [(0, 1), (0, 2)])),
  (none, (4, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 1, 1, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [3, 0, 0, 0, 1], [1, 2], [(0, 1), (0, 2)])),
  (some 5, (5, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 1, 1, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [1, 2], [(0, 1), (0, 2)])),
  (none, (5, 2, [(0, 1, 0, 0, 2, false, 2, [0, 0, 0]), (1, 2, 1, 1, 1, false, 2, [0, 0, 0])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [1, 2], [(0, 1), (0, 2)]))]
#guard observations crossInit4 crossEvents4 == crossExpected4
#guard checked crossInit4 crossEvents4

def crossInit5 : State := { cap := [1, 2, 2, 1, 2], width := [4, 7, 5, 2, 5] }
def crossEvents5 : List Event := [.tick 0, .start 2 1, .submit 0 1 1 1 false, .tick 0, .tick 4, .submit 1 0 1 4 true, .submit 0 0 0 1 true, .dispatch, .submit 0 0 1 1 false, .submit 0 0 0 3 true, .tick 8, .noRequest 0 5, .penalty 3 8, .cancel 2 1, .submit 0 1 1 4 true, .cancel 1 2, .penalty 0 14, .tick 12, .finish 0 6, .dispatch, .submit 2 0 1 3 true, .tick 14, .start 2 7, .submit 0 0 0 2 true, .finish 1 2, .submit 2 1 0 1 false, .submit 2 0 1 1 false, .penalty 0 18, .tick 18, .dispatch, .penalty 4 16, .cancel 2 10]
def crossExpected5 : List (Option Nat × StateView) := [
  (some 0, (0, 0, [], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (none, (0, 0, [], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 1, (0, 1, [(0, 1, 1, 1, 1, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 0, (0, 1, [(0, 1, 1, 1, 1, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 4, (4, 1, [(0, 1, 1, 1, 1, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 2, (4, 2, [(0, 1, 1, 1, 1, false, 0, []), (1, 2, 0, 1, 4, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 3, (4, 3, [(0, 3, 0, 0, 1, true, 0, []), (1, 2, 0, 1, 4, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 3, (4, 3, [(0, 3, 0, 0, 1, true, 1, [1, 0, 2]), (1, 2, 0, 1, 4, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 4, (4, 4, [(0, 4, 0, 1, 1, false, 0, []), (1, 2, 0, 1, 4, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 5, (4, 5, [(0, 5, 0, 0, 3, true, 0, []), (1, 2, 0, 1, 4, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 8, (8, 5, [(0, 5, 0, 0, 3, true, 0, []), (1, 2, 0, 1, 4, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [3], [])),
  (none, (8, 5, [(0, 5, 0, 0, 3, true, 0, []), (1, 2, 0, 1, 4, true, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 8, (8, 5, [(0, 5, 0, 0, 3, true, 0, []), (1, 2, 0, 1, 4, true, 0, [])], [0, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (none, (8, 5, [(0, 5, 0, 0, 3, true, 0, []), (1, 2, 0, 1, 4, true, 0, [])], [0, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 6, (8, 6, [(0, 6, 1, 1, 4, true, 0, []), (1, 2, 0, 1, 4, true, 0, [])], [0, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 2, (8, 6, [(0, 6, 1, 1, 4, true, 0, []), (1, 2, 0, 1, 4, true, 3, [])], [0, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 14, (8, 6, [(0, 6, 1, 1, 4, true, 0, []), (1, 2, 0, 1, 4, true, 3, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 12, (12, 6, [(0, 6, 1, 1, 4, true, 0, []), (1, 2, 0, 1, 4, true, 3, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (none, (12, 6, [(0, 6, 1, 1, 4, true, 0, []), (1, 2, 0, 1, 4, true, 3, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (none, (12, 6, [(0, 6, 1, 1, 4, true, 0, []), (1, 2, 0, 1, 4, true, 3, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 7, (12, 7, [(0, 6, 1, 1, 4, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 7, 0, 1, 3, true, 0, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 14, (14, 7, [(0, 6, 1, 1, 4, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 7, 0, 1, 3, true, 0, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (none, (14, 7, [(0, 6, 1, 1, 4, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 7, 0, 1, 3, true, 0, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 8, (14, 8, [(0, 8, 0, 0, 2, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 7, 0, 1, 3, true, 0, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (none, (14, 8, [(0, 8, 0, 0, 2, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 7, 0, 1, 3, true, 0, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 9, (14, 9, [(0, 8, 0, 0, 2, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 9, 1, 0, 1, false, 0, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 10, (14, 10, [(0, 8, 0, 0, 2, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 10, 0, 1, 1, false, 0, [])], [14, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 18, (14, 10, [(0, 8, 0, 0, 2, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 10, 0, 1, 1, false, 0, [])], [18, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 18, (18, 10, [(0, 8, 0, 0, 2, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 10, 0, 1, 1, false, 0, [])], [18, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3], [])),
  (some 10, (18, 10, [(0, 8, 0, 0, 2, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 10, 0, 1, 1, false, 1, [4, 2, 3])], [18, 0, 0, 8, 0], [0, 0, 0, 0, 0], [3, 10], [])),
  (some 16, (18, 10, [(0, 8, 0, 0, 2, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 10, 0, 1, 1, false, 1, [4, 2, 3])], [18, 0, 0, 8, 16], [0, 0, 0, 0, 0], [3, 10], [])),
  (some 10, (18, 10, [(0, 8, 0, 0, 2, true, 0, []), (1, 2, 0, 1, 4, true, 3, []), (2, 10, 0, 1, 1, false, 3, [4, 2, 3])], [18, 0, 0, 8, 16], [0, 0, 0, 0, 0], [3, 10], []))]
#guard observations crossInit5 crossEvents5 == crossExpected5
#guard checked crossInit5 crossEvents5

def crossInit6 : State := { cap := [4, 1, 3, 5, 3], width := [7, 3, 6, 3, 5] }
def crossEvents6 : List Event := [.tick 0, .submit 2 1 0 4 false, .tick 1, .penalty 3 0, .noRequest 1 2, .start 2 2, .dispatch, .dispatch, .start 0 1, .tick 3, .noRequest 2 1, .submit 1 1 1 2 true, .dispatch, .finish 0 1, .dispatch, .dispatch, .submit 0 1 1 3 true, .noRequest 0 3, .dispatch, .dispatch, .start 1 2, .finish 0 3, .dispatch, .start 0 3, .noRequest 1 2, .start 0 3, .start 2 1, .cancel 0 2, .dispatch, .submit 1 0 0 1 true, .tick 5, .submit 1 0 1 3 false]
def crossExpected6 : List (Option Nat × StateView) := [
  (some 0, (0, 0, [], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 1, (0, 1, [(2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 1, (1, 1, [(2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 0, (1, 1, [(2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (none, (1, 1, [(2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (none, (1, 1, [(2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (none, (1, 1, [(2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (none, (1, 1, [(2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (none, (1, 1, [(2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 3, (3, 1, [(2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (none, (3, 1, [(2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 2, (3, 2, [(1, 2, 1, 1, 2, true, 0, []), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [], [])),
  (some 2, (3, 2, [(1, 2, 1, 1, 2, true, 1, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2], [])),
  (none, (3, 2, [(1, 2, 1, 1, 2, true, 1, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2], [])),
  (none, (3, 2, [(1, 2, 1, 1, 2, true, 1, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2], [])),
  (none, (3, 2, [(1, 2, 1, 1, 2, true, 1, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2], [])),
  (some 3, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 1, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2], [])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 1, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2], [])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 1, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2], [])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 1, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2], [])),
  (some 2, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [2], [(3, 2)])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [2], [(3, 2)])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [2], [(3, 2)])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [2], [(3, 2)])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [2], [(3, 2)])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [2], [(3, 2)])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [2], [(3, 2)])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [2], [(3, 2)])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [2], [(3, 2)])),
  (none, (3, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 2], [2], [(3, 2)])),
  (some 5, (5, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 0], [2], [(3, 2)])),
  (none, (5, 3, [(0, 3, 1, 1, 3, true, 0, []), (1, 2, 1, 1, 2, true, 2, [0, 0, 0]), (2, 1, 1, 0, 4, false, 0, [])], [0, 0, 0, 0, 0], [2, 0, 2, 0, 0], [2], [(3, 2)]))]
#guard observations crossInit6 crossEvents6 == crossExpected6
#guard checked crossInit6 crossEvents6

#eval ((observations crossInit0 crossEvents0 == crossExpected0) && (observations crossInit1 crossEvents1 == crossExpected1) && (observations crossInit2 crossEvents2 == crossExpected2) && (observations crossInit3 crossEvents3 == crossExpected3) && (observations crossInit4 crossEvents4 == crossExpected4) && (observations crossInit5 crossEvents5 == crossExpected5) && (observations crossInit6 crossEvents6 == crossExpected6))
end Cleanroom
