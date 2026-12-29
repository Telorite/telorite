import Std
namespace CleanRoom
inductive Phase where
  | available | held | started | committed | cancelled | uncertain
  deriving BEq, DecidableEq, Repr, Inhabited
structure Job where
  epoch : Nat := 0
  phase : Phase := .available
  committedWrites : Nat := 0
  ack : Bool := false
  deriving BEq, Repr, Inhabited
inductive JobEvent where
  | claim | start (fence : Nat) | expire (fence : Nat)
  | commit (fence : Nat) | uncertain (fence : Nat)
  | ack (fence : Nat) | cancel
  deriving BEq, Repr, Inhabited

def terminal (p : Phase) : Bool :=
  p == .committed || p == .cancelled || p == .uncertain

def jobStep (s : Job) (e : JobEvent) : Job :=
  match e with
  | .claim => if s.phase == .available then { s with epoch := s.epoch + 1, phase := .held } else s
  | .start f => if s.phase == .held && f == s.epoch then { s with phase := .started } else s
  | .expire f => if f != s.epoch then s else
      if s.phase == .held then { s with phase := .available }
      else if s.phase == .started then { s with phase := .uncertain } else s
  | .commit f => if s.phase == .started && f == s.epoch then
      { s with phase := .committed, committedWrites := s.committedWrites + 1 } else s
  | .uncertain f => if s.phase == .started && f == s.epoch then { s with phase := .uncertain } else s
  | .ack f => if s.phase == .committed && f == s.epoch then { s with ack := true } else s
  | .cancel => if s.phase == .available || s.phase == .held then { s with phase := .cancelled } else s

def jobFence : JobEvent → Option Nat
  | .start f | .expire f | .commit f | .uncertain f | .ack f => some f
  | _ => none

def jobInvariant (s : Job) : Bool :=
  s.committedWrites <= 1 &&
  (s.phase == .committed) == (s.committedWrites == 1) &&
  (!s.ack || s.committedWrites == 1) &&
  ((s.phase == .held || s.phase == .started) == (!terminal s.phase && s.phase != .available))

def jobTransitionInvariant (s : Job) (e : JobEvent) (t : Job) : Bool :=
  s.epoch <= t.epoch && t.epoch <= s.epoch + 1 &&
  (if s.epoch != t.epoch then s.phase == .available && t.phase == .held else true) &&
  (if terminal s.phase then t.phase == s.phase && t.committedWrites == s.committedWrites else true) &&
  (if s.ack then t.ack else true) &&
  (if t.ack && !s.ack then s.phase == .committed else true) &&
  (if t.committedWrites > s.committedWrites then s.phase == .started && t.phase == .committed else true) &&
  (if let some f := jobFence e then if f != s.epoch then s == t else true else true) &&
  (if t.phase == .cancelled then t.committedWrites == 0 && !t.ack else true) &&
  (if t.phase == .uncertain then !t.ack && t.committedWrites == 0 else true)

def jobEvents (s : Job) : List JobEvent :=
  [.claim, .cancel] ++ (List.range (s.epoch + 2)).flatMap
    (fun f => [.start f, .expire f, .commit f, .uncertain f, .ack f])

-- Fairness is explicit: an active attempt receives its scheduled start, commit
-- and ack turns without intervening expiry or failure. A released lease is reclaimed.
def jobFairSuffix (s : Job) : List JobEvent :=
  match s.phase with
  | .available => [.claim, .start (s.epoch+1), .commit (s.epoch+1), .ack (s.epoch+1)]
  | .held => [.start s.epoch, .commit s.epoch, .ack s.epoch]
  | .started => [.commit s.epoch, .ack s.epoch]
  | .committed => [.ack s.epoch]
  | _ => []

def jobProgress (s : Job) : Bool :=
  let t := (jobFairSuffix s).foldl jobStep s
  if s.phase == .cancelled || s.phase == .uncertain then t == s
  else t.phase == .committed && t.ack && t.committedWrites == 1

structure Local where
  accepting : Bool := true
  producers : Nat := 2
  accepted : Nat := 0
  drained : Nat := 0
  discarded : Nat := 0
  rejected : Nat := 0
  session : Bool := true
  stopRequested : Bool := false
  stopped : Bool := false
  deriving BEq, Repr, Inhabited
inductive LocalEvent where
  | offer | complete | rejectQueued | producerGone | stop | teardown | finish
  deriving BEq, Repr, Inhabited

def outstanding (s : Local) := s.accepted - s.drained - s.discarded

def localStep (s : Local) (e : LocalEvent) : Local :=
  match e with
  | .offer => if s.producers == 0 then s
      else if s.accepting then { s with accepted := s.accepted + 1 }
      else { s with rejected := s.rejected + 1 }
  | .complete => if outstanding s > 0 then {s with drained := s.drained+1} else s
  | .rejectQueued => if outstanding s > 0 && !s.accepting then {s with discarded := s.discarded+1} else s
  | .producerGone => if s.producers > 1 then {s with producers := s.producers-1}
      else if s.producers == 1 then {s with producers := 0, accepting := false} else s
  | .stop => {s with stopRequested := true, accepting := false}
  | .teardown => if !s.accepting && outstanding s == 0 && s.producers == 0 then
      {s with session := false} else s
  | .finish => if s.stopRequested && !s.session && outstanding s == 0 && s.producers == 0 then
      {s with stopped := true} else s

def localEvents : List LocalEvent := [.offer, .complete, .rejectQueued, .producerGone, .stop, .teardown, .finish]

def localInvariant (s : Local) : Bool :=
  s.drained+s.discarded <= s.accepted &&
  (s.producers != 0 || !s.accepting) &&
  (s.session || (!s.accepting && s.producers == 0 && outstanding s == 0)) &&
  (!s.stopped || (s.stopRequested && !s.session && !s.accepting && s.producers == 0 && outstanding s == 0)) &&
  (!s.stopRequested || !s.accepting)

def localTransitionInvariant (s : Local) (_ : LocalEvent) (t : Local) : Bool :=
  s.accepted <= t.accepted && s.drained <= t.drained && s.discarded <= t.discarded &&
  s.rejected <= t.rejected && t.producers <= s.producers &&
  (s.accepting || !t.accepting) && (s.accepting || t.accepted == s.accepted) &&
  (s.session || !t.session) && (!s.stopped || t.stopped) &&
  (if t.stopped && !s.stopped then !s.session && s.stopRequested && outstanding s == 0 else true)

-- Environment fairness: every producer eventually departs, every accepted
-- item receives a completion (or an explicit reject); teardown and finish run.
def localFairSuffix (s : Local) : List LocalEvent :=
  [.stop] ++ List.replicate s.producers .producerGone ++
  List.replicate (outstanding s) .complete ++ [.teardown, .finish]
def localProgress (s : Local) : Bool :=
  let t := (localFairSuffix s).foldl localStep s
  t.stopped && !t.session && t.drained+t.discarded == t.accepted

def checkJob (s : Job) (e : JobEvent) : Bool :=
  let t := jobStep s e
  jobInvariant t && jobTransitionInvariant s e t && jobProgress t

def checkLocal (s : Local) (e : LocalEvent) : Bool :=
  let t := localStep s e
  localInvariant t && localTransitionInvariant s e t && localProgress t

-- BFS explores every reachable distinct state at each depth. Any rejected
-- event is retained as a stutter case; it is not silently omitted.
def jobLayers : Nat → List Job → Bool × Nat
  | 0, _ => (true,0)
  | n+1, ss =>
    let rows := ss.flatMap (fun s => (jobEvents s).map (fun e => (s,e)))
    let next := (rows.map (fun (s,e) => jobStep s e)).eraseDups
    let r := jobLayers n next
    (rows.all (fun (s,e) => checkJob s e) && r.1, rows.length+r.2)
def localLayers : Nat → List Local → Bool × Nat
  | 0, _ => (true,0)
  | n+1, ss =>
    let rows := ss.flatMap (fun s => localEvents.map (fun e => (s,e)))
    let next := (rows.map (fun (s,e) => localStep s e)).eraseDups
    let r := localLayers n next
    (rows.all (fun (s,e) => checkLocal s e) && r.1, rows.length+r.2)

def jobs (es : List JobEvent) := es.foldl jobStep (default : Job)
def locals (es : List LocalEvent) := es.foldl localStep (default : Local)
-- Explicit non-vacuity and order alternatives, independent of bounded census.
example : (jobs [.claim,.expire 1,.claim,.start 1]).phase = .held := by decide
example : (jobs [.claim,.expire 1,.claim,.start 2,.commit 1]).phase = .started := by decide
example : (jobs [.claim,.start 1,.ack 1]).ack = false := by decide
example : (jobs [.claim,.start 1,.commit 1,.ack 1]).ack = true := by decide
example : (jobs [.claim,.cancel,.start 1]).phase = .cancelled := by decide
example : (jobs [.claim,.start 1,.expire 1,.commit 1]).phase = .uncertain := by decide
example : (jobs [.claim,.start 1,.commit 1,.expire 1]).phase = .committed := by decide
example : (locals [.offer,.stop,.finish]).stopped = false := by decide
example : (locals [.offer,.stop,.offer,.producerGone,.producerGone,.complete,.teardown,.finish]).stopped = true := by decide
example : (locals [.offer,.stop,.producerGone,.rejectQueued,.producerGone,.teardown,.finish]).stopped = true := by decide
example : (locals [.producerGone,.producerGone,.teardown]).session = false := by decide
#eval jobLayers 8 [default]
#eval localLayers 8 [default]
#guard (jobLayers 8 [default]).1 = true
#guard (localLayers 8 [default]).1 = true

-- Direct Python JSONL row crosschecks: job
-- job-000000
#guard (jobs [.claim] == ({ epoch := 1, phase := .held, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.start 1,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000001
#guard (jobs [.cancel] == ({ epoch := 0, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.cancel] == ({ epoch := 0, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
-- job-000002
#guard (jobs [.start 0] == ({ epoch := 0, phase := .available, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.start 0,.claim,.start 1,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000019
#guard (jobs [.claim,.start 1] == ({ epoch := 1, phase := .started, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.start 1,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000056
#guard (jobs [.claim,.claim,.expire 0] == ({ epoch := 1, phase := .held, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.expire 0,.start 1,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000095
#guard (jobs [.claim,.start 1,.expire 1] == ({ epoch := 1, phase := .uncertain, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.start 1,.expire 1] == ({ epoch := 1, phase := .uncertain, committedWrites := 0, ack := false } : Job)) = true
-- job-000096
#guard (jobs [.claim,.start 1,.commit 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := false } : Job)) = true
#guard (jobs [.claim,.start 1,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000111
#guard (jobs [.claim,.expire 1,.start 1] == ({ epoch := 1, phase := .available, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.expire 1,.start 1,.claim,.start 2,.commit 2,.ack 2] == ({ epoch := 2, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000167
#guard (jobs [.claim,.claim,.cancel,.uncertain 0] == ({ epoch := 1, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.cancel,.uncertain 0] == ({ epoch := 1, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
-- job-000222
#guard (jobs [.claim,.start 1,.expire 1,.commit 1] == ({ epoch := 1, phase := .uncertain, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.start 1,.expire 1,.commit 1] == ({ epoch := 1, phase := .uncertain, committedWrites := 0, ack := false } : Job)) = true
-- job-000241
#guard (jobs [.claim,.start 1,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
#guard (jobs [.claim,.start 1,.commit 1,.ack 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000278
#guard (jobs [.cancel,.claim,.claim,.commit 1] == ({ epoch := 0, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.cancel,.claim,.claim,.commit 1] == ({ epoch := 0, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
-- job-000333
#guard (jobs [.claim,.claim,.claim,.start 1,.ack 0] == ({ epoch := 1, phase := .started, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.start 1,.ack 0,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000389
#guard (jobs [.claim,.claim,.start 1,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
#guard (jobs [.claim,.claim,.start 1,.commit 1,.ack 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000444
#guard (jobs [.claim,.expire 1,.claim,.cancel,.uncertain 1] == ({ epoch := 2, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.expire 1,.claim,.cancel,.uncertain 1] == ({ epoch := 2, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
-- job-000500
#guard (jobs [.cancel,.claim,.claim,.claim,.claim] == ({ epoch := 0, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.cancel,.claim,.claim,.claim,.claim] == ({ epoch := 0, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
-- job-000555
#guard (jobs [.claim,.claim,.claim,.claim,.cancel,.commit 2] == ({ epoch := 1, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.claim,.cancel,.commit 2] == ({ epoch := 1, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
-- job-000611
#guard (jobs [.claim,.claim,.claim,.start 1,.commit 1,.start 0] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.start 1,.commit 1,.start 0,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000666
#guard (jobs [.claim,.claim,.expire 1,.claim,.cancel,.cancel] == ({ epoch := 2, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.expire 1,.claim,.cancel,.cancel] == ({ epoch := 2, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
-- job-000722
#guard (jobs [.claim,.claim,.expire 1,.claim,.expire 2,.expire 2] == ({ epoch := 2, phase := .available, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.expire 1,.claim,.expire 2,.expire 2,.claim,.start 3,.commit 3,.ack 3] == ({ epoch := 3, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000777
#guard (jobs [.claim,.expire 1,.claim,.expire 2,.claim,.start 0] == ({ epoch := 3, phase := .held, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.expire 1,.claim,.expire 2,.claim,.start 0,.start 3,.commit 3,.ack 3] == ({ epoch := 3, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000833
#guard (jobs [.claim,.claim,.claim,.claim,.claim,.claim,.start 1] == ({ epoch := 1, phase := .started, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.claim,.claim,.claim,.start 1,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000888
#guard (jobs [.claim,.claim,.claim,.claim,.claim,.expire 1,.ack 1] == ({ epoch := 1, phase := .available, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.claim,.claim,.expire 1,.ack 1,.claim,.start 2,.commit 2,.ack 2] == ({ epoch := 2, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000944
#guard (jobs [.claim,.claim,.claim,.claim,.expire 1,.claim,.ack 2] == ({ epoch := 2, phase := .held, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.claim,.expire 1,.claim,.ack 2,.start 2,.commit 2,.ack 2] == ({ epoch := 2, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-000999
#guard (jobs [.claim,.claim,.claim,.expire 1,.claim,.start 2,.uncertain 1] == ({ epoch := 2, phase := .started, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.expire 1,.claim,.start 2,.uncertain 1,.commit 2,.ack 2] == ({ epoch := 2, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-001055
#guard (jobs [.claim,.claim,.expire 1,.claim,.start 2,.commit 2,.claim] == ({ epoch := 2, phase := .committed, committedWrites := 1, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.expire 1,.claim,.start 2,.commit 2,.claim,.ack 2] == ({ epoch := 2, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-001110
#guard (jobs [.claim,.expire 1,.claim,.start 2,.commit 2,.ack 2,.ack 0] == ({ epoch := 2, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
#guard (jobs [.claim,.expire 1,.claim,.start 2,.commit 2,.ack 2,.ack 0,.ack 2] == ({ epoch := 2, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-001166
#guard (jobs [.claim,.expire 1,.claim,.expire 2,.claim,.start 3,.expire 2] == ({ epoch := 3, phase := .started, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.expire 1,.claim,.expire 2,.claim,.start 3,.expire 2,.commit 3,.ack 3] == ({ epoch := 3, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-001221
#guard (jobs [.start 0,.start 0,.start 0,.start 0,.start 0,.start 0,.start 0] == ({ epoch := 0, phase := .available, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.start 0,.start 0,.start 0,.start 0,.start 0,.start 0,.start 0,.claim,.start 1,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-001277
#guard (jobs [.claim,.claim,.claim,.claim,.claim,.claim,.start 1,.start 2] == ({ epoch := 1, phase := .started, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.claim,.claim,.claim,.start 1,.start 2,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-001332
#guard (jobs [.claim,.claim,.claim,.claim,.claim,.start 1,.commit 1,.ack 2] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.claim,.claim,.start 1,.commit 1,.ack 2,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-001388
#guard (jobs [.claim,.claim,.claim,.claim,.expire 1,.claim,.cancel,.ack 2] == ({ epoch := 2, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.claim,.expire 1,.claim,.cancel,.ack 2] == ({ epoch := 2, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
-- job-001443
#guard (jobs [.claim,.claim,.claim,.expire 1,.claim,.start 2,.expire 2,.uncertain 0] == ({ epoch := 2, phase := .uncertain, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.expire 1,.claim,.start 2,.expire 2,.uncertain 0] == ({ epoch := 2, phase := .uncertain, committedWrites := 0, ack := false } : Job)) = true
-- job-001499
#guard (jobs [.claim,.claim,.claim,.expire 1,.claim,.expire 2,.claim,.start 3] == ({ epoch := 3, phase := .started, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.claim,.expire 1,.claim,.expire 2,.claim,.start 3,.commit 3,.ack 3] == ({ epoch := 3, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-001554
#guard (jobs [.claim,.claim,.expire 1,.claim,.expire 2,.claim,.cancel,.expire 4] == ({ epoch := 3, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.expire 1,.claim,.expire 2,.claim,.cancel,.expire 4] == ({ epoch := 3, phase := .cancelled, committedWrites := 0, ack := false } : Job)) = true
-- job-001610
#guard (jobs [.claim,.claim,.expire 1,.claim,.expire 2,.claim,.expire 3,.uncertain 4] == ({ epoch := 3, phase := .available, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.claim,.claim,.expire 1,.claim,.expire 2,.claim,.expire 3,.uncertain 4,.claim,.start 4,.commit 4,.ack 4] == ({ epoch := 4, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-001665
#guard (jobs [.claim,.expire 1,.claim,.expire 2,.claim,.start 3,.commit 3,.ack 4] == ({ epoch := 3, phase := .committed, committedWrites := 1, ack := false } : Job)) = true
#guard (jobs [.claim,.expire 1,.claim,.expire 2,.claim,.start 3,.commit 3,.ack 4,.ack 3] == ({ epoch := 3, phase := .committed, committedWrites := 1, ack := true } : Job)) = true
-- job-001721
#guard (jobs [.start 0,.start 0,.start 0,.start 0,.start 0,.start 0,.start 0,.ack 1] == ({ epoch := 0, phase := .available, committedWrites := 0, ack := false } : Job)) = true
#guard (jobs [.start 0,.start 0,.start 0,.start 0,.start 0,.start 0,.start 0,.ack 1,.claim,.start 1,.commit 1,.ack 1] == ({ epoch := 1, phase := .committed, committedWrites := 1, ack := true } : Job)) = true

-- Direct Python JSONL row crosschecks: local
-- local-000000
#guard (locals [.offer] == ({ accepting := true, producers := 2, accepted := 1, drained := 0, discarded := 0, rejected := 0, session := true, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.offer,.stop,.producerGone,.producerGone,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 1, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000004
#guard (locals [.stop] == ({ accepting := false, producers := 2, accepted := 0, drained := 0, discarded := 0, rejected := 0, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.stop,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000028
#guard (locals [.stop,.offer] == ({ accepting := false, producers := 2, accepted := 0, drained := 0, discarded := 0, rejected := 1, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.stop,.offer,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000065
#guard (locals [.offer,.stop,.rejectQueued] == ({ accepting := false, producers := 2, accepted := 1, drained := 0, discarded := 1, rejected := 0, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.stop,.rejectQueued,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000096
#guard (locals [.producerGone,.producerGone,.teardown] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 0, session := false, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.producerGone,.producerGone,.teardown,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000127
#guard (locals [.offer,.offer,.rejectQueued,.complete] == ({ accepting := true, producers := 2, accepted := 2, drained := 1, discarded := 0, rejected := 0, session := true, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.rejectQueued,.complete,.stop,.producerGone,.producerGone,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 2, drained := 2, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000205
#guard (locals [.offer,.stop,.offer,.rejectQueued] == ({ accepting := false, producers := 2, accepted := 1, drained := 0, discarded := 1, rejected := 1, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.stop,.offer,.rejectQueued,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000254
#guard (locals [.complete,.stop,.offer,.rejectQueued] == ({ accepting := false, producers := 2, accepted := 0, drained := 0, discarded := 0, rejected := 1, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.complete,.stop,.offer,.rejectQueued,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000381
#guard (locals [.offer,.offer,.producerGone,.stop,.producerGone] == ({ accepting := false, producers := 0, accepted := 2, drained := 0, discarded := 0, rejected := 0, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.producerGone,.stop,.producerGone,.stop,.complete,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 2, drained := 2, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000495
#guard (locals [.offer,.producerGone,.producerGone,.rejectQueued,.teardown] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 0, session := false, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.offer,.producerGone,.producerGone,.rejectQueued,.teardown,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000507
#guard (locals [.offer,.producerGone,.stop,.offer,.producerGone] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 0, rejected := 1, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.producerGone,.stop,.offer,.producerGone,.stop,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 1, discarded := 0, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000608
#guard (locals [.producerGone,.producerGone,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
#guard (locals [.producerGone,.producerGone,.stop,.teardown,.finish,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000621
#guard (locals [.producerGone,.stop,.offer,.producerGone,.teardown] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 1, session := false, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.producerGone,.stop,.offer,.producerGone,.teardown,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000634
#guard (locals [.offer,.offer,.offer,.offer,.offer,.stop] == ({ accepting := false, producers := 2, accepted := 5, drained := 0, discarded := 0, rejected := 0, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.offer,.offer,.offer,.stop,.stop,.producerGone,.producerGone,.complete,.complete,.complete,.complete,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 5, drained := 5, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000761
#guard (locals [.offer,.offer,.complete,.complete,.stop,.teardown] == ({ accepting := false, producers := 2, accepted := 2, drained := 2, discarded := 0, rejected := 0, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.complete,.complete,.stop,.teardown,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 2, drained := 2, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-000888
#guard (locals [.offer,.offer,.producerGone,.stop,.rejectQueued,.finish] == ({ accepting := false, producers := 1, accepted := 2, drained := 0, discarded := 1, rejected := 0, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.producerGone,.stop,.rejectQueued,.finish,.stop,.producerGone,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 2, drained := 1, discarded := 1, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-001015
#guard (locals [.offer,.rejectQueued,.rejectQueued,.stop,.offer,.offer] == ({ accepting := false, producers := 2, accepted := 1, drained := 0, discarded := 0, rejected := 2, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.rejectQueued,.rejectQueued,.stop,.offer,.offer,.stop,.producerGone,.producerGone,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 1, discarded := 0, rejected := 2, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-001142
#guard (locals [.complete,.complete,.complete,.producerGone,.producerGone,.complete] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 0, session := true, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.complete,.complete,.complete,.producerGone,.producerGone,.complete,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-001245
#guard (locals [.producerGone,.stop,.offer,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
#guard (locals [.producerGone,.stop,.offer,.producerGone,.teardown,.finish,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-001269
#guard (locals [.offer,.offer,.offer,.offer,.offer,.rejectQueued,.rejectQueued] == ({ accepting := true, producers := 2, accepted := 5, drained := 0, discarded := 0, rejected := 0, session := true, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.offer,.offer,.offer,.rejectQueued,.rejectQueued,.stop,.producerGone,.producerGone,.complete,.complete,.complete,.complete,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 5, drained := 5, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-001396
#guard (locals [.offer,.offer,.offer,.complete,.rejectQueued,.rejectQueued,.producerGone] == ({ accepting := true, producers := 1, accepted := 3, drained := 1, discarded := 0, rejected := 0, session := true, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.offer,.complete,.rejectQueued,.rejectQueued,.producerGone,.stop,.producerGone,.complete,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 3, drained := 3, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-001522
#guard (locals [.offer,.offer,.offer,.stop,.offer,.offer,.producerGone] == ({ accepting := false, producers := 1, accepted := 3, drained := 0, discarded := 0, rejected := 2, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.offer,.stop,.offer,.offer,.producerGone,.stop,.producerGone,.complete,.complete,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 3, drained := 3, discarded := 0, rejected := 2, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-001649
#guard (locals [.offer,.offer,.complete,.producerGone,.stop,.offer,.stop] == ({ accepting := false, producers := 1, accepted := 2, drained := 1, discarded := 0, rejected := 1, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.complete,.producerGone,.stop,.offer,.stop,.stop,.producerGone,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 2, drained := 2, discarded := 0, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-001776
#guard (locals [.offer,.offer,.producerGone,.producerGone,.rejectQueued,.rejectQueued,.teardown] == ({ accepting := false, producers := 0, accepted := 2, drained := 0, discarded := 2, rejected := 0, session := false, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.producerGone,.producerGone,.rejectQueued,.rejectQueued,.teardown,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 2, drained := 0, discarded := 2, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-001903
#guard (locals [.offer,.complete,.complete,.stop,.offer,.offer,.finish] == ({ accepting := false, producers := 2, accepted := 1, drained := 1, discarded := 0, rejected := 2, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.complete,.complete,.stop,.offer,.offer,.finish,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 1, discarded := 0, rejected := 2, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-002030
#guard (locals [.offer,.rejectQueued,.producerGone,.producerGone,.rejectQueued,.teardown,.offer] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 0, session := false, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.offer,.rejectQueued,.producerGone,.producerGone,.rejectQueued,.teardown,.offer,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-002078
#guard (locals [.offer,.producerGone,.producerGone,.rejectQueued,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
#guard (locals [.offer,.producerGone,.producerGone,.rejectQueued,.stop,.teardown,.finish,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-002105
#guard (locals [.offer,.producerGone,.stop,.offer,.rejectQueued,.producerGone,.teardown] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 1, session := false, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.producerGone,.stop,.offer,.rejectQueued,.producerGone,.teardown,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-002157
#guard (locals [.complete,.complete,.complete,.complete,.stop,.offer,.complete] == ({ accepting := false, producers := 2, accepted := 0, drained := 0, discarded := 0, rejected := 1, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.complete,.complete,.complete,.complete,.stop,.offer,.complete,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-002284
#guard (locals [.stop,.offer,.offer,.offer,.offer,.offer,.rejectQueued] == ({ accepting := false, producers := 2, accepted := 0, drained := 0, discarded := 0, rejected := 5, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.stop,.offer,.offer,.offer,.offer,.offer,.rejectQueued,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 5, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-002411
#guard (locals [.offer,.offer,.offer,.offer,.complete,.complete,.rejectQueued,.producerGone] == ({ accepting := true, producers := 1, accepted := 4, drained := 2, discarded := 0, rejected := 0, session := true, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.offer,.offer,.complete,.complete,.rejectQueued,.producerGone,.stop,.producerGone,.complete,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 4, drained := 4, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-002537
#guard (locals [.offer,.offer,.offer,.offer,.producerGone,.producerGone,.stop,.producerGone] == ({ accepting := false, producers := 0, accepted := 4, drained := 0, discarded := 0, rejected := 0, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.offer,.offer,.producerGone,.producerGone,.stop,.producerGone,.stop,.complete,.complete,.complete,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 4, drained := 4, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-002664
#guard (locals [.offer,.offer,.offer,.complete,.rejectQueued,.rejectQueued,.stop,.stop] == ({ accepting := false, producers := 2, accepted := 3, drained := 1, discarded := 0, rejected := 0, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.offer,.complete,.rejectQueued,.rejectQueued,.stop,.stop,.stop,.producerGone,.producerGone,.complete,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 3, drained := 3, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-002791
#guard (locals [.offer,.offer,.offer,.rejectQueued,.rejectQueued,.stop,.rejectQueued,.teardown] == ({ accepting := false, producers := 2, accepted := 3, drained := 0, discarded := 1, rejected := 0, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.offer,.rejectQueued,.rejectQueued,.stop,.rejectQueued,.teardown,.stop,.producerGone,.producerGone,.complete,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 3, drained := 2, discarded := 1, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-002918
#guard (locals [.offer,.offer,.complete,.complete,.complete,.complete,.complete,.finish] == ({ accepting := true, producers := 2, accepted := 2, drained := 2, discarded := 0, rejected := 0, session := true, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.complete,.complete,.complete,.complete,.complete,.finish,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 2, drained := 2, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-003045
#guard (locals [.offer,.offer,.complete,.rejectQueued,.producerGone,.stop,.offer,.offer] == ({ accepting := false, producers := 1, accepted := 2, drained := 1, discarded := 0, rejected := 2, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.complete,.rejectQueued,.producerGone,.stop,.offer,.offer,.stop,.producerGone,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 2, drained := 2, discarded := 0, rejected := 2, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-003172
#guard (locals [.offer,.offer,.rejectQueued,.rejectQueued,.producerGone,.producerGone,.rejectQueued,.complete] == ({ accepting := false, producers := 0, accepted := 2, drained := 1, discarded := 1, rejected := 0, session := true, stopRequested := false, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.rejectQueued,.rejectQueued,.producerGone,.producerGone,.rejectQueued,.complete,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 2, drained := 1, discarded := 1, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-003299
#guard (locals [.offer,.offer,.producerGone,.stop,.offer,.offer,.offer,.rejectQueued] == ({ accepting := false, producers := 1, accepted := 2, drained := 0, discarded := 1, rejected := 3, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.offer,.producerGone,.stop,.offer,.offer,.offer,.rejectQueued,.stop,.producerGone,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 2, drained := 1, discarded := 1, rejected := 3, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-003426
#guard (locals [.offer,.complete,.complete,.producerGone,.producerGone,.stop,.teardown,.producerGone] == ({ accepting := false, producers := 0, accepted := 1, drained := 1, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.complete,.complete,.producerGone,.producerGone,.stop,.teardown,.producerGone,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 1, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-003552
#guard (locals [.offer,.rejectQueued,.rejectQueued,.rejectQueued,.producerGone,.stop,.offer,.producerGone] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 0, rejected := 1, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.offer,.rejectQueued,.rejectQueued,.rejectQueued,.producerGone,.stop,.offer,.producerGone,.stop,.complete,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 1, discarded := 0, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-003679
#guard (locals [.offer,.producerGone,.producerGone,.rejectQueued,.stop,.teardown,.finish,.stop] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
#guard (locals [.offer,.producerGone,.producerGone,.rejectQueued,.stop,.teardown,.finish,.stop,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-003716
#guard (locals [.offer,.producerGone,.stop,.offer,.rejectQueued,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
#guard (locals [.offer,.producerGone,.stop,.offer,.rejectQueued,.producerGone,.teardown,.finish,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 1, drained := 0, discarded := 1, rejected := 1, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-003806
#guard (locals [.complete,.complete,.complete,.producerGone,.producerGone,.stop,.teardown,.teardown] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.complete,.complete,.complete,.producerGone,.producerGone,.stop,.teardown,.teardown,.stop,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 0, session := false, stopRequested := true, stopped := true } : Local)) = true
-- local-003933
#guard (locals [.stop,.offer,.offer,.offer,.offer,.offer,.offer,.finish] == ({ accepting := false, producers := 2, accepted := 0, drained := 0, discarded := 0, rejected := 6, session := true, stopRequested := true, stopped := false } : Local)) = true
#guard (locals [.stop,.offer,.offer,.offer,.offer,.offer,.offer,.finish,.stop,.producerGone,.producerGone,.teardown,.finish] == ({ accepting := false, producers := 0, accepted := 0, drained := 0, discarded := 0, rejected := 6, session := false, stopRequested := true, stopped := true } : Local)) = true
end CleanRoom
