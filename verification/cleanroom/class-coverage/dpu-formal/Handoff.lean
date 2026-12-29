import Std
namespace Handoff

inductive Phase
  | waiting | granted | transferred | fallback | started | backoff | terminal
  deriving DecidableEq, BEq, Repr
inductive Class
  | a | b
  deriving DecidableEq, BEq, Repr
inductive Op
  | preview | refresh | commit | finish | abort | cleanup
  deriving DecidableEq, BEq, Repr
inductive PreError
  | refused | expired
  deriving DecidableEq, BEq, Repr
inductive Outcome
  | none | preRequest (reason : PreError) (deadline : Nat)
  | succeeded | rejected | uncertain | retryAfter
  deriving DecidableEq, BEq, Repr

structure State where
  phase : Phase
  op : Op
  schedulerAware : Bool
  native : Bool
  chosenId : Option Nat
  draftId : Nat
  generation : Nat
  requested : Class
  permit : Option Class
  deadline : Nat
  now : Nat
  attempt : Nat
  retryAt : Nat
  grants : Nat
  completed : Nat
  backendStarted : Nat
  outcome : Outcome
  deriving DecidableEq, BEq, Repr

def held : Phase → Bool
  | .granted | .transferred | .fallback | .started => true
  | _ => false

def started : Phase → Bool
  | .started => true
  | _ => false

def bit (b : Bool) : Nat := if b then 1 else 0
def beforeStart (s : State) : Prop := s.phase = .granted ∨ s.phase = .transferred ∨ s.phase = .fallback

def Inv (s : State) : Prop :=
  s.grants = s.completed + bit (held s.phase) ∧
  s.permit.isSome = held s.phase ∧
  s.backendStarted ≤ s.completed + bit (started s.phase)

inductive Event
  | reclassify (c : Class) | grant | transfer | returnFallback | start
  | handoffRejected (r : PreError) | success | reject | uncertain | retry
  | wake (deadline : Nat) | tick (now : Nat)
  deriving DecidableEq, BEq, Repr

/-- External evidence is explicit: matching requested class at grant/transfer/
start, actual request start, confirmed feedback. This relation does not assume
that transfer alone invokes a request, or that class assignment is immutable
between attempts. A new attempt deadline is explicit, never reset by handoff. -/
inductive Step : State → Event → State → Prop where
  | reclassify (s : State) (c : Class)
      (canChange : s.phase = .waiting ∨ beforeStart s ∨ s.phase = .backoff) :
      Step s (.reclassify c) {s with requested := c}
  | grant (s : State) (h : s.phase = .waiting) :
      Step s .grant {s with phase := .granted, permit := some s.requested, grants := s.grants+1}
  | transfer (s : State) (h : s.phase = .granted) (aware : s.schedulerAware = true)
      (matchClass : s.permit = some s.requested) (timely : s.now < s.deadline) :
      Step s .transfer {s with phase := .transferred}
  | returnFallback (s : State) (h : s.phase = .granted ∨ s.phase = .transferred)
      (aware : s.schedulerAware = true) (ordinary : s.op ≠ .cleanup) :
      Step s .returnFallback {s with phase := .fallback}
  | start (s : State)
      (h : ((s.phase = .transferred ∨ s.phase = .fallback) ∧ s.schedulerAware = true) ∨
           (s.phase = .granted ∧ s.schedulerAware = false))
      (matchClass : s.permit = some s.requested) (timely : s.now < s.deadline) :
      Step s .start {s with phase := .started, backendStarted := s.backendStarted+1}
  | handoffRejected (s : State) (r : PreError) (h : beforeStart s)
      (aware : s.schedulerAware = true) (contextOnlyOrExpiry : s.op = .cleanup ∨ r = .expired)
      (cause : r = .expired → s.deadline ≤ s.now) :
      Step s (.handoffRejected r)
        {s with phase := .terminal, permit := none, completed := s.completed+1,
                outcome := .preRequest r s.deadline}
  | success (s : State) (h : s.phase = .started) :
      Step s .success
        {s with phase := .terminal, permit := none, completed := s.completed+1,
                outcome := .succeeded,
                generation := if s.native && decide (s.op = .commit) then s.generation+1 else s.generation,
                draftId := if s.native && decide (s.op = .commit) then s.chosenId.getD (s.draftId+1) else s.draftId}
  | reject (s : State) (h : s.phase = .started) :
      Step s .reject {s with phase := .terminal, permit := none, completed := s.completed+1, outcome := .rejected}
  | uncertain (s : State) (h : s.phase = .started) :
      Step s .uncertain {s with phase := .terminal, permit := none, completed := s.completed+1, outcome := .uncertain}
  | retry (s : State) (h : s.phase = .started) :
      Step s .retry {s with phase := .backoff, permit := none, completed := s.completed+1, retryAt := s.now+1, outcome := .retryAfter}
  | wake (s : State) (deadline : Nat) (h : s.phase = .backoff)
      (elapsed : s.retryAt ≤ s.now) (future : s.now < deadline) :
      Step s (.wake deadline) {s with phase := .waiting, deadline := deadline, attempt := s.attempt+1}
  | tick (s : State) (n : Nat) (h : s.now ≤ n) :
      Step s (.tick n) {s with now := n}

theorem preserves {s t : State} {e : Event} (h : Step s e t) (hi : Inv s) : Inv t := by
  cases h with
  | reclassify => exact hi
  | grant hp =>
    simp [Inv,held,started,bit,hp] at *
    omega
  | transfer hp _ _ _ =>
    simp [Inv,held,started,bit,hp] at *
    omega
  | returnFallback hp _ _ =>
    rcases hp with hp | hp <;> simp [Inv,held,started,bit,hp] at * <;> omega
  | start hp _ _ =>
    rcases hp with ⟨hp,_⟩ | ⟨hp,_⟩
    · rcases hp with hp | hp <;> simp [Inv,held,started,bit,hp] at * <;> omega
    · simp [Inv,held,started,bit,hp] at *; omega
  | handoffRejected _ hp _ _ _ =>
    rcases hp with hp | hp | hp <;> simp [Inv,held,started,bit,hp] at * <;> omega
  | success hp =>
    simp [Inv,held,started,bit,hp] at *
    omega
  | reject hp =>
    simp [Inv,held,started,bit,hp] at *
    omega
  | uncertain hp =>
    simp [Inv,held,started,bit,hp] at *
    omega
  | retry hp =>
    simp [Inv,held,started,bit,hp] at *
    omega
  | wake _ hp _ _ =>
    simpa [Inv,held,started,bit,hp] using hi
  | tick => exact hi

theorem grantUsesCurrentClass {s t : State} (h : Step s .grant t) :
    t.permit = some s.requested ∧ t.deadline = s.deadline ∧ t.backendStarted = s.backendStarted := by cases h; simp

theorem transferNotStart {s t : State} (h : Step s .transfer t) :
    t.phase = .transferred ∧ t.backendStarted = s.backendStarted ∧
    t.deadline = s.deadline ∧ t.permit = s.permit := by cases h; simp

theorem schedulerStartRequiresTransferOrFallback {s t : State} (h : Step s .start t)
    (aware : s.schedulerAware = true) :
    (s.phase = .transferred ∨ s.phase = .fallback) ∧ s.permit = some s.requested ∧
    s.now < s.deadline ∧ t.backendStarted = s.backendStarted+1 := by cases h; simp_all

theorem ordinaryFallbackRetainsPermit {s t : State} (h : Step s .returnFallback t) :
    t.phase = .fallback ∧ t.permit = s.permit ∧ t.deadline = s.deadline ∧
    t.completed = s.completed ∧ t.backendStarted = s.backendStarted := by cases h; simp

theorem refusalOfOrdinaryCannotRefund {s t : State}
    (ordinary : s.op ≠ .cleanup) : ¬ Step s (.handoffRejected .refused) t := by
  intro h; cases h; simp_all

theorem handoffRejectedExact {s t : State} {r : PreError} (h : Step s (.handoffRejected r) t) :
    beforeStart s ∧ t.backendStarted = s.backendStarted ∧
    t.completed = s.completed+1 ∧ t.permit = none ∧
    t.deadline = s.deadline ∧ t.outcome = .preRequest r s.deadline := by cases h; simp_all

theorem expiredHandoffRequiresDeadline {s t : State} (h : Step s (.handoffRejected .expired) t) :
    s.deadline ≤ s.now := by cases h; simp_all

theorem deadlineOnlyExplicitWake {s t : State} {e : Event} (h : Step s e t)
    (changed : s.deadline ≠ t.deadline) : ∃ deadline, e = .wake deadline ∧ t.deadline = deadline := by
  cases h <;> simp_all

theorem wakeRetainsCurrentRequested {s t : State} {d : Nat} (h : Step s (.wake d) t) :
    t.requested = s.requested ∧ t.attempt = s.attempt+1 ∧ t.deadline = d := by cases h; simp

theorem retryNextGrantUsesReclassified {s t u v : State} {c : Class} {d : Nat}
    (h1 : Step s (.reclassify c) t) (h2 : Step t (.wake d) u) (h3 : Step u .grant v) :
    v.permit = some c := by cases h1; cases h2; cases h3; rfl

theorem nativeSuccessRotates {s t : State} (h : Step s .success t)
    (native : s.native = true) (commit : s.op = .commit) :
    t.generation = s.generation+1 ∧ t.draftId = s.chosenId.getD (s.draftId+1) := by
  cases h
  simp [native,commit]

theorem callerIdNotGeneration {s t : State} {id : Nat} (h : Step s .success t)
    (native : s.native = true) (commit : s.op = .commit) (chosen : s.chosenId = some id) :
    t.generation = s.generation+1 ∧ t.draftId = id := by
  have hn := nativeSuccessRotates h native commit
  simpa [chosen] using hn

theorem rejectionKeepsGeneration {s t : State} (h : Step s .reject t) :
    t.generation = s.generation ∧ t.draftId = s.draftId := by cases h; simp

theorem uncertainKeepsGeneration {s t : State} (h : Step s .uncertain t) :
    t.generation = s.generation ∧ t.draftId = s.draftId := by cases h; simp

theorem generationOnlyConfirmedNativeCommit {s t : State} {e : Event} (h : Step s e t)
    (different : s.generation ≠ t.generation) :
    e = .success ∧ s.native = true ∧ s.op = .commit := by
  cases h <;> simp_all

inductive History : State → State → Prop
  | empty (s : State) : History s s
  | next {s t u : State} {e : Event} : History s t → Step t e u → History s u

theorem historyPreserves {s t : State} (h : History s t) (hi : Inv s) : Inv t := by
  induction h with
  | empty => exact hi
  | next _ step ih => exact preserves step ih

#print axioms preserves
#print axioms grantUsesCurrentClass
#print axioms transferNotStart
#print axioms schedulerStartRequiresTransferOrFallback
#print axioms ordinaryFallbackRetainsPermit
#print axioms refusalOfOrdinaryCannotRefund
#print axioms handoffRejectedExact
#print axioms expiredHandoffRequiresDeadline
#print axioms deadlineOnlyExplicitWake
#print axioms wakeRetainsCurrentRequested
#print axioms retryNextGrantUsesReclassified
#print axioms nativeSuccessRotates
#print axioms callerIdNotGeneration
#print axioms rejectionKeepsGeneration
#print axioms uncertainKeepsGeneration
#print axioms generationOnlyConfirmedNativeCommit
#print axioms historyPreserves
end Handoff
