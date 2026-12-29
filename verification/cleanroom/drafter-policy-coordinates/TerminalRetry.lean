import Std
namespace TerminalRetry

inductive Op
  | commit | finish
  deriving DecidableEq, BEq, Repr
inductive Scope
  | global | chat
  deriving DecidableEq, BEq, Repr
inductive ErrorClass
  | retryAfter (scope : Scope) (delay : Nat)
  | transient (retrySafe : Bool)
  | invalidPayload | permanent | ambiguous
  deriving DecidableEq, BEq, Repr
inductive Certainty
  | notAttempted | rejected | unknown
  deriving DecidableEq, BEq, Repr
inductive Owner
  | matchingSchedulerReceipt | workerLocal
  deriving DecidableEq, BEq, Repr
structure Feedback where
  owner : Owner
  scope : Scope
  delay : Nat
  deriving DecidableEq, BEq, Repr
structure Decision where
  retry : Bool
  feedback : Option Feedback
  deriving DecidableEq, BEq, Repr

def classAllows : ErrorClass → Bool
  | .retryAfter _ _ => true
  | .transient b => b
  | _ => false

def knownNotApplied : Certainty → Bool
  | .notAttempted | .rejected => true
  | .unknown => false

/-- Conservative terminal contract. Positive retry requires all independent
permissions, including availability under the original operation deadline.
The abstract fitsDeadline is external evidence, not a fresh timer. -/
def authorize (c : ErrorClass) (d : Certainty) (budget : Nat) (fitsDeadline : Bool) : Bool :=
  classAllows c && knownNotApplied d && decide (0 < budget) && fitsDeadline

/-- Rate-limit feedback is independent of permission to repeat delivery.
Matching means actual operation-local completion receipt, not capability. -/
def signal : ErrorClass → Bool → Option Feedback
  | .retryAfter scope delay, matched =>
    some ⟨if matched then .matchingSchedulerReceipt else .workerLocal,scope,delay⟩
  | _, _ => none

def decideTerminal (_op : Op) (c : ErrorClass) (d : Certainty)
    (budget : Nat) (fitsDeadline matched : Bool) : Decision :=
  ⟨authorize c d budget fitsDeadline,signal c matched⟩

theorem unknownNeverRepeats (op : Op) (c : ErrorClass) (budget : Nat)
    (fitsDeadline matched : Bool) :
    (decideTerminal op c .unknown budget fitsDeadline matched).retry = false := by
  simp [decideTerminal,authorize,knownNotApplied]

theorem authorizationExact (c : ErrorClass) (d : Certainty) (budget : Nat) (fits : Bool) :
    authorize c d budget fits = true ↔
    classAllows c = true ∧ knownNotApplied d = true ∧ 0 < budget ∧ fits = true := by
  simp [authorize, and_assoc]

theorem authorizedCannotBeUnknown (c : ErrorClass) (d : Certainty) (budget : Nat) (fits : Bool)
    (h : authorize c d budget fits = true) : d ≠ .unknown := by
  intro he; subst d
  simp [authorize,knownNotApplied] at h

theorem noBudgetNoRepeat (op : Op) (c : ErrorClass) (d : Certainty) (fits matched : Bool) :
    (decideTerminal op c d 0 fits matched).retry = false := by simp [decideTerminal,authorize]

theorem deadlineNoRepeat (op : Op) (c : ErrorClass) (d : Certainty) (budget : Nat) (matched : Bool) :
    (decideTerminal op c d budget false matched).retry = false := by simp [decideTerminal,authorize]

theorem unsafeClassNoRepeat (op : Op) (c : ErrorClass) (d : Certainty) (budget : Nat)
    (fits matched : Bool) (hc : classAllows c = false) :
    (decideTerminal op c d budget fits matched).retry = false := by
  simp [decideTerminal,authorize,hc]

theorem retryAfterKnownCanRepeat (scope : Scope) (delay budget : Nat) (d : Certainty)
    (hd : d = .notAttempted ∨ d = .rejected) (hbudget : 0 < budget) :
    authorize (.retryAfter scope delay) d budget true = true := by
  rcases hd with rfl | rfl <;> simp [authorize,classAllows,knownNotApplied,hbudget]

theorem retryAfterFeedbackIndependent (op : Op) (scope : Scope) (delay budget : Nat)
    (d : Certainty) (fits matched : Bool) :
    (decideTerminal op (.retryAfter scope delay) d budget fits matched).feedback =
      some ⟨if matched then .matchingSchedulerReceipt else .workerLocal,scope,delay⟩ := rfl

theorem unknownRetryAfterStillFeedback (op : Op) (scope : Scope) (delay budget : Nat)
    (fits matched : Bool) :
    (decideTerminal op (.retryAfter scope delay) .unknown budget fits matched) =
      ⟨false,some ⟨if matched then .matchingSchedulerReceipt else .workerLocal,scope,delay⟩⟩ := by
  simp [decideTerminal,authorize,knownNotApplied,signal]

theorem ownershipExactlyOne (scope : Scope) (delay : Nat) (matched : Bool) :
    signal (.retryAfter scope delay) matched =
      (if matched then some ⟨.matchingSchedulerReceipt,scope,delay⟩
       else some ⟨.workerLocal,scope,delay⟩) := by cases matched <;> rfl

theorem nonRetryAfterNoFeedback (c : ErrorClass) (matched : Bool)
    (h : ∀ scope delay, c ≠ .retryAfter scope delay) : signal c matched = none := by
  cases c <;> simp_all [signal]

theorem commitFinishSameAuthorization (c : ErrorClass) (d : Certainty) (b : Nat) (fits matched : Bool) :
    decideTerminal .commit c d b fits matched = decideTerminal .finish c d b fits matched := rfl

structure State where
  op : Op
  remaining : Nat
  allocatedAttempts : Nat := 1
  terminal : Bool := false
  deriving DecidableEq, BEq, Repr

/-- Local allocation of the next retry slot is not actual backend start.
Each response here is associated with one externally supplied actual attempt;
a later response on a terminal local state cannot manufacture feedback. -/
def respond (s : State) (c : ErrorClass) (d : Certainty) (fits matched : Bool) :
    State × Option Decision :=
  if s.terminal then (s,none) else
  let out := decideTerminal s.op c d s.remaining fits matched
  if out.retry then
    ({s with remaining := s.remaining-1, allocatedAttempts := s.allocatedAttempts+1},some out)
  else ({s with terminal := true},some out)

theorem terminalAbsorbing (s : State) (c : ErrorClass) (d : Certainty) (fits matched : Bool)
    (h : s.terminal = true) : respond s c d fits matched = (s,none) := by simp [respond,h]

theorem respondingConservesBudget (s : State) (c : ErrorClass) (d : Certainty) (fits matched : Bool) :
    (respond s c d fits matched).1.allocatedAttempts + (respond s c d fits matched).1.remaining =
    s.allocatedAttempts + s.remaining := by
  by_cases ht : s.terminal = true
  · simp [respond,ht]
  · by_cases hr : authorize c d s.remaining fits = true
    · have hp := (authorizationExact c d s.remaining fits).mp hr
      simp [respond,ht,decideTerminal,hr]
      omega
    · simp [respond,ht,decideTerminal,hr]

theorem unknownStopsActive (s : State) (c : ErrorClass) (fits matched : Bool) (h : s.terminal = false) :
    (respond s c .unknown fits matched).1.terminal = true ∧
    (respond s c .unknown fits matched).1.allocatedAttempts = s.allocatedAttempts := by
  simp [respond,h,decideTerminal,authorize,knownNotApplied]

structure Input where
  c : ErrorClass
  d : Certainty
  fits : Bool
  matched : Bool

def replay : State → List Input → State
  | s, [] => s
  | s, i::is => replay (respond s i.c i.d i.fits i.matched).1 is

theorem arbitraryFiniteHistoryBudget (s : State) (is : List Input) :
    (replay s is).allocatedAttempts + (replay s is).remaining = s.allocatedAttempts+s.remaining := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [replay,ih]
    exact respondingConservesBudget s i.c i.d i.fits i.matched

theorem arbitraryFiniteHistoryStopped (s : State) (is : List Input) (h : s.terminal = true) :
    replay s is = s := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp [replay,terminalAbsorbing s i.c i.d i.fits i.matched h,ih s h]

#print axioms unknownNeverRepeats
#print axioms authorizationExact
#print axioms authorizedCannotBeUnknown
#print axioms noBudgetNoRepeat
#print axioms deadlineNoRepeat
#print axioms unsafeClassNoRepeat
#print axioms retryAfterKnownCanRepeat
#print axioms retryAfterFeedbackIndependent
#print axioms unknownRetryAfterStillFeedback
#print axioms ownershipExactlyOne
#print axioms nonRetryAfterNoFeedback
#print axioms commitFinishSameAuthorization
#print axioms terminalAbsorbing
#print axioms respondingConservesBudget
#print axioms unknownStopsActive
#print axioms arbitraryFiniteHistoryBudget
#print axioms arbitraryFiniteHistoryStopped
end TerminalRetry
