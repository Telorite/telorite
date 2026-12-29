/- Independent bounded cleanup deadline policy. No implementation import.
   Admission time and actual callback invocation time are distinct samples.
   These lemmas model a serial typed context and an observational cutoff,
   not a proof of Tokio scheduling or the Rust implementation. -/
namespace CleanupDeadline

inductive Cut where
  | before
  | equal
  | after
  deriving DecidableEq, Repr

def expired : Cut → Bool
  | .before => false
  | .equal | .after => true

inductive Admission where
  | pending
  | transfer
  | deadlineNoPermit
  | deadlineRefund
  deriving DecidableEq, Repr

def observeAdmission (sample : Cut) (ownedPermit : Bool) : Admission :=
  if expired sample then
    if ownedPermit then .deadlineRefund else .deadlineNoPermit
  else if ownedPermit then .transfer else .pending

inductive Invoke where
  | start
  | noPermit
  | deadlineRefund
  deriving DecidableEq, Repr

def observeInvocation (sample : Cut) (ownedPermit : Bool) : Invoke :=
  if !ownedPermit then .noPermit
  else if expired sample then .deadlineRefund else .start

inductive Phase where
  | waiting
  | heldUnstarted
  | startedUnresolved
  | settledKnown
  | settledUnknown
  deriving DecidableEq, Repr

inductive PermitOutcome where
  | none
  | noRequest
  | retain
  | settled
  deriving DecidableEq, Repr

inductive TimeoutKind where
  | localDeadline
  | ambiguousUnknown
  deriving DecidableEq, Repr

structure DeadlineObservation where
  permit : PermitOutcome
  kind : TimeoutKind
  deriving DecidableEq, Repr

def expiresWith (priorUnknown : Bool) (phase : Phase) : DeadlineObservation :=
  let permit := match phase with
    | .waiting => .none
    | .heldUnstarted => .noRequest
    | .startedUnresolved => .retain
    | .settledKnown | .settledUnknown => .settled
  let unknown := priorUnknown || (match phase with
    | .startedUnresolved | .settledUnknown => true
    | _ => false)
  ⟨permit, if unknown then .ambiguousUnknown else .localDeadline⟩

/-- Cleanup cannot change the prior terminal delivery result. -/
def attachCleanup {α : Type} (primary : α) (observation : DeadlineObservation) : α × DeadlineObservation :=
  (primary, observation)

theorem tie_admission_refund : observeAdmission .equal true = .deadlineRefund := rfl

theorem late_admission_refund : observeAdmission .after true = .deadlineRefund := rfl

theorem tie_admission_no_permit : observeAdmission .equal false = .deadlineNoPermit := rfl

theorem before_admission_transfers : observeAdmission .before true = .transfer := rfl

theorem before_admission_pending : observeAdmission .before false = .pending := rfl

theorem tie_invocation_refund : observeInvocation .equal true = .deadlineRefund := rfl

theorem late_invocation_refund : observeInvocation .after true = .deadlineRefund := rfl

theorem before_invocation_starts : observeInvocation .before true = .start := rfl

theorem invocation_requires_permit (sample : Cut) : observeInvocation sample false = .noPermit := by
  cases sample <;> rfl

theorem waiting_timeout_no_charge : expiresWith false .waiting = ⟨.none, .localDeadline⟩ := rfl

theorem held_timeout_no_request : expiresWith false .heldUnstarted = ⟨.noRequest, .localDeadline⟩ := rfl

theorem started_timeout_retains_uncertainty : expiresWith false .startedUnresolved = ⟨.retain, .ambiguousUnknown⟩ := rfl

theorem settled_known_local_deadline : expiresWith false .settledKnown = ⟨.settled, .localDeadline⟩ := rfl

theorem prior_unknown_survives_local_refusal : expiresWith true .heldUnstarted = ⟨.noRequest, .ambiguousUnknown⟩ := rfl

theorem prior_unknown_survives_later_known : expiresWith true .settledKnown = ⟨.settled, .ambiguousUnknown⟩ := rfl

theorem actual_unknown_stays_unknown : expiresWith false .settledUnknown = ⟨.settled, .ambiguousUnknown⟩ := rfl

theorem prior_primary_unchanged {α : Type} (primary : α) (history : Bool) (phase : Phase) :
  (attachCleanup primary (expiresWith history phase)).1 = primary := rfl

end CleanupDeadline

#print axioms CleanupDeadline.tie_admission_refund
#print axioms CleanupDeadline.late_admission_refund
#print axioms CleanupDeadline.tie_admission_no_permit
#print axioms CleanupDeadline.before_admission_transfers
#print axioms CleanupDeadline.before_admission_pending
#print axioms CleanupDeadline.tie_invocation_refund
#print axioms CleanupDeadline.late_invocation_refund
#print axioms CleanupDeadline.before_invocation_starts
#print axioms CleanupDeadline.invocation_requires_permit
#print axioms CleanupDeadline.waiting_timeout_no_charge
#print axioms CleanupDeadline.held_timeout_no_request
#print axioms CleanupDeadline.started_timeout_retains_uncertainty
#print axioms CleanupDeadline.settled_known_local_deadline
#print axioms CleanupDeadline.prior_unknown_survives_local_refusal
#print axioms CleanupDeadline.prior_unknown_survives_later_known
#print axioms CleanupDeadline.actual_unknown_stays_unknown
#print axioms CleanupDeadline.prior_primary_unchanged
