import Init

/- Independent ordinary concurrency contracts from owner decisions only.
   No Rust source imports. Sampled event order, typed receipt and identity
   premises are external runtime refinement obligations. -/
namespace RefreshReplacement

inductive OldStage where
  | waiting
  | ownedUnstarted
  | started
  deriving DecidableEq, Repr

inductive Admission where
  | keepRefresh
  | useChanged
  | retainStarted
  deriving DecidableEq, Repr

inductive Disposition where
  | keep
  | cancelPending
  | noRequestOnce
  deriving DecidableEq, Repr

structure Choice where
  admission : Admission
  old : Disposition
  deriving DecidableEq, Repr

/-- Independently eligible changed revision; due refresh is not a substitute
    for dirty coalescing, cadence or retry readiness. -/
def changedEligible (dirty coalesced cadence retryReady : Bool) : Bool :=
  dirty && coalesced && cadence && retryReady

/-- Only an existing not-started admission can be replaced. A received but
    unused permit has a distinct completion from dropped pending acquire. -/
def selectAtCut (stage : OldStage) (eligible : Bool) : Choice :=
  match stage with
  | .started => ⟨.retainStarted, .keep⟩
  | .waiting => if eligible then ⟨.useChanged, .cancelPending⟩ else ⟨.keepRefresh, .keep⟩
  | .ownedUnstarted => if eligible then ⟨.useChanged, .noRequestOnce⟩ else ⟨.keepRefresh, .keep⟩

/-- The caller consumes this disposition once for this exact old permit.
    Count is about this old identity, not a generic refund permission. -/
def oldNoRequestCount (choice : Choice) : Nat :=
  match choice.old with
  | .noRequestOnce => 1
  | _ => 0

/-- Maintenance metric is recorded only at actual new request entry when
    maintenance is due; a changed request can fulfill the same obligation. -/
def maintenanceMetric (due actuallyStarted : Bool) : Nat :=
  if due && actuallyStarted then 1 else 0

theorem not_coalesced_is_not_changed (dirty cadence retryReady : Bool) :
  changedEligible dirty false cadence retryReady = false := by cases dirty <;> rfl

theorem not_cadence_ready_is_not_changed (dirty coalesced retryReady : Bool) :
  changedEligible dirty coalesced false retryReady = false := by
  cases dirty <;> cases coalesced <;> rfl

theorem not_retry_ready_is_not_changed (dirty coalesced cadence : Bool) :
  changedEligible dirty coalesced cadence false = false := by
  cases dirty <;> cases coalesced <;> cases cadence <;> rfl

theorem waiting_before_changed_keeps_refresh : selectAtCut .waiting false = ⟨.keepRefresh, .keep⟩ := rfl

theorem owned_before_changed_keeps_refresh : selectAtCut .ownedUnstarted false = ⟨.keepRefresh, .keep⟩ := rfl

theorem eligible_waiting_reselects_changed : selectAtCut .waiting true = ⟨.useChanged, .cancelPending⟩ := rfl

theorem eligible_owned_reselects_changed : selectAtCut .ownedUnstarted true = ⟨.useChanged, .noRequestOnce⟩ := rfl

theorem old_pending_not_refunded : oldNoRequestCount (selectAtCut .waiting true) = 0 := rfl

theorem old_owned_exactly_one_refund : oldNoRequestCount (selectAtCut .ownedUnstarted true) = 1 := rfl

theorem already_started_not_replaced (eligible : Bool) : selectAtCut .started eligible = ⟨.retainStarted, .keep⟩ := rfl

theorem abandon_no_maintenance_metric (due : Bool) : maintenanceMetric due false = 0 := by cases due <;> rfl

theorem actual_due_request_one_metric : maintenanceMetric true true = 1 := rfl

theorem no_due_no_maintenance_metric (started : Bool) : maintenanceMetric false started = 0 := rfl

end RefreshReplacement

namespace TerminalObservation

inductive Cut where
  | before
  | equal
  | after
  | absent
  deriving DecidableEq, Repr

inductive Reply where
  | acknowledged
  | observedStoreError
  | unusable
  | absent
  deriving DecidableEq, Repr

inductive Outcome where
  | observedReply (reply : Reply)
  | originalRenewalError
  deriving DecidableEq, Repr

def permittedObservation : Cut → Bool
  | .before | .equal => true
  | .after | .absent => false

def usable : Reply → Bool
  | .acknowledged | .observedStoreError => true
  | .unusable | .absent => false

/-- Renewal failure closes new issuance. This gate observes only the
    exact pre-existing write, and only through the already admitted cutoff.
    An observed usable typed reply at the cutoff wins the observation tie.
    In particular observedStoreError models a returned Result::Err only;
    it does not prove rejection, rollback, or absence of external effect. -/
def observe (issued exactIdentity : Bool) (cut : Cut) (reply : Reply) : Outcome :=
  if issued && exactIdentity && permittedObservation cut && usable reply then
    .observedReply reply
  else .originalRenewalError

/-- The operation-local horizon belongs to the previously acknowledged
    valid admission. An invalid renewal offer cannot replace it. -/
def horizonAfterFailure (acknowledged _invalidOffer : Nat) : Nat := acknowledged

/-- Observation-only phase issues zero additional terminal writes. -/
def additionalWritesAfterRenewalFailure (_issued : Bool) : Nat := 0

theorem no_existing_no_reply (same : Bool) (cut : Cut) (reply : Reply) :
  observe false same cut reply = .originalRenewalError := rfl

theorem foreign_reply_not_adopted (issued : Bool) (cut : Cut) (reply : Reply) :
  observe issued false cut reply = .originalRenewalError := by cases issued <;> rfl

theorem exact_ack_at_cutoff_wins : observe true true .equal .acknowledged = .observedReply .acknowledged := rfl

theorem exact_store_error_at_cutoff_wins : observe true true .equal .observedStoreError = .observedReply .observedStoreError := rfl

theorem exact_ack_before_cutoff_wins : observe true true .before .acknowledged = .observedReply .acknowledged := rfl

theorem late_reply_does_not_replace_error (reply : Reply) :
  observe true true .after reply = .originalRenewalError := rfl

theorem missing_reply_does_not_replace_error (reply : Reply) :
  observe true true .absent reply = .originalRenewalError := rfl

theorem unusable_reply_not_adopted (cut : Cut) :
  observe true true cut .unusable = .originalRenewalError := by cases cut <;> rfl

theorem original_horizon_preserved (acknowledged invalidOffer : Nat) :
  horizonAfterFailure acknowledged invalidOffer = acknowledged := rfl

theorem observe_does_not_reissue (issued : Bool) :
  additionalWritesAfterRenewalFailure issued = 0 := rfl

end TerminalObservation

#print axioms RefreshReplacement.not_coalesced_is_not_changed
#print axioms RefreshReplacement.not_cadence_ready_is_not_changed
#print axioms RefreshReplacement.not_retry_ready_is_not_changed
#print axioms RefreshReplacement.waiting_before_changed_keeps_refresh
#print axioms RefreshReplacement.owned_before_changed_keeps_refresh
#print axioms RefreshReplacement.eligible_waiting_reselects_changed
#print axioms RefreshReplacement.eligible_owned_reselects_changed
#print axioms RefreshReplacement.old_pending_not_refunded
#print axioms RefreshReplacement.old_owned_exactly_one_refund
#print axioms RefreshReplacement.already_started_not_replaced
#print axioms RefreshReplacement.abandon_no_maintenance_metric
#print axioms RefreshReplacement.actual_due_request_one_metric
#print axioms RefreshReplacement.no_due_no_maintenance_metric
#print axioms TerminalObservation.no_existing_no_reply
#print axioms TerminalObservation.foreign_reply_not_adopted
#print axioms TerminalObservation.exact_ack_at_cutoff_wins
#print axioms TerminalObservation.exact_store_error_at_cutoff_wins
#print axioms TerminalObservation.exact_ack_before_cutoff_wins
#print axioms TerminalObservation.late_reply_does_not_replace_error
#print axioms TerminalObservation.missing_reply_does_not_replace_error
#print axioms TerminalObservation.unusable_reply_not_adopted
#print axioms TerminalObservation.original_horizon_preserved
#print axioms TerminalObservation.observe_does_not_reissue
