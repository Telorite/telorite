import Spec.AxiomAudit

namespace Teloxide.DrafterConfirmation

/-- A known matching payload permits skipping duplicate preview delivery.
Only a matching payload with a retained response permits a full output. -/
def route (matching retained : Bool) : Nat :=
  match matching, retained with
  | false, _ => 0
  | true, false => 1
  | true, true => 2

@[utf16_audit]
theorem unknown_never_reused (retained : Bool) : route false retained = 0 := by
  cases retained <;> rfl

@[utf16_audit]
theorem payload_only_no_output : route true false = 1 := rfl

@[utf16_audit]
theorem matching_response_reusable : route true true = 2 := rfl

/-- A mutation may recover previous payload eligibility only after a
known non-attempt or definite rejection, not an ambiguous outcome.
A full output additionally requires a matching retained receipt. -/
def restoreOnRejection (rejected retained : Bool) : Bool :=
  match rejected with
  | false => false
  | true => retained

@[utf16_audit]
theorem no_restore_on_unknown (retained : Bool) :
    restoreOnRejection false retained = false := rfl

@[utf16_audit]
theorem no_restore_without_receipt (rejected : Bool) :
    restoreOnRejection rejected false = false := by cases rejected <;> rfl

@[utf16_audit]
theorem matching_receipt_survives_rejection :
    restoreOnRejection true true = true := rfl

/-- A confirmed deletion clears the local target and receipt. A definite
refusal which preserves target identity may restore a prior receipt. All
other completed delete outcomes forget the receipt without inventing a send.
The pending/cancellation boundary is specified by the independent abort model. -/
def abortDeleteCode (acknowledged refused retained : Bool) : Nat :=
  match acknowledged, refused, retained with
  | true, _, _ => 0
  | false, true, true => 1
  | false, _, _ => 2

@[utf16_audit]
theorem abort_delete_ack_clears (refused retained : Bool) :
    abortDeleteCode true refused retained = 0 := by
  cases refused <;> cases retained <;> rfl

@[utf16_audit]
theorem abort_delete_refusal_restores :
    abortDeleteCode false true true = 1 := rfl

@[utf16_audit]
theorem abort_delete_unknown_forgets (retained : Bool) :
    abortDeleteCode false false retained = 2 := by cases retained <;> rfl

@[utf16_audit]
theorem abort_delete_no_prior_receipt (refused : Bool) :
    abortDeleteCode false refused false = 2 := by cases refused <;> rfl

/-- Payload equality is not evidence that an external preview's lifetime
was extended. Mandatory refresh therefore excludes a local skip. -/
def mayCheckLocalPreviewNoop (scheduling refresh : Bool) : Bool :=
  if refresh then false else scheduling

@[utf16_audit]
theorem mandatory_refresh_never_skipped (scheduling : Bool) :
    mayCheckLocalPreviewNoop scheduling true = false := rfl

@[utf16_audit]
theorem ordinary_skip_preserves_scheduler_opt_in (scheduling : Bool) :
    mayCheckLocalPreviewNoop scheduling false = scheduling := rfl

/-- 0 = no repeat due to uncertainty, 1 = known no effect but exhausted,
2 = known no effect with budget remaining. Rate-limit feedback belongs to
the separate permit/accounting contract, not this authorization. -/
def rateLimitRetryCode (definiteNoEffect exhausted : Bool) : Nat :=
  match definiteNoEffect, exhausted with
  | false, _ => 0
  | true, true => 1
  | true, false => 2

@[utf16_audit]
theorem unknown_rate_limit_never_retries (exhausted : Bool) :
    rateLimitRetryCode false exhausted = 0 := by cases exhausted <;> rfl

@[utf16_audit]
theorem definite_rate_limit_budget_exhausted :
    rateLimitRetryCode true true = 1 := rfl

@[utf16_audit]
theorem definite_rate_limit_with_budget_retries :
    rateLimitRetryCode true false = 2 := rfl

/-- 0 = retired epoch, 1 = same epoch waiting, 2 = same epoch
confirmed. Numeric delivery evidence cannot authorize a different epoch. -/
def flushScopeCode (sameSegment targetDelivered : Bool) : Nat :=
  match sameSegment, targetDelivered with
  | false, _ => 0
  | true, false => 1
  | true, true => 2

@[utf16_audit]
theorem retired_flush_never_confirms (targetDelivered : Bool) :
    flushScopeCode false targetDelivered = 0 := by cases targetDelivered <;> rfl

@[utf16_audit]
theorem same_segment_unconfirmed_flush_waits :
    flushScopeCode true false = 1 := rfl

@[utf16_audit]
theorem same_segment_confirmed_flush_completes :
    flushScopeCode true true = 2 := rfl

/-- A local enclosing cutoff must itself be observed. Prior possible
effects (including acknowledged subrequests) dominate prior rejections. -/
def terminalCutoffCode (observed possibleEffect rejected : Bool) : Nat :=
  match observed, possibleEffect, rejected with
  | false, _, _ => 0
  | true, true, _ => 1
  | true, false, true => 2
  | true, false, false => 3

@[utf16_audit]
theorem unobserved_cutoff_does_not_infer_certainty (effect rejected : Bool) :
    terminalCutoffCode false effect rejected = 0 := by
  cases effect <;> cases rejected <;> rfl

@[utf16_audit]
theorem possible_effect_dominates_rejection (rejected : Bool) :
    terminalCutoffCode true true rejected = 1 := by cases rejected <;> rfl

@[utf16_audit]
theorem cutoff_retains_definite_rejection :
    terminalCutoffCode true false true = 2 := rfl

@[utf16_audit]
theorem observed_empty_history_means_non_attempt :
    terminalCutoffCode true false false = 3 := rfl

end Teloxide.DrafterConfirmation
