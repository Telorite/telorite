import Spec.DrafterConfirmation
import LeanRustGen.Obligation.teloxide_utf16_verification

open Aeneas Aeneas.Std Result

namespace teloxide_utf16_verification

unseal Result in
@[utf16_audit]
theorem model_drafter_confirmation.proof.refines :
    model_drafter_confirmation.obligation.refines := by
  intro matching retained
  cases matching <;> cases retained <;>
    simp [model_drafter_confirmation, drafter_confirmation_policy.classify_confirmation,
      drafter_confirmation_spec.routeCode, Teloxide.DrafterConfirmation.route,
      Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_drafter_restore_on_rejection.proof.refines :
    model_drafter_restore_on_rejection.obligation.refines := by
  intro rejected retained
  cases rejected <;> cases retained <;>
    simp [model_drafter_restore_on_rejection, drafter_confirmation_policy.restore_after_rejection,
      drafter_confirmation_spec.restoreOnRejection, Teloxide.DrafterConfirmation.restoreOnRejection,
      Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_drafter_abort_delete.proof.refines :
    model_drafter_abort_delete.obligation.refines := by
  intro acknowledged refused retained
  cases acknowledged <;> cases refused <;> cases retained <;>
    simp [model_drafter_abort_delete, drafter_confirmation_policy.classify_abort_delete,
      drafter_confirmation_policy.restore_after_rejection,
      drafter_confirmation_spec.abortDeleteCode, Teloxide.DrafterConfirmation.abortDeleteCode,
      Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_drafter_refresh_noop.proof.refines :
    model_drafter_refresh_noop.obligation.refines := by
  intro scheduling refresh
  cases scheduling <;> cases refresh <;>
    simp [model_drafter_refresh_noop, drafter_confirmation_policy.may_check_local_preview_noop,
      drafter_confirmation_spec.mayCheckLocalPreviewNoop,
      Teloxide.DrafterConfirmation.mayCheckLocalPreviewNoop, Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_drafter_rate_limit_retry.proof.refines :
    model_drafter_rate_limit_retry.obligation.refines := by
  intro definite_no_effect exhausted
  cases definite_no_effect <;> cases exhausted <;>
    simp [model_drafter_rate_limit_retry, drafter_confirmation_policy.classify_rate_limit_retry,
      drafter_confirmation_spec.rateLimitRetryCode,
      Teloxide.DrafterConfirmation.rateLimitRetryCode, Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_drafter_flush_scope.proof.refines :
    model_drafter_flush_scope.obligation.refines := by
  intro same_segment target_delivered
  cases same_segment <;> cases target_delivered <;>
    simp [model_drafter_flush_scope, drafter_confirmation_policy.classify_flush_scope,
      drafter_confirmation_spec.flushScopeCode, Teloxide.DrafterConfirmation.flushScopeCode,
      Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_drafter_terminal_cutoff.proof.refines :
    model_drafter_terminal_cutoff.obligation.refines := by
  intro observed possible_effect rejected
  cases observed <;> cases possible_effect <;> cases rejected <;>
    simp [model_drafter_terminal_cutoff, drafter_confirmation_policy.classify_terminal_cutoff,
      drafter_confirmation_spec.terminalCutoffCode,
      Teloxide.DrafterConfirmation.terminalCutoffCode, Aeneas.Std.bind_ok]

end teloxide_utf16_verification
