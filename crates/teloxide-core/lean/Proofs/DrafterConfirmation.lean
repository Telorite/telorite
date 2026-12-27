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

end teloxide_utf16_verification
