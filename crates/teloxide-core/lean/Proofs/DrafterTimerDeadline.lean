import Spec.DrafterTimerDeadline
import LeanRustGen.Obligation.teloxide_utf16_verification

open Aeneas Aeneas.Std Result

namespace teloxide_utf16_verification

unseal Result in
@[utf16_audit]
theorem model_drafter_timer_deadline.proof.refines :
    model_drafter_timer_deadline.obligation.refines := by
  intro candidate roundingFits enclosing
  cases candidate <;> cases roundingFits <;>
    simp [model_drafter_timer_deadline, drafter_timer_deadline_policy.admit_deadline,
      drafter_timer_deadline_policy.enclosed_deadline, drafter_timer_deadline_spec.choose,
      Teloxide.DrafterTimerDeadline.choose, Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_drafter_enclosing_start.proof.refines :
    model_drafter_enclosing_start.obligation.refines := by
  intro elapsed
  cases elapsed with
  | none =>
    simp [model_drafter_enclosing_start, drafter_timer_deadline_policy.allow_enclosing_start,
      drafter_timer_deadline_spec.allowStart, Teloxide.DrafterTimerDeadline.allowStart,
      Aeneas.Std.bind_ok]
  | some value =>
    cases value <;>
      simp [model_drafter_enclosing_start, drafter_timer_deadline_policy.allow_enclosing_start,
        drafter_timer_deadline_spec.allowStart, Teloxide.DrafterTimerDeadline.allowStart,
        Aeneas.Std.bind_ok]

end teloxide_utf16_verification
