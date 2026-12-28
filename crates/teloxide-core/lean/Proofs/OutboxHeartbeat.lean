import Spec.OutboxHeartbeat
import LeanRustGen.Obligation.teloxide_utf16_verification

open Aeneas Aeneas.Std Result

namespace teloxide_utf16_verification

unseal Result in
@[utf16_audit]
theorem model_outbox_heartbeat.proof.refines : model_outbox_heartbeat.obligation.refines := by
  intro candidate roundingFits
  cases candidate <;> cases roundingFits <;>
    simp [model_outbox_heartbeat, outbox_heartbeat_policy.admit_timer_deadline,
      outbox_heartbeat_spec.admit, Teloxide.OutboxHeartbeat.admit, Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_outbox_terminal_outcome.proof.refines :
    model_outbox_terminal_outcome.obligation.refines := by
  intro reply renewalFailure
  cases reply <;> rfl

unseal Result in
@[utf16_audit]
theorem model_outbox_executor_admission.proof.refines :
    model_outbox_executor_admission.obligation.refines := by
  intro sameFence wallUnexpired localUnexpired
  cases sameFence <;> cases wallUnexpired <;> cases localUnexpired <;>
    simp [model_outbox_executor_admission, outbox_heartbeat_policy.admit_executor_lease,
      outbox_heartbeat_spec.executorAdmitted, Teloxide.OutboxHeartbeat.executorAdmitted,
      Bind.bind, Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_outbox_executor_poll_retained.proof.refines :
    model_outbox_executor_poll_retained.obligation.refines := by
  intro previouslyOpen wallUnexpired localUnexpired
  cases previouslyOpen <;> cases wallUnexpired <;> cases localUnexpired <;>
    simp [model_outbox_executor_poll_retained,
      outbox_heartbeat_policy.retain_executor_poll_permission,
      outbox_heartbeat_spec.executorPollRetained, Teloxide.OutboxHeartbeat.executorPollRetained,
      Bind.bind, Aeneas.Std.bind_ok]

end teloxide_utf16_verification
