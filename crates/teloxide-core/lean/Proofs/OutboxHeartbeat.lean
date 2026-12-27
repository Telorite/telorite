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

end teloxide_utf16_verification
