import Spec.PollingAdmission
import LeanRustGen.Obligation.teloxide_utf16_verification

open Aeneas Aeneas.Std Result

namespace teloxide_utf16_verification

unseal Result in
@[utf16_audit]
theorem model_polling_admission_event.proof.refines :
    model_polling_admission_event.obligation.refines := by
  intro phase event
  by_cases p0 : phase.val = 0 <;> by_cases p1 : phase.val = 1 <;>
    by_cases p4 : phase.val = 4 <;> by_cases e0 : event.val = 0 <;>
    by_cases e1 : event.val = 1 <;> by_cases e2 : event.val = 2 <;>
    by_cases e3 : event.val = 3 <;> by_cases e4 : event.val = 4 <;>
    by_cases e5 : event.val = 5 <;>
    simp_all [model_polling_admission_event, polling_admission_policy.after_event,
      polling_admission_spec.after_event, Teloxide.PollingAdmission.afterEvent,
      Teloxide.PollingAdmission.idle, Teloxide.PollingAdmission.pending,
      Teloxide.PollingAdmission.polling, Teloxide.PollingAdmission.failed,
      Teloxide.PollingAdmission.invalidBatch, UScalar.eq_equiv, Bind.bind, Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_polling_admission_continue.proof.refines :
    model_polling_admission_continue.obligation.refines := by
  intro phase ownedFuture
  cases ownedFuture <;>
    by_cases p0 : phase.val = 0 <;> by_cases p1 : phase.val = 1 <;>
    simp_all [model_polling_admission_continue, polling_admission_policy.may_continue,
      polling_admission_spec.may_continue, Teloxide.PollingAdmission.mayContinue,
      Teloxide.PollingAdmission.idle, Teloxide.PollingAdmission.pending,
      UScalar.eq_equiv, Bind.bind, Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_polling_admission_order.proof.refines :
    model_polling_admission_order.obligation.refines := by
  intro previous candidate
  have increasing_iff : previous < candidate ↔ previous.val < candidate.val :=
    IScalar.lt_equiv _ _
  by_cases increasing : previous.val < candidate.val <;>
    simp [model_polling_admission_order, polling_admission_policy.strictly_increasing,
      polling_admission_spec.strictly_increasing, Teloxide.PollingAdmission.strictlyIncreasing,
      increasing_iff, increasing, Bind.bind, Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_polling_admission_offset.proof.refines :
    model_polling_admission_offset.obligation.refines := by
  intro previous candidate confirmed
  cases confirmed <;>
    simp [model_polling_admission_offset, polling_admission_policy.offset_after,
      polling_admission_spec.offset_after, Teloxide.PollingAdmission.offsetAfter,
      Bind.bind, Aeneas.Std.bind_ok]

unseal Result in
@[utf16_audit]
theorem model_polling_admission_ack.proof.refines :
    model_polling_admission_ack.obligation.refines := by
  intro phase admitted
  by_cases p0 : phase.val = 0 <;>
    simp [model_polling_admission_ack, polling_admission_policy.ack_offset,
      polling_admission_spec.ack_offset, Teloxide.PollingAdmission.ackOffset,
      Teloxide.PollingAdmission.idle, UScalar.eq_equiv, p0, Bind.bind, Aeneas.Std.bind_ok]

end teloxide_utf16_verification
