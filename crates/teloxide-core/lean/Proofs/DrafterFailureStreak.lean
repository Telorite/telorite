import Spec.DrafterFailureStreak
import LeanRustGen.Obligation.teloxide_utf16_verification

open Aeneas Aeneas.Std Result

namespace teloxide_utf16_verification

@[utf16_audit]
private theorem checked_preview_increment_refines (current : U32) :
    (match U32.checked_add current 1#u32 with
     | some next => next
     | none => 4294967295#u32) =
      U32.ofNatCore (min (current.val + 1) (2^32 - 1))
        (by change min (current.val + 1) (2^32 - 1) < 2^32; omega) := by
  have h := U32.checked_add_bv_spec current 1#u32
  cases hr : U32.checked_add current 1#u32 with
  | none =>
    rw [hr] at h
    rw [U32.max_eq] at h
    apply UScalar.eq_of_val_eq
    rw [U32.ofNatCore_val_eq]
    have hb : 2^32 - 1 ≤ current.val + 1 := by
      simp at h
      omega
    rw [Nat.min_eq_right hb]
    decide
  | some next =>
    rw [hr] at h
    have hb := h.1
    rw [U32.max_eq] at hb
    apply UScalar.eq_of_val_eq
    rw [U32.ofNatCore_val_eq]
    have bound : current.val + 1 ≤ 2^32 - 1 := by simpa using hb
    rw [Nat.min_eq_left bound]
    simpa using h.2.1

unseal Result in
@[utf16_audit]
theorem model_drafter_preview_failure_count.proof.refines :
    model_drafter_preview_failure_count.obligation.refines := by
  intro previous confirmed
  cases confirmed with
  | false =>
    have h := checked_preview_increment_refines previous
    cases hr : U32.checked_add previous 1#u32 with
    | none =>
      rw [hr] at h
      have hmax : core.num.U32.MAX = 4294967295#u32 := by
        apply UScalar.eq_of_val_eq
        decide
      simpa [model_drafter_preview_failure_count,
        drafter_preview_failure_policy.count_after_observation,
        drafter_preview_failure_spec.countAfter,
        Teloxide.DrafterFailureStreak.countStep, Teloxide.DrafterFailureStreak.represented,
        lift, hr, hmax] using congrArg Result.ok h
    | some next =>
      rw [hr] at h
      simpa [model_drafter_preview_failure_count,
        drafter_preview_failure_policy.count_after_observation,
        drafter_preview_failure_spec.countAfter,
        Teloxide.DrafterFailureStreak.countStep, Teloxide.DrafterFailureStreak.represented,
        lift, hr] using congrArg Result.ok h
  | true =>
    simp [model_drafter_preview_failure_count,
      drafter_preview_failure_policy.count_after_observation,
      drafter_preview_failure_spec.countAfter,
      Teloxide.DrafterFailureStreak.countStep, Teloxide.DrafterFailureStreak.represented]
    apply UScalar.eq_of_val_eq
    rw [U32.ofNatCore_val_eq]
    decide

unseal Result in
@[utf16_audit]
theorem model_drafter_preview_failure_limit.proof.refines :
    model_drafter_preview_failure_limit.obligation.refines := by
  intro count limit
  cases limit with
  | none => rfl
  | some h =>
    have hle : (h ≤ count) ↔ h.val ≤ count.val := UScalar.le_equiv h count
    simp [model_drafter_preview_failure_limit,
      drafter_preview_failure_policy.limit_reached,
      drafter_preview_failure_spec.limitReached, Teloxide.DrafterFailureStreak.cutoff,
      hle]

end teloxide_utf16_verification
