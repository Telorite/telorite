import Spec.DrafterFailureStreak
import LeanRustGen.Obligation.teloxide_utf16_verification

open Aeneas Aeneas.Std Result

namespace teloxide_utf16_verification

@[utf16_audit]
private theorem saturating_preview_increment_refines (current : U32) :
    core.num.U32.saturating_add current 1#u32 =
      U32.ofNatCore (min (current.val + 1) (2^32 - 1))
        (by change min (current.val + 1) (2^32 - 1) < 2^32; omega) := by
  apply UScalar.eq_of_val_eq
  rw [U32.ofNatCore_val_eq]
  unfold core.num.U32.saturating_add UScalar.saturating_add UScalar.val
  simp only [UScalar.max_UScalarTy_U32_eq, U32.max_eq, UScalarTy.U32_numBits_eq,
    BitVec.toNat_ofNat]
  change min 4294967295 (current.val + 1) % (2^32) = min (current.val + 1) (2^32 - 1)
  have bound : min 4294967295 (current.val + 1) < 2^32 := by omega
  rw [Nat.mod_eq_of_lt bound]
  exact Nat.min_comm _ _

unseal Result in
@[utf16_audit]
theorem model_drafter_preview_failure_count.proof.refines :
    model_drafter_preview_failure_count.obligation.refines := by
  intro previous confirmed
  cases confirmed with
  | false =>
    simpa [model_drafter_preview_failure_count,
      drafter_preview_failure_policy.count_after_observation,
      drafter_preview_failure_spec.countAfter,
      Teloxide.DrafterFailureStreak.countStep, Teloxide.DrafterFailureStreak.represented,
      lift] using congrArg Result.ok (saturating_preview_increment_refines previous)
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
