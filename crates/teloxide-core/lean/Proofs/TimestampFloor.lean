import LeanRustGen.Obligation.teloxide_utf16_verification

open Aeneas Aeneas.Std Result

namespace teloxide_utf16_verification

@[utf16_audit]
theorem floor_signed_split (s n : Int)
    (lo : -1000000000 < n) (hi : n < 1000000000) :
    (s * 1000000000 + n) / 1000000000 = s - (if n < 0 then 1 else 0) := by
  split <;> omega

unseal Result in
@[utf16_audit]
theorem model_timestamp_floor.proof.refines : model_timestamp_floor.obligation.refines := by
  intro s n h
  obtain ⟨hs, hlo, hhi⟩ := h
  have hf := floor_signed_split s.val n.val hlo hhi
  have sb := s.hBounds
  unfold model_timestamp_floor timestamp_floor_policy.floor_seconds timestamp_floor_spec.floor_seconds
  dsimp only
  have hr : -(2^63 : Int) ≤ (s.val * 1000000000 + n.val) / 1000000000 ∧
      (s.val * 1000000000 + n.val) / 1000000000 < (2^63 : Int) := by
    rw [hf]
    split <;> scalar_tac
  rw [dite_eq_left hr]
  split <;> rename_i hn
  · have hn' : n.val < 0 := by scalar_tac
    rw [ite_eq_left hn'] at hf
    change IScalar.tryMk .I64 (s.val - (1#i64).val) = _
    have hone : (1#i64).val = (1 : Int) := by scalar_tac
    rw [hone]
    have hb : IScalar.check_bounds .I64 (s.val - 1) := by scalar_tac
    unfold IScalar.tryMk IScalar.tryMkOpt
    rw [dite_eq_left hb]
    change ok (I64.ofIntCore (s.val - 1) _) = _
    congr 1
    apply IScalar.eq_of_val_eq
    rw [I64.ofInt_val_eq, I64.ofInt_val_eq, hf]
  · have hn' : ¬ n.val < 0 := by scalar_tac
    rw [ite_eq_right hn'] at hf
    congr 1
    apply IScalar.eq_of_val_eq
    rw [I64.ofInt_val_eq, hf]
    omega

end teloxide_utf16_verification
