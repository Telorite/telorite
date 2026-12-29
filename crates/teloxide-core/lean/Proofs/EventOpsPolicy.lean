import Spec.EventOpsPolicy
import LeanRustGen.Obligation.teloxide_utf16_verification

open Aeneas Aeneas.Std Result

namespace teloxide_utf16_verification

unseal Result in
@[utf16_audit]
theorem model_message_actor.proof.refines :
    model_message_actor.obligation.refines := by
  intro from_present sender_chat_present
  unfold model_message_actor event_ops_policy.message_actor
    event_ops_spec.message_actor Teloxide.EventOpsPolicy.messageActor
  cases from_present <;> cases sender_chat_present <;> simp

unseal Result in
@[utf16_audit]
theorem model_message_target_observable.proof.refines :
    model_message_target_observable.obligation.refines := by
  intro reply_author_present self_reply
  unfold model_message_target_observable
    event_ops_policy.message_target_observable
    event_ops_spec.message_target_observable
    Teloxide.EventOpsPolicy.messageTargetObservable
  cases reply_author_present <;> cases self_reply <;> simp

unseal Result in
@[utf16_audit]
theorem model_new_interaction_allowed.proof.refines :
    model_new_interaction_allowed.obligation.refines := by
  intro is_edit
  unfold model_new_interaction_allowed event_ops_policy.new_interaction_allowed
    event_ops_spec.new_interaction_allowed Teloxide.EventOpsPolicy.newInteractionAllowed
  cases is_edit <;> simp

unseal Result in
@[utf16_audit]
theorem model_member_transition.proof.refines :
    model_member_transition.obligation.refines := by
  intro was_present is_present
  unfold model_member_transition event_ops_policy.member_transition
    event_ops_spec.member_transition Teloxide.EventOpsPolicy.memberTransition
  cases was_present <;> cases is_present <;> simp

unseal Result in
@[utf16_audit]
theorem model_member_kind_present.proof.refines :
    model_member_kind_present.obligation.refines := by
  intro kind restricted_is_member
  unfold model_member_kind_present event_ops_policy.member_kind_present
    event_ops_spec.member_kind_present Teloxide.EventOpsPolicy.memberKindPresent
  by_cases h0 : kind = 0#u8
  · simp [h0]
  · by_cases h1 : kind = 1#u8
    · simp [h0, h1]
    · by_cases h2 : kind = 2#u8
      · simp [h0, h1, h2]
      · by_cases h3 : kind = 3#u8 <;> simp [h0, h1, h2, h3] <;> cases restricted_is_member <;> simp_all

unseal Result in
@[utf16_audit]
theorem model_reaction_actor.proof.refines :
    model_reaction_actor.obligation.refines := by
  intro aggregate user_present chat_present
  unfold model_reaction_actor event_ops_policy.reaction_actor
    event_ops_spec.reaction_actor Teloxide.EventOpsPolicy.reactionActor
  cases aggregate <;> cases user_present <;> cases chat_present <;> simp

unseal Result in
@[utf16_audit]
theorem model_fold_keeps.proof.refines :
    model_fold_keeps.obligation.refines := by
  intro have_base cls
  unfold model_fold_keeps event_ops_policy.fold_keeps
    event_ops_spec.fold_keeps Teloxide.EventOpsPolicy.foldKeeps
  by_cases h0 : cls = 0#u8
  · simp [h0]
  · by_cases h1 : cls = 1#u8 <;> simp [h0, h1] <;> cases have_base <;> simp_all

unseal Result in
@[utf16_audit]
theorem model_fold_base_after.proof.refines :
    model_fold_base_after.obligation.refines := by
  intro have_base cls
  unfold model_fold_base_after event_ops_policy.fold_base_after
    event_ops_spec.fold_base_after Teloxide.EventOpsPolicy.foldBaseAfter
  by_cases h0 : cls = 0#u8
  · simp [h0]
  · by_cases h1 : cls = 1#u8 <;> simp [h0, h1] <;> cases have_base <;> simp_all

end teloxide_utf16_verification
