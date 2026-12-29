import Spec.EventOpsPolicy
namespace event_ops_spec

open Aeneas Aeneas.Std

def message_actor (from_present sender_chat_present : Bool) : Std.U8 :=
  Teloxide.EventOpsPolicy.messageActor from_present sender_chat_present

def message_target_observable (reply_author_present self_reply : Bool) : Bool :=
  Teloxide.EventOpsPolicy.messageTargetObservable reply_author_present self_reply

def new_interaction_allowed (is_edit : Bool) : Bool :=
  Teloxide.EventOpsPolicy.newInteractionAllowed is_edit

def member_transition (was_present is_present : Bool) : Std.U8 :=
  Teloxide.EventOpsPolicy.memberTransition was_present is_present

def member_kind_present (kind : Std.U8) (restricted_is_member : Bool) : Bool :=
  Teloxide.EventOpsPolicy.memberKindPresent kind restricted_is_member

def reaction_actor (aggregate user_present chat_present : Bool) : Std.U8 :=
  Teloxide.EventOpsPolicy.reactionActor aggregate user_present chat_present

def fold_keeps (have_base : Bool) (cls : Std.U8) : Bool :=
  Teloxide.EventOpsPolicy.foldKeeps have_base cls

def fold_base_after (have_base : Bool) (cls : Std.U8) : Bool :=
  Teloxide.EventOpsPolicy.foldBaseAfter have_base cls

end event_ops_spec
