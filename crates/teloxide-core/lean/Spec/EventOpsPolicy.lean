import Aeneas
import Spec.AxiomAudit

/-!
Independent truth-table specification for the `event_ops` envelope
selection policy: who may be recorded as actor/target of a normalized
event, how chat-member transitions classify, who a reaction attributes,
and when the text fold emits a character.

The specification is written from the intended contract, not by calling
the extracted production functions:

- a message actor is a user exactly when `from` is present and
  `sender_chat` is absent; a sender chat takes precedence over a raw
  compatibility `from` field and yields the anonymous shape;
- a reply target is observable exactly when the normalized reply author
  is present (using the same actor selection), including self-replies;
  distinctness is a separate interaction guard;
- membership transitions are join `(absent, present)` and leave
  `(present, absent)` only;
- owner/administrator/member kinds are present, restricted follows its
  `is_member` flag, left/banned are absent;
- a reaction aggregate attributes nobody, whatever the other flags;
- the fold emits letters always, marks only behind an adjacent emitted
  base (orphan marks vanish), and nothing else; a letter establishes
  a base, marks preserve it, and other characters reset it.

Character classes are encoded as `0` letter, `1` mark, `2` other.
Actor shapes are encoded as `0` user/attributed, `1` anonymous via
sender chat, `2` none/anonymous aggregate. Transitions are `0` none,
`1` joined, `2` left. The Rust refinement proofs in
`Proofs/EventOpsPolicy.lean` link this file to the source-extracted
production helpers.
-/

namespace Teloxide.EventOpsPolicy

open Aeneas Aeneas.Std

def messageActor (fromPresent senderChatPresent : Bool) : U8 :=
  if senderChatPresent then 1#u8
  else if fromPresent then 0#u8
  else 2#u8

def messageTargetObservable (replyAuthorPresent _selfReply : Bool) : Bool :=
  replyAuthorPresent

-- A new interaction is ineligible for every edit, independently of
-- the observable reply relationship and command text. The adapter owns
-- event-kind classification and the pre-existing non-edit guards.
def newInteractionAllowed (isEdit : Bool) : Bool :=
  if isEdit then false else true

@[utf16_audit]
theorem newInteractionAllowed_iff (isEdit : Bool) :
    newInteractionAllowed isEdit = true ↔ isEdit = false := by
  cases isEdit <;> decide

def memberTransition (wasPresent isPresent : Bool) : U8 :=
  if !wasPresent && isPresent then 1#u8
  else if wasPresent && !isPresent then 2#u8
  else 0#u8

def memberKindPresent (kind : U8) (restrictedIsMember : Bool) : Bool :=
  kind = 0#u8 || kind = 1#u8 || kind = 2#u8 ||
    (kind = 3#u8 && restrictedIsMember)

def reactionActor (aggregate userPresent chatPresent : Bool) : U8 :=
  if aggregate then 2#u8
  else if userPresent then 0#u8
  else if chatPresent then 1#u8
  else 2#u8

def foldKeeps (haveBase : Bool) (cls : U8) : Bool :=
  cls = 0#u8 || (cls = 1#u8 && haveBase)

def foldBaseAfter (haveBase : Bool) (cls : U8) : Bool :=
  cls = 0#u8 || (cls = 1#u8 && haveBase)

@[utf16_audit]
theorem messageActor_user_iff {fromPresent senderChatPresent : Bool} :
    messageActor fromPresent senderChatPresent = 0#u8 ↔
      fromPresent = true ∧ senderChatPresent = false := by
  unfold messageActor
  cases fromPresent <;> cases senderChatPresent <;> decide

@[utf16_audit]
theorem messageActor_senderChat_iff {fromPresent senderChatPresent : Bool} :
    messageActor fromPresent senderChatPresent = 1#u8 ↔ senderChatPresent = true := by
  unfold messageActor
  cases fromPresent <;> cases senderChatPresent <;> decide

@[utf16_audit]
theorem messageTargetObservable_iff {replyAuthorPresent selfReply : Bool} :
    messageTargetObservable replyAuthorPresent selfReply = true ↔
      replyAuthorPresent = true := by
  unfold messageTargetObservable
  cases replyAuthorPresent <;> cases selfReply <;> decide

@[utf16_audit]
theorem reactionActor_aggregate_is_anonymous {userPresent chatPresent : Bool} :
    reactionActor true userPresent chatPresent = 2#u8 := by
  unfold reactionActor
  cases userPresent <;> cases chatPresent <;> rfl

@[utf16_audit]
theorem foldKeeps_mark_needs_base {cls : U8} :
    foldKeeps false cls = (cls = 0#u8) := by
  unfold foldKeeps
  by_cases h0 : cls = 0#u8
  · simp [h0]
  · by_cases h1 : cls = 1#u8 <;> simp [h0, h1]

end Teloxide.EventOpsPolicy
