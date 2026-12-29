//! Pure envelope-selection policy for `event_ops` normalization.
//!
//! Every classification decision `event_ops::NormalizedEvent::from_update`
//! makes about *whose* id may appear in the envelope lives here as a total
//! function over observable presence flags — no Telegram types, no I/O.
//! Event operations also use the pure new-interaction eligibility rule here.
//! The invariants are the contract: an anonymous sender is never replaced
//! by an observable user, a self-reply retains its observable author as target,
//! a member event's actor is the subject (never the inviter in `from`), a
//! reaction aggregate attributes nobody, and an orphan combining mark is never
//! folded into a needle. The same file is compiled unchanged in the
//! source-linked verification workspace (`verification/utf16`), where the
//! decisions are refined against an independent Lean specification.

/// Who may be recorded as the actor of a message-shaped event.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MessageActor {
    /// A user id is observable (`from` present, `sender_chat` absent).
    User,
    /// No user is observable, but the message was sent as a chat
    /// (`sender_chat` present); the actor stays `None`.
    AnonymousViaSenderChat,
    /// No attributable sender at all.
    None,
}

/// Selects the message actor shape from presence flags.
///
/// Telegram can populate `from` with a compatibility fake user when
/// `sender_chat` is set. The chat is authoritative in that case.
#[must_use]
pub const fn message_actor(from_present: bool, sender_chat_present: bool) -> MessageActor {
    if sender_chat_present {
        MessageActor::AnonymousViaSenderChat
    } else if from_present {
        MessageActor::User
    } else {
        MessageActor::None
    }
}

/// Whether a reply's author is observable as target: the normalized reply
/// author (not a raw compatibility `from` field) must be present.
/// Self-replies retain their target; distinctness is an independent guard.
#[must_use]
pub const fn message_target_observable(reply_author_present: bool, _is_self_reply: bool) -> bool {
    reply_author_present
}

/// Edits preserve observable reply relationships, but do not represent a new
/// interaction. This guard leaves all non-edit attribution and text checks
/// to the caller.
#[must_use]
pub const fn new_interaction_allowed(is_edit: bool) -> bool {
    !is_edit
}

/// The membership transition a chat-member update represents.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemberTransition {
    /// Neither join nor leave (promotion, demotion, restriction toggle).
    None,
    /// Absent → present.
    Joined,
    /// Present → absent.
    Left,
}

/// Classifies a chat-member update from old/new presence.
#[must_use]
pub const fn member_transition(was_present: bool, is_present: bool) -> MemberTransition {
    match (was_present, is_present) {
        (false, true) => MemberTransition::Joined,
        (true, false) => MemberTransition::Left,
        _ => MemberTransition::None,
    }
}

/// Whether a chat-member kind counts as present in the chat.
///
/// Kind codes: `0` owner, `1` administrator, `2` member, `3` restricted
/// (presence is the `is_member` flag), `4` left, `5` banned.
#[must_use]
pub const fn member_kind_present(kind_code: u8, restricted_is_member: bool) -> bool {
    kind_code == 0 || kind_code == 1 || kind_code == 2 || (kind_code == 3 && restricted_is_member)
}

/// Who may be recorded as the actor of a reaction event.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReactionActor {
    /// An attributable reacting user.
    Attributed,
    /// The reaction came from a chat acting anonymously.
    ViaSenderChat,
    /// An anonymous count aggregate (or no observable reactor): nobody
    /// is attributed.
    AnonymousAggregate,
}

/// Selects the reaction actor shape. Aggregates are anonymous by contract,
/// regardless of any other flag.
#[must_use]
pub const fn reaction_actor(
    aggregate: bool,
    user_present: bool,
    chat_present: bool,
) -> ReactionActor {
    if aggregate {
        ReactionActor::AnonymousAggregate
    } else if user_present {
        ReactionActor::Attributed
    } else if chat_present {
        ReactionActor::ViaSenderChat
    } else {
        ReactionActor::AnonymousAggregate
    }
}

/// Coarse character class for fold normalization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FoldClass {
    /// A Unicode letter.
    Letter,
    /// A combining mark (non-spacing, spacing or enclosing).
    Mark,
    /// Anything else (digit, punctuation, space, symbol, emoji).
    Other,
}

/// Whether a character of `class` is emitted by the fold, given whether an
/// adjacent alphabetic base (possibly followed by marks) is present.
/// Orphan marks — such as the variation selector of a dropped emoji —
/// are never emitted.
#[must_use]
pub const fn fold_keeps(have_base: bool, class: FoldClass) -> bool {
    match class {
        FoldClass::Letter => true,
        FoldClass::Mark => have_base,
        FoldClass::Other => false,
    }
}

/// The `have_base` state after processing one character: only a letter
/// establishes a base, marks preserve it, and discarded characters break
/// adjacency.
#[must_use]
pub const fn fold_base_after(have_base: bool, class: FoldClass) -> bool {
    match class {
        FoldClass::Letter => true,
        FoldClass::Mark => have_base,
        FoldClass::Other => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn actor_shapes_follow_the_contract() {
        assert_eq!(message_actor(true, true), MessageActor::AnonymousViaSenderChat);
        assert_eq!(message_actor(true, false), MessageActor::User);
        assert_eq!(message_actor(false, true), MessageActor::AnonymousViaSenderChat);
        assert_eq!(message_actor(false, false), MessageActor::None);
        assert!(message_target_observable(true, false));
        assert!(message_target_observable(true, true));
        assert!(!message_target_observable(false, false));
        assert!(!message_target_observable(false, true));
    }

    #[test]
    fn membership_and_reaction_shapes_follow_the_contract() {
        assert_eq!(member_transition(false, true), MemberTransition::Joined);
        assert_eq!(member_transition(true, false), MemberTransition::Left);
        assert_eq!(member_transition(true, true), MemberTransition::None);
        assert_eq!(member_transition(false, false), MemberTransition::None);
        assert!(member_kind_present(0, false) && member_kind_present(2, false));
        assert!(member_kind_present(3, true) && !member_kind_present(3, false));
        assert!(!member_kind_present(4, true) && !member_kind_present(5, true));
        assert_eq!(reaction_actor(true, true, true), ReactionActor::AnonymousAggregate);
        assert_eq!(reaction_actor(false, true, false), ReactionActor::Attributed);
        assert_eq!(reaction_actor(false, false, true), ReactionActor::ViaSenderChat);
        assert_eq!(reaction_actor(false, false, false), ReactionActor::AnonymousAggregate);
    }

    #[test]
    fn fold_never_emits_orphan_marks() {
        assert!(!fold_keeps(false, FoldClass::Mark));
        assert!(fold_keeps(true, FoldClass::Mark));
        assert!(fold_keeps(false, FoldClass::Letter));
        assert!(!fold_keeps(true, FoldClass::Other));
        assert!(fold_base_after(false, FoldClass::Letter));
        assert!(fold_base_after(true, FoldClass::Letter));
        assert!(!fold_base_after(false, FoldClass::Mark));
        assert!(fold_base_after(true, FoldClass::Mark));
        assert!(!fold_base_after(false, FoldClass::Other));
        assert!(!fold_base_after(true, FoldClass::Other));
    }
}
