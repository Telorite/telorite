//! Telegram event normalization and pure operations for declarative
//! rule engines (feature `event-ops`).
//!
//! [`NormalizedEvent`] is the single envelope an update adapter produces
//! per event: ids are strings, actor/target are distinguished, and a
//! missing user is never replaced by the sender chat or the initiator.
//! The operations in this module are pure predicates/builders over that
//! envelope — they perform no I/O, hold no policy (moderation,
//! reputation and chat data stay with the consuming application), and
//! are the exact functions a declarative registry binds by name.
//!
//! [`operations`] is the catalog: one registry entry per operation
//! carrying name, version, kind, input/output types, permission class,
//! cost, an example, and its deterministic TypeScript declaration.
//! [`declarations_dts`] renders the catalog as a `.d.ts`; the checked-in
//! asset `event_ops.d.ts` must match it byte for byte (a test enforces
//! this, so catalog drift fails CI). [`help_text`] renders the same
//! catalog as human-readable help.
//!
//! Binding these operations into a `dptree` declarative registry is the
//! consuming application's step (it needs a `telorite-dptree` build with
//! its `declarative` feature); this module deliberately depends only on
//! the normalized envelope so the binding stays mechanical.

use super::event_ops_policy::{self, FoldClass, MemberTransition, MessageActor, ReactionActor};
use crate::types::{ChatMemberKind, Message, Update, UpdateKind};
use unicode_normalization::{
    char::{is_combining_mark, is_public_assigned},
    UnicodeNormalization,
};

/// One normalized Telegram event. See module docs for field semantics;
/// `None` always means "not observable in this update", never a guess.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NormalizedEvent {
    /// Subscription kind: `message.created`, `message.edited`,
    /// `member.joined`, `member.left`, or `reaction.changed`.
    pub event_kind: &'static str,
    /// Bot the event belongs to (supplied by the adapter's dispatcher).
    pub bot_id: String,
    /// Chat id as a string.
    pub chat_id: String,
    /// Forum topic id as a string, when the message is in a topic.
    pub topic_id: Option<String>,
    /// Telegram update id as a string (stable per delivery attempt set).
    pub event_id: String,
    /// Message id inside the chat, when the event carries one.
    pub message_id: Option<i64>,
    /// Id of the replied-to message, when present.
    pub reply_message_id: Option<i64>,
    /// Message/edit/reaction time, Unix seconds.
    pub occurred_at: i64,
    /// Time the adapter received the update, Unix seconds (caller-set).
    pub received_at: i64,
    /// Edit timestamp for `message.edited`, else `None`.
    pub revision: Option<i64>,
    /// Acting user id as a string. For a message edit, this is the
    /// observable original author, not an independently observed editor.
    /// `None` for anonymous senders (sender-chat posts, channel posts,
    /// anonymous aggregates) — operations needing a user miss explicitly
    /// instead of guessing.
    pub actor: Option<String>,
    /// True when the observable sender is a chat acting on behalf of a
    /// user (anonymous admin / sender chat), with no user identity.
    pub actor_via_sender_chat: bool,
    /// Author of the replied-to message as a string, when observable.
    pub target: Option<String>,
    /// Message text (not caption).
    pub text: Option<String>,
    /// Media caption, kept separate from `text`.
    pub caption: Option<String>,
    /// User ids attributed to `reaction.changed` (one actor for
    /// user reactions, empty for anonymous count aggregates).
    pub reaction_actors: Vec<String>,
}

fn user_id_string(id: u64) -> String {
    id.to_string()
}

/// Shared actor/target projection. Telegram's compatibility `from`
/// is not an observable user when the message was sent as a chat.
fn observable_message_author(message: &Message) -> (MessageActor, Option<String>) {
    let shape =
        event_ops_policy::message_actor(message.from.is_some(), message.sender_chat.is_some());
    let user = match shape {
        MessageActor::User => message.from.as_ref().map(|user| user_id_string(user.id.0)),
        _ => None,
    };
    (shape, user)
}

fn message_event(
    event_kind: &'static str,
    update_id: i64,
    bot_id: &str,
    received_at: i64,
    message: &Message,
) -> NormalizedEvent {
    let reply = message.reply_to_message();
    let (actor_shape, actor) = observable_message_author(message);
    // Retain the observable author even for a self-reply. Distinctness
    // is checked by reply_other and interaction, not attribution. Apply
    // the same sender-chat policy to the reply as to the actor.
    let reply_author = reply.and_then(|message| observable_message_author(message).1);
    let is_self_reply = reply_author.is_some() && actor.is_some() && reply_author == actor;
    let target =
        if event_ops_policy::message_target_observable(reply_author.is_some(), is_self_reply) {
            reply_author
        } else {
            None
        };
    let edited = event_kind == "message.edited";
    let revision = if edited { message.edit_date().map(|date| date.as_second()) } else { None };
    NormalizedEvent {
        event_kind,
        bot_id: bot_id.to_owned(),
        chat_id: message.chat.id.0.to_string(),
        // Forum topic only; direct-message topics are a separate namespace.
        topic_id: message.thread_id.map(|thread| i64::from(thread.0 .0).to_string()),
        event_id: update_id.to_string(),
        message_id: Some(i64::from(message.id.0)),
        reply_message_id: reply.map(|r| i64::from(r.id.0)),
        occurred_at: revision.unwrap_or_else(|| message.date.as_second()),
        received_at,
        revision,
        actor_via_sender_chat: matches!(actor_shape, MessageActor::AnonymousViaSenderChat),
        actor,
        target,
        text: message.text().map(str::to_owned),
        caption: message.caption().map(str::to_owned),
        reaction_actors: Vec::new(),
    }
}

fn member_is_present(kind: &ChatMemberKind) -> bool {
    let (code, restricted_is_member) = match kind {
        ChatMemberKind::Owner(_) => (0, false),
        ChatMemberKind::Administrator(_) => (1, false),
        ChatMemberKind::Member(_) => (2, false),
        ChatMemberKind::Restricted(restricted) => (3, restricted.is_member),
        ChatMemberKind::Left => (4, false),
        ChatMemberKind::Banned(_) => (5, false),
    };
    event_ops_policy::member_kind_present(code, restricted_is_member)
}

impl NormalizedEvent {
    /// Normalizes one Telegram update into the declarative envelope.
    ///
    /// Returns `None` for update kinds outside the v1 subscriptions
    /// (`message.created`, `message.edited`, `member.joined`,
    /// `member.left`, `reaction.changed`), for bot self-membership
    /// changes (`MyChatMember` is dispatcher business, not a user
    /// event), and for member updates that are neither join nor leave.
    /// For `member.joined`/`member.left`, `actor` is the joining/leaving
    /// user (the subject), not the inviter in `from`.
    pub fn from_update(update: &Update, bot_id: &str, received_at: i64) -> Option<Self> {
        let update_id = i64::from(update.id.0);
        match &update.kind {
            UpdateKind::Message(message) => {
                Some(message_event("message.created", update_id, bot_id, received_at, message))
            }
            UpdateKind::EditedMessage(message) => {
                Some(message_event("message.edited", update_id, bot_id, received_at, message))
            }
            UpdateKind::ChatMember(updated) => {
                let was_present = member_is_present(&updated.old_chat_member.kind);
                let is_present = member_is_present(&updated.new_chat_member.kind);
                let event_kind = match event_ops_policy::member_transition(was_present, is_present)
                {
                    MemberTransition::Joined => "member.joined",
                    MemberTransition::Left => "member.left",
                    MemberTransition::None => return None,
                };
                Some(NormalizedEvent {
                    event_kind,
                    bot_id: bot_id.to_owned(),
                    chat_id: updated.chat.id.0.to_string(),
                    topic_id: None,
                    event_id: update_id.to_string(),
                    message_id: None,
                    reply_message_id: None,
                    occurred_at: updated.date.as_second(),
                    received_at,
                    revision: None,
                    actor: Some(user_id_string(updated.new_chat_member.user.id.0)),
                    actor_via_sender_chat: false,
                    target: None,
                    text: None,
                    caption: None,
                    reaction_actors: Vec::new(),
                })
            }
            UpdateKind::MessageReaction(updated) => {
                let actor_user = updated.user();
                let actor_shape = event_ops_policy::reaction_actor(
                    false,
                    actor_user.is_some(),
                    updated.chat().is_some(),
                );
                let attributed = matches!(actor_shape, ReactionActor::Attributed);
                Some(NormalizedEvent {
                    event_kind: "reaction.changed",
                    bot_id: bot_id.to_owned(),
                    chat_id: updated.chat.id.0.to_string(),
                    topic_id: None,
                    event_id: update_id.to_string(),
                    message_id: Some(i64::from(updated.message_id.0)),
                    reply_message_id: None,
                    occurred_at: updated.date.as_second(),
                    received_at,
                    revision: None,
                    actor: if attributed {
                        actor_user.map(|user| user_id_string(user.id.0))
                    } else {
                        None
                    },
                    actor_via_sender_chat: matches!(actor_shape, ReactionActor::ViaSenderChat),
                    target: None,
                    text: None,
                    caption: None,
                    reaction_actors: if attributed {
                        actor_user.map(|user| vec![user_id_string(user.id.0)]).unwrap_or_default()
                    } else {
                        Vec::new()
                    },
                })
            }
            UpdateKind::MessageReactionCount(updated) => Some(NormalizedEvent {
                event_kind: "reaction.changed",
                bot_id: bot_id.to_owned(),
                chat_id: updated.chat.id.0.to_string(),
                topic_id: None,
                event_id: update_id.to_string(),
                message_id: Some(i64::from(updated.message_id.0)),
                reply_message_id: None,
                occurred_at: updated.date.as_second(),
                received_at,
                revision: None,
                // Anonymous aggregate: no attributable actor, and
                // reaction_actors stays empty by contract.
                actor: None,
                actor_via_sender_chat: false,
                target: None,
                text: None,
                caption: None,
                reaction_actors: Vec::new(),
            }),
            _ => None,
        }
    }
}

/// Errors from validating operation arguments at publication time.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OpError {
    /// A fold needle that is empty after folding can never match and
    /// would make inverted conditions cover almost every text.
    EmptyNeedle,
    /// A command list with no usable entries.
    EmptyCommandList,
    /// A `topic.eq` value that is empty.
    EmptyTopicValue,
}

impl std::fmt::Display for OpError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OpError::EmptyNeedle => f.write_str("needle is empty after folding"),
            OpError::EmptyCommandList => f.write_str("command list has no usable entries"),
            OpError::EmptyTopicValue => f.write_str("topic value must not be empty"),
        }
    }
}

impl std::error::Error for OpError {}

/// Folds text for comparison: NFKC, lowercase, then letters and combining
/// marks adjacent to a letter (including chains of marks). Digits, spaces,
/// punctuation and emoji vanish and break the mark's base adjacency.
/// Scalars not publicly assigned by the selected normalization data also
/// break adjacency, even on a compiler with newer Unicode tables.
/// The filtered result is normalized again, so newly adjacent characters
/// can compose and a prepared needle stays stable on a second fold.
/// For example, `"п р и! В3ет"` folds to `"привет"`. This is a comparison
/// normalization only — the original text is never rewritten.
pub fn fold_text(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    // Marks take precedence over Alphabetic: some scripts' vowel signs
    // have both properties but cannot establish a base. Use the same
    // Unicode data as normalization, so newer Alphabetic marks are never
    // mistaken for letters by an older category table. Other characters
    // break adjacency even though they are not emitted. The keep/base
    // decisions are the pure `event_ops_policy` fold functions.
    let mut have_base = false;
    for ch in text.nfkc() {
        // A newer standard library can recognize characters that the selected
        // normalization tables do not know yet. Do not let those characters
        // establish a base, including via a lowercase mapping.
        if !is_public_assigned(ch) {
            have_base = event_ops_policy::fold_base_after(have_base, FoldClass::Other);
            continue;
        }
        for lowered in ch.to_lowercase() {
            let class = if is_combining_mark(lowered) {
                FoldClass::Mark
            } else if lowered.is_alphabetic() && is_public_assigned(lowered) {
                FoldClass::Letter
            } else {
                FoldClass::Other
            };
            if event_ops_policy::fold_keeps(have_base, class) {
                out.push(lowered);
            }
            have_base = event_ops_policy::fold_base_after(have_base, class);
        }
    }
    // Filtering may join previously separated composable characters
    // (e.g. Hangul Jamo). Finish in the same normalization form used at
    // entry so callers may safely pass a prepared needle to the predicate.
    out.nfkc().collect()
}

/// Validates and folds a `text.fold_contains` needle at publication.
pub fn fold_needle(needle: &str) -> Result<String, OpError> {
    let folded = fold_text(needle);
    if folded.is_empty() {
        Err(OpError::EmptyNeedle)
    } else {
        Ok(folded)
    }
}

/// The event's command text: `trim` + lowercase of `text` ("" if none).
pub fn command_text(event: &NormalizedEvent) -> String {
    event.text.as_deref().unwrap_or("").trim().to_lowercase()
}

/// Validates a `text.command` list at publication: trims and lowercases
/// each entry; rejects an empty list or empty entries.
pub fn validate_command_list(one_of: &[String]) -> Result<Vec<String>, OpError> {
    if one_of.is_empty() {
        return Err(OpError::EmptyCommandList);
    }
    let mut out = Vec::with_capacity(one_of.len());
    for entry in one_of {
        let normalized = entry.trim().to_lowercase();
        if normalized.is_empty() {
            return Err(OpError::EmptyCommandList);
        }
        out.push(normalized);
    }
    Ok(out)
}

/// `text.present`: observable (non-whitespace) text is present.
pub fn text_present(event: &NormalizedEvent) -> bool {
    event.text.as_deref().is_some_and(|text| !text.trim().is_empty())
}

/// `text.command`: normalised command text is in the given list.
/// Entries are normalised here (trim + lowercase) so raw binding
/// arguments cannot silently false-negative; publication-time
/// `validate_command_list` additionally rejects empty entries.
pub fn text_command(event: &NormalizedEvent, one_of: &[String]) -> bool {
    let command = command_text(event);
    one_of.iter().any(|entry| entry.trim().to_lowercase() == command)
}

/// `text.fold_contains`: folded text contains the needle.
/// The needle is folded here (idempotent on pre-folded input); a needle
/// that folds to empty never matches.
pub fn text_fold_contains(event: &NormalizedEvent, needle: &str) -> bool {
    let folded_needle = fold_text(needle);
    !folded_needle.is_empty()
        && event.text.as_deref().is_some_and(|text| fold_text(text).contains(&folded_needle))
}

/// Validates a `topic.eq` value at publication time.
pub fn validate_topic_value(value: &str) -> Result<(), OpError> {
    if value.is_empty() {
        Err(OpError::EmptyTopicValue)
    } else {
        Ok(())
    }
}

/// `topic.eq`: the event's topic equals the value.
pub fn topic_eq(event: &NormalizedEvent, value: &str) -> bool {
    !value.is_empty() && event.topic_id.as_deref() == Some(value)
}

/// `reply`: the event is a reply to another message.
pub fn reply_present(event: &NormalizedEvent) -> bool {
    event.reply_message_id.is_some()
}

/// `reply.other`: reply to a message by a different, observable user.
/// Anonymous or self replies are an explicit miss, never a guess.
/// Edits retain the observable author/target relationship.
pub fn reply_other(event: &NormalizedEvent) -> bool {
    match (&event.actor, &event.target) {
        (Some(actor), Some(target)) => actor != target,
        _ => false,
    }
}

/// An `interaction` action plan element: initiator, verb, target.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Interaction {
    /// Acting user id.
    pub actor: String,
    /// Normalised command text.
    pub verb: String,
    /// Target (replied-to author) user id.
    pub target: String,
}

/// `interaction`: builds the plan element for `reply.other` command
/// events; `None` for edits, or when actor, target, distinctness or command
/// text is missing. Subscribe to `message.edited` explicitly to react to edits.
pub fn interaction(event: &NormalizedEvent) -> Option<Interaction> {
    if !event_ops_policy::new_interaction_allowed(event.event_kind == "message.edited") {
        return None;
    }
    let actor = event.actor.clone()?;
    let target = event.target.clone()?;
    if actor == target {
        return None;
    }
    let verb = command_text(event);
    if verb.is_empty() {
        return None;
    }
    Some(Interaction { actor, verb, target })
}

/// Whether an event belongs to a predicate/action operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperationKind {
    /// Read-only guard evaluated against the envelope.
    Predicate,
    /// Produces an element of the action plan.
    Action,
}

/// One catalog entry: the single source for schemas, help and `.d.ts`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OperationInfo {
    /// Registry name.
    pub name: &'static str,
    /// Operation version.
    pub version: u32,
    /// Predicate or action.
    pub kind: OperationKind,
    /// Human-readable purpose.
    pub description: &'static str,
    /// Input type summary.
    pub input: &'static str,
    /// Output type summary.
    pub output: &'static str,
    /// Permission class (`readable` = envelope-only, no effects).
    pub permission: &'static str,
    /// Relative evaluation cost class units.
    pub cost: u32,
    /// Minimal JSON example of an event argument list usage.
    pub example: &'static str,
    /// Error text for publication-time validation failures.
    pub error: &'static str,
    /// TypeScript function name in the generated declarations.
    pub ts_name: &'static str,
    /// TypeScript signature in the generated declarations.
    pub ts_signature: &'static str,
}

/// The v1 operation catalog. Order is declaration order in help output.
pub const OPERATIONS: &[OperationInfo] = &[
    OperationInfo {
        name: "text.present",
        version: 1,
        kind: OperationKind::Predicate,
        description: "event carries non-empty text",
        input: "NormalizedEvent",
        output: "boolean",
        permission: "readable",
        cost: 1,
        example: "{\"op\":\"text.present\"}",
        error: "no arguments are accepted",
        ts_name: "textPresent",
        ts_signature: "export declare function textPresent(e: NormalizedEvent): boolean;",
    },
    OperationInfo {
        name: "text.command",
        version: 1,
        kind: OperationKind::Predicate,
        description: "trimmed, lowercased text is one of the given commands",
        input: "{ one_of: string[] }",
        output: "boolean",
        permission: "readable",
        cost: 1,
        example: "{\"op\":\"text.command\",\"one_of\":[\"привет\"]}",
        error: "one_of must be a non-empty array of non-empty strings",
        ts_name: "textCommand",
        ts_signature: "export declare function textCommand(e: NormalizedEvent, oneOf: string[]): \
                       boolean;",
    },
    OperationInfo {
        name: "text.fold_contains",
        version: 1,
        kind: OperationKind::Predicate,
        description: "NFKC-folded, letter-only text contains the folded needle",
        input: "{ needle: string }",
        output: "boolean",
        permission: "readable",
        cost: 2,
        example: "{\"op\":\"text.fold_contains\",\"needle\":\"привет\"}",
        error: "needle must be non-empty after folding",
        ts_name: "textFoldContains",
        ts_signature: "export declare function textFoldContains(e: NormalizedEvent, needle: \
                       string): boolean;",
    },
    OperationInfo {
        name: "topic.eq",
        version: 1,
        kind: OperationKind::Predicate,
        description: "event topic id equals the given value",
        input: "{ value: string }",
        output: "boolean",
        permission: "readable",
        cost: 1,
        example: "{\"op\":\"topic.eq\",\"value\":\"7\"}",
        error: "value must not be empty",
        ts_name: "topicEq",
        ts_signature: "export declare function topicEq(e: NormalizedEvent, value: string): \
                       boolean;",
    },
    OperationInfo {
        name: "reply",
        version: 1,
        kind: OperationKind::Predicate,
        description: "event is a reply to another message",
        input: "NormalizedEvent",
        output: "boolean",
        permission: "readable",
        cost: 1,
        example: "{\"op\":\"reply\"}",
        error: "no arguments are accepted",
        ts_name: "replyPresent",
        ts_signature: "export declare function replyPresent(e: NormalizedEvent): boolean;",
    },
    OperationInfo {
        name: "reply.other",
        version: 1,
        kind: OperationKind::Predicate,
        description: "reply to a message by a different observable user",
        input: "NormalizedEvent",
        output: "boolean",
        permission: "readable",
        cost: 1,
        example: "{\"op\":\"reply.other\"}",
        error: "no arguments are accepted",
        ts_name: "replyOther",
        ts_signature: "export declare function replyOther(e: NormalizedEvent): boolean;",
    },
    OperationInfo {
        name: "interaction",
        version: 1,
        kind: OperationKind::Action,
        description: "new interaction plan element {actor, verb, target} for reply commands (not \
                      edits)",
        input: "NormalizedEvent",
        output: "Interaction | null",
        permission: "readable",
        cost: 1,
        example: "{\"op\":\"interaction\"}",
        error: "no arguments are accepted",
        ts_name: "interaction",
        ts_signature: "export declare function interaction(e: NormalizedEvent): Interaction | \
                       null;",
    },
];

/// The operation catalog.
pub fn operations() -> &'static [OperationInfo] {
    OPERATIONS
}

/// Renders the catalog as human-readable help text.
pub fn help_text() -> String {
    let mut out = String::from("Declarative operations:\n");
    for op in OPERATIONS {
        out.push_str(&format!(
            "- {} v{} ({:?}) — {} [{}; cost {}]\n  input: {} → {}\n  example: {}\n  error: {}\n",
            op.name,
            op.version,
            op.kind,
            op.description,
            op.permission,
            op.cost,
            op.input,
            op.output,
            op.example,
            op.error,
        ));
    }
    out
}

/// Renders the catalog as TypeScript declarations. Deterministic: same
/// catalog in, same bytes out. The checked-in `event_ops.d.ts` asset
/// must equal this output (enforced by test).
pub fn declarations_dts() -> String {
    let mut out = String::from(
        "// Generated from telorite::dispatching::event_ops::operations(). Do not edit by \
         hand.\n// Drift is caught by the event_ops tests.\nexport interface NormalizedEvent \
         {\n\x20 readonly eventKind: string;\n\x20 readonly botId: string;\n\x20 readonly chatId: \
         string;\n\x20 readonly topicId: string | null;\n\x20 readonly eventId: string;\n\x20 \
         readonly messageId: number | null;\n\x20 readonly replyMessageId: number | null;\n\x20 \
         readonly occurredAt: number;\n\x20 readonly receivedAt: number;\n\x20 readonly revision: \
         number | null;\n\x20 readonly actor: string | null;\n\x20 readonly actorViaSenderChat: \
         boolean;\n\x20 readonly target: string | null;\n\x20 readonly text: string | null;\n\x20 \
         readonly caption: string | null;\n\x20 readonly reactionActors: string[];\n}\nexport \
         interface Interaction {\n\x20 readonly actor: string;\n\x20 readonly verb: string;\n\x20 \
         readonly target: string;\n}\n",
    );
    for op in OPERATIONS {
        out.push_str(&format!(
            "// {} v{} ({:?}) — {}\n{}\n",
            op.name, op.version, op.kind, op.description, op.ts_signature
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn event(text: Option<&str>) -> NormalizedEvent {
        NormalizedEvent {
            event_kind: "message.created",
            bot_id: "bot".into(),
            chat_id: "100".into(),
            topic_id: Some("7".into()),
            event_id: "42".into(),
            message_id: Some(5),
            reply_message_id: Some(4),
            occurred_at: 100,
            received_at: 100,
            revision: None,
            actor: Some("1".into()),
            actor_via_sender_chat: false,
            target: Some("2".into()),
            text: text.map(str::to_owned),
            caption: None,
            reaction_actors: Vec::new(),
        }
    }

    #[test]
    fn fold_keeps_letters_and_marks_drops_rest() {
        assert_eq!(fold_text("п р и! В3ет"), "привет");
        assert_eq!(fold_text("Cafe\u{301} ﬁ ＡＢ"), "caféfiab");
        assert_eq!(fold_text(""), "");
    }

    #[test]
    fn fold_needle_rejects_empty_after_folding() {
        assert_eq!(fold_needle("!!!"), Err(OpError::EmptyNeedle));
        assert_eq!(fold_needle("  "), Err(OpError::EmptyNeedle));
        assert_eq!(fold_needle("При Вет"), Ok("привет".into()));
    }

    #[test]
    fn fold_drops_orphan_marks_and_emoji_only_needles() {
        // Heart + variation selector: the selector must not survive alone.
        assert_eq!(fold_needle("\u{2764}\u{FE0F}"), Err(OpError::EmptyNeedle));
        // Keycap digit: digit and enclosing mark both vanish.
        assert_eq!(fold_needle("1\u{FE0F}\u{20E3}"), Err(OpError::EmptyNeedle));
        // A lone combining accent has no base.
        assert_eq!(fold_needle("\u{301}"), Err(OpError::EmptyNeedle));
        // Marks behind a real letter are kept (NFKC composes e + acute).
        assert_eq!(fold_text("e\u{301}!"), "\u{e9}");
    }

    #[test]
    fn fold_marks_require_an_adjacent_real_letter() {
        // Hebrew sheva (Mn) and Devanagari visarga (Mc) can be Alphabetic.
        // An enclosing mark (Me) is also not a base; Sharada signs OE/OOE
        // were added after the previous category table (Unicode 16).
        for mark in ["\u{05b0}", "\u{0903}", "\u{20dd}", "\u{11b60}", "\u{11b61}"] {
            assert_eq!(fold_needle(mark), Err(OpError::EmptyNeedle));
            assert_eq!(fold_text(&format!("a-{mark}")), "a");
            assert_eq!(fold_text(&format!("a{mark}")), format!("a{mark}"));
        }
        // Keep the entire adjacent chain behind a real Hebrew letter.
        assert_eq!(fold_text("\u{05d0}\u{05b0}\u{05b1}"), "\u{05d0}\u{05b0}\u{05b1}");
        assert_eq!(fold_text("при❤️вет"), "привет");
        assert_eq!(fold_text("a1\u{fe0f}\u{20e3}b"), "ab");
    }

    #[test]
    fn prepared_fold_needle_matches_original_hangul() {
        let raw = "\u{1100}-\u{1161}";
        let prepared = fold_needle(raw).unwrap();
        assert_eq!(prepared, "\u{ac00}");
        assert_eq!(fold_text(&prepared), prepared);
        let e = event(Some(raw));
        assert!(text_fold_contains(&e, raw));
        assert!(text_fold_contains(&e, &prepared));
        assert_eq!(text_fold_contains(&e, raw), text_fold_contains(&e, &prepared));
    }

    #[test]
    fn fold_is_idempotent_on_composed_and_filtered_sequences() {
        // Deterministic generated cases exercise adjacency across script,
        // normalization, case, mark and discarded-character boundaries.
        let units = [
            "",
            "A",
            "İ",
            "ẞ",
            "ﬁ",
            "Ａ",
            "й",
            "א",
            "क",
            "\u{1100}",
            "\u{1161}",
            "\u{11a8}",
            "\u{0301}",
            "\u{0323}",
            "\u{05b0}",
            "\u{0903}",
            "\u{20dd}",
            "\u{fe0f}",
            "-",
            " ",
            "7",
            "❤",
            "\u{11b60}",
            "\u{11b61}",
        ];
        for a in units {
            for b in units {
                for c in units {
                    let raw = [a, b, c].concat();
                    let folded = fold_text(&raw);
                    assert_eq!(fold_text(&folded), folded, "raw={raw:?}");
                    let e = event(Some(&raw));
                    if let Ok(prepared) = fold_needle(&raw) {
                        assert_eq!(prepared, folded);
                        assert!(text_fold_contains(&e, &raw), "raw={raw:?}");
                        assert!(text_fold_contains(&e, &prepared), "raw={raw:?}");
                    } else {
                        assert!(folded.is_empty(), "raw={raw:?}");
                        assert!(!text_fold_contains(&e, &raw));
                    }
                }
            }
        }
    }

    #[test]
    fn raw_arguments_are_normalised_inside_predicates() {
        let e = event(Some("п р и! В3ет"));
        assert!(text_fold_contains(&e, "При Вет"));
        assert!(!text_fold_contains(&e, "\u{2764}\u{FE0F}"));
        assert!(text_command(&event(Some(" Привет ")), &["ПрИвЕт".to_owned()]));
        assert!(!topic_eq(&e, ""));
        assert_eq!(validate_topic_value(""), Err(OpError::EmptyTopicValue));
        assert_eq!(validate_topic_value("7"), Ok(()));
    }

    #[test]
    fn dts_interface_matches_normalized_event_fields() {
        let dts = declarations_dts();
        // Field-name parity between the Rust struct and the TS interface:
        // every envelope field must be declared with its TS type.
        for (field, ty) in [
            ("eventKind", "string"),
            ("botId", "string"),
            ("chatId", "string"),
            ("topicId", "string | null"),
            ("eventId", "string"),
            ("messageId", "number | null"),
            ("replyMessageId", "number | null"),
            ("occurredAt", "number"),
            ("receivedAt", "number"),
            ("revision", "number | null"),
            ("actor", "string | null"),
            ("actorViaSenderChat", "boolean"),
            ("target", "string | null"),
            ("text", "string | null"),
            ("caption", "string | null"),
            ("reactionActors", "string[]"),
        ] {
            assert!(dts.contains(&format!("readonly {field}: {ty};")), "{field}");
        }
    }

    #[test]
    fn ops_match_bundle_semantics() {
        let e = event(Some(" Пожать руку "));
        assert!(text_present(&e));
        assert!(!text_present(&event(Some(""))));
        assert!(!text_present(&event(None)));
        let commands = validate_command_list(&["пожать руку".into(), "Похвалить".into()])
            .expect("valid commands");
        assert!(text_command(&e, &commands));
        assert!(reply_other(&e));
        assert!(reply_present(&e));
        assert!(topic_eq(&e, "7"));
        assert!(!topic_eq(&e, "8"));
        let interaction = interaction(&e).expect("interaction");
        assert_eq!(
            interaction,
            Interaction {
                actor: "1".into(), verb: "пожать руку".into(), target: "2".into()
            }
        );
        assert!(text_fold_contains(&event(Some("п р и! В3ет")), "привет"));
    }

    #[test]
    fn anonymous_and_self_replies_miss_explicitly() {
        let mut anon = event(Some("похвалить"));
        anon.actor = None;
        anon.actor_via_sender_chat = true;
        assert!(!reply_other(&anon));
        assert_eq!(interaction(&anon), None);

        let mut self_reply = event(Some("похвалить"));
        self_reply.target = Some("1".into());
        assert!(!reply_other(&self_reply));
        assert_eq!(interaction(&self_reply), None);

        let mut no_target = event(Some("похвалить"));
        no_target.target = None;
        assert!(!reply_other(&no_target));
    }

    #[test]
    fn command_list_validation() {
        assert_eq!(validate_command_list(&[]), Err(OpError::EmptyCommandList));
        assert_eq!(validate_command_list(&["  ".into()]), Err(OpError::EmptyCommandList));
        assert_eq!(
            validate_command_list(&[" Привет ".into()]).expect("ok"),
            vec!["привет".to_owned()]
        );
    }

    #[test]
    fn catalog_is_consistent_and_dts_matches_asset() {
        let names: Vec<&str> = operations().iter().map(|op| op.name).collect();
        let unique: std::collections::BTreeSet<&&str> = names.iter().collect();
        assert_eq!(names.len(), unique.len(), "operation names must be unique");
        for op in operations() {
            assert!(!op.description.is_empty());
            assert!(!op.ts_signature.is_empty());
            assert!(help_text().contains(op.name));
        }
        assert_eq!(declarations_dts(), include_str!("event_ops.d.ts"));
    }

    #[test]
    fn from_update_covers_message_edit_reply_topic_anon_member_and_reactions() {
        // Regular message with reply & forum topic.
        let msg_update: Update = serde_json::from_str(
            r#"{
              "update_id": 1001,
              "message": {
                "message_id": 55,
                "date": 1700000000,
                "message_thread_id": 7,
                "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                "from": {"id": 11, "is_bot": false, "first_name": "Alice"},
                "reply_to_message": {
                  "message_id": 54,
                  "date": 1699999900,
                  "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                  "from": {"id": 22, "is_bot": false, "first_name": "Bob"},
                  "text": "orig"
                },
                "text": " Пожать руку "
              }
            }"#,
        )
        .expect("message update json");
        let ev = NormalizedEvent::from_update(&msg_update, "bot-99", 1700000001).expect("ev");
        assert_eq!(ev.event_kind, "message.created");
        assert_eq!(ev.bot_id, "bot-99");
        assert_eq!(ev.chat_id, "-100123");
        assert_eq!(ev.topic_id.as_deref(), Some("7"));
        assert_eq!(ev.event_id, "1001");
        assert_eq!(ev.message_id, Some(55));
        assert_eq!(ev.reply_message_id, Some(54));
        assert_eq!(ev.actor.as_deref(), Some("11"));
        assert_eq!(ev.target.as_deref(), Some("22"));
        assert!(!ev.actor_via_sender_chat);
        assert!(reply_other(&ev));
        assert_eq!(
            interaction(&ev),
            Some(Interaction {
                actor: "11".into(),
                verb: "пожать руку".into(),
                target: "22".into(),
            })
        );

        // Same message_id in another chat stays isolated by chat_id.
        let other_chat: Update = serde_json::from_str(
            r#"{
              "update_id": 1002,
              "message": {
                "message_id": 55,
                "date": 1700000005,
                "chat": {"id": -100999, "type": "supergroup", "title": "Other"},
                "from": {"id": 11, "is_bot": false, "first_name": "Alice"},
                "text": "hi"
              }
            }"#,
        )
        .expect("other chat json");
        let ev2 = NormalizedEvent::from_update(&other_chat, "bot-99", 1700000006).expect("ev2");
        assert_eq!(ev2.message_id, ev.message_id);
        assert_ne!(ev2.chat_id, ev.chat_id);

        // Edited message keeps revision.
        let edited: Update = serde_json::from_str(
            r#"{
              "update_id": 1003,
              "edited_message": {
                "message_id": 55,
                "date": 1700000000,
                "edit_date": 1700000010,
                "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                "from": {"id": 11, "is_bot": false, "first_name": "Alice"},
                "text": "updated"
              }
            }"#,
        )
        .expect("edited json");
        let ev_ed = NormalizedEvent::from_update(&edited, "bot-99", 1700000011).expect("ev_ed");
        assert_eq!(ev_ed.event_kind, "message.edited");
        assert_eq!(ev_ed.revision, Some(1700000010));
        // Edits occur at edit time, not at original send time.
        assert_eq!(ev_ed.occurred_at, 1700000010);
        // `message.created` never carries a revision, even with edit_date.
        assert_eq!(ev.revision, None);

        // Self-reply: preserve the author, but do not create an interaction.
        let self_reply: Update = serde_json::from_str(
            r#"{
              "update_id": 1006,
              "message": {
                "message_id": 56,
                "date": 1700000020,
                "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                "from": {"id": 11, "is_bot": false, "first_name": "Alice"},
                "reply_to_message": {
                  "message_id": 55,
                  "date": 1700000000,
                  "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                  "from": {"id": 11, "is_bot": false, "first_name": "Alice"},
                  "text": "mine"
                },
                "text": "note to self"
              }
            }"#,
        )
        .expect("self reply json");
        let ev_self =
            NormalizedEvent::from_update(&self_reply, "bot-99", 1700000021).expect("ev_self");
        assert_eq!(ev_self.actor.as_deref(), Some("11"));
        assert_eq!(ev_self.target.as_deref(), Some("11"));
        assert!(!reply_other(&ev_self));
        assert!(interaction(&ev_self).is_none());

        // Anonymous sender_chat message never invents actor.
        let anon: Update = serde_json::from_str(
            r#"{
              "update_id": 1004,
              "message": {
                "message_id": 56,
                "date": 1700000020,
                "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                "sender_chat": {"id": -100777, "type": "channel", "title": "Anon"},
                "reply_to_message": {
                  "message_id": 54,
                  "date": 1699999900,
                  "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                  "from": {"id": 22, "is_bot": false, "first_name": "Bob"},
                  "text": "orig"
                },
                "text": "похвалить"
              }
            }"#,
        )
        .expect("anon json");
        let ev_anon = NormalizedEvent::from_update(&anon, "bot-99", 1700000021).expect("ev_anon");
        assert_eq!(ev_anon.actor, None);
        assert!(ev_anon.actor_via_sender_chat);
        assert!(!reply_other(&ev_anon));
        assert_eq!(interaction(&ev_anon), None);

        // ChatMember joined / left / non-transition.
        let join: Update = serde_json::from_str(
            r#"{
              "update_id": 1005,
              "chat_member": {
                "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                "from": {"id": 99, "is_bot": false, "first_name": "Inviter"},
                "date": 1700000030,
                "old_chat_member": {"status": "left", "user": {"id": 33, "is_bot": false, "first_name": "New"}},
                "new_chat_member": {"status": "member", "user": {"id": 33, "is_bot": false, "first_name": "New"}}
              }
            }"#,
        )
        .expect("join json");
        let ev_join = NormalizedEvent::from_update(&join, "bot-99", 1700000031).expect("ev_join");
        assert_eq!(ev_join.event_kind, "member.joined");
        assert_eq!(ev_join.actor.as_deref(), Some("33"), "actor must be subject, not inviter");

        let leave: Update = serde_json::from_str(
            r#"{
              "update_id": 1006,
              "chat_member": {
                "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                "from": {"id": 33, "is_bot": false, "first_name": "New"},
                "date": 1700000040,
                "old_chat_member": {"status": "member", "user": {"id": 33, "is_bot": false, "first_name": "New"}},
                "new_chat_member": {"status": "left", "user": {"id": 33, "is_bot": false, "first_name": "New"}}
              }
            }"#,
        )
        .expect("leave json");
        assert_eq!(
            NormalizedEvent::from_update(&leave, "bot-99", 1700000041).map(|e| e.event_kind),
            Some("member.left")
        );

        let promo: Update = serde_json::from_str(
            r#"{
              "update_id": 1007,
              "chat_member": {
                "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                "from": {"id": 1, "is_bot": false, "first_name": "Owner"},
                "date": 1700000050,
                "old_chat_member": {"status": "member", "user": {"id": 33, "is_bot": false, "first_name": "New"}},
                "new_chat_member": {"status": "administrator", "user": {"id": 33, "is_bot": false, "first_name": "New"}, "can_be_edited": false, "is_anonymous": false, "can_manage_chat": true, "can_delete_messages": false, "can_manage_video_chats": false, "can_restrict_members": false, "can_promote_members": false, "can_change_info": false, "can_invite_users": false, "can_post_stories": false, "can_edit_stories": false, "can_delete_stories": false}
              }
            }"#,
        )
        .expect("promo json");
        assert!(NormalizedEvent::from_update(&promo, "bot-99", 1700000051).is_none());

        // MyChatMember ignored.
        let my_cm: Update = serde_json::from_str(
            r#"{
              "update_id": 1008,
              "my_chat_member": {
                "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                "from": {"id": 1, "is_bot": false, "first_name": "Owner"},
                "date": 1700000060,
                "old_chat_member": {"status": "left", "user": {"id": 999, "is_bot": true, "first_name": "Bot"}},
                "new_chat_member": {"status": "member", "user": {"id": 999, "is_bot": true, "first_name": "Bot"}}
              }
            }"#,
        )
        .expect("my_chat_member json");
        assert!(NormalizedEvent::from_update(&my_cm, "bot-99", 1700000061).is_none());

        // User reaction vs anonymous count aggregate.
        let react: Update = serde_json::from_str(
            r#"{
              "update_id": 1009,
              "message_reaction": {
                "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                "message_id": 55,
                "user": {"id": 44, "is_bot": false, "first_name": "Fan"},
                "date": 1700000070,
                "old_reaction": [],
                "new_reaction": [{"type": "emoji", "emoji": "👍"}]
              }
            }"#,
        )
        .expect("reaction json");
        let ev_r = NormalizedEvent::from_update(&react, "bot-99", 1700000071).expect("ev_r");
        assert_eq!(ev_r.event_kind, "reaction.changed");
        assert_eq!(ev_r.actor.as_deref(), Some("44"));
        assert_eq!(ev_r.reaction_actors, vec!["44".to_owned()]);

        let react_count: Update = serde_json::from_str(
            r#"{
              "update_id": 1010,
              "message_reaction_count": {
                "chat": {"id": -100123, "type": "supergroup", "title": "G"},
                "message_id": 55,
                "date": 1700000080,
                "reactions": [{"type": {"type": "emoji", "emoji": "👍"}, "total_count": 10}]
              }
            }"#,
        )
        .expect("reaction count json");
        let ev_rc =
            NormalizedEvent::from_update(&react_count, "bot-99", 1700000081).expect("ev_rc");
        assert_eq!(ev_rc.event_kind, "reaction.changed");
        assert_eq!(ev_rc.actor, None);
        assert!(ev_rc.reaction_actors.is_empty());
    }
}
