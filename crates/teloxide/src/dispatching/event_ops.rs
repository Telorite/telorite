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

use crate::types::{
    ChatMemberKind, Message, Update, UpdateKind,
};
use unicode_general_category::{GeneralCategory, get_general_category};
use unicode_normalization::UnicodeNormalization;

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
    /// Acting user id as a string. `None` for anonymous senders
    /// (sender-chat posts, channel posts, anonymous aggregates) —
    /// operations needing a user miss explicitly instead of guessing.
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

fn message_event(
    event_kind: &'static str,
    update_id: i64,
    bot_id: &str,
    received_at: i64,
    message: &Message,
) -> NormalizedEvent {
    let reply = message.reply_to_message();
    NormalizedEvent {
        event_kind,
        bot_id: bot_id.to_owned(),
        chat_id: message.chat.id.0.to_string(),
        topic_id: message
            .thread_id
            .map(|thread| i64::from(thread.0.0).to_string())
            .or_else(|| {
                message
                    .direct_messages_topic
                    .as_ref()
                    .map(|topic| topic.topic_id.0.to_string())
            }),
        event_id: update_id.to_string(),
        message_id: Some(i64::from(message.id.0)),
        reply_message_id: reply.map(|r| i64::from(r.id.0)),
        occurred_at: message.date.as_second(),
        received_at,
        revision: message.edit_date().map(|date| date.as_second()),
        actor: message.from.as_ref().map(|user| user_id_string(user.id.0)),
        actor_via_sender_chat: message.from.is_none() && message.sender_chat.is_some(),
        target: reply
            .and_then(|r| r.from.as_ref())
            .map(|user| user_id_string(user.id.0)),
        text: message.text().map(str::to_owned),
        caption: message.caption().map(str::to_owned),
        reaction_actors: Vec::new(),
    }
}

fn member_is_present(kind: &ChatMemberKind) -> bool {
    match kind {
        ChatMemberKind::Owner(_)
        | ChatMemberKind::Administrator(_)
        | ChatMemberKind::Member(_) => true,
        ChatMemberKind::Restricted(restricted) => restricted.is_member,
        ChatMemberKind::Left | ChatMemberKind::Banned(_) => false,
    }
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
            UpdateKind::Message(message)
            | UpdateKind::ChannelPost(message)
            | UpdateKind::GuestMessage(message)
            | UpdateKind::BusinessMessage(message) => {
                Some(message_event("message.created", update_id, bot_id, received_at, message))
            }
            UpdateKind::EditedMessage(message)
            | UpdateKind::EditedChannelPost(message)
            | UpdateKind::EditedBusinessMessage(message) => {
                Some(message_event("message.edited", update_id, bot_id, received_at, message))
            }
            UpdateKind::ChatMember(updated) => {
                let was_present = member_is_present(&updated.old_chat_member.kind);
                let is_present = member_is_present(&updated.new_chat_member.kind);
                let event_kind = match (was_present, is_present) {
                    (false, true) => "member.joined",
                    (true, false) => "member.left",
                    _ => return None,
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
                    actor: actor_user.map(|user| user_id_string(user.id.0)),
                    actor_via_sender_chat: actor_user.is_none() && updated.chat().is_some(),
                    target: None,
                    text: None,
                    caption: None,
                    reaction_actors: actor_user
                        .map(|user| vec![user_id_string(user.id.0)])
                        .unwrap_or_default(),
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
}

impl std::fmt::Display for OpError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OpError::EmptyNeedle => f.write_str("needle is empty after folding"),
            OpError::EmptyCommandList => f.write_str("command list has no usable entries"),
        }
    }
}

impl std::error::Error for OpError {}

/// Folds text for comparison: NFKC, lowercase, keeping only Unicode
/// letters and combining marks. Digits, spaces and punctuation vanish,
/// so `"п р и! В3ет"` folds to `"привет"`. This is a comparison
/// normalization only — the original text is never rewritten.
pub fn fold_text(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for ch in text.nfkc() {
        for lowered in ch.to_lowercase() {
            if lowered.is_alphabetic()
                || matches!(
                    get_general_category(lowered),
                    GeneralCategory::NonspacingMark
                        | GeneralCategory::SpacingMark
                        | GeneralCategory::EnclosingMark
                )
            {
                out.push(lowered);
            }
        }
    }
    out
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

/// `text.present`: a non-empty text is observable.
pub fn text_present(event: &NormalizedEvent) -> bool {
    event.text.as_deref().is_some_and(|text| !text.is_empty())
}

/// `text.command`: normalised command text is in the validated list.
pub fn text_command(event: &NormalizedEvent, normalized_one_of: &[String]) -> bool {
    normalized_one_of.iter().any(|entry| entry == &command_text(event))
}

/// `text.fold_contains`: folded text contains the folded needle.
pub fn text_fold_contains(event: &NormalizedEvent, folded_needle: &str) -> bool {
    event
        .text
        .as_deref()
        .is_some_and(|text| fold_text(text).contains(folded_needle))
}

/// `topic.eq`: the event's topic equals the value.
pub fn topic_eq(event: &NormalizedEvent, value: &str) -> bool {
    event.topic_id.as_deref() == Some(value)
}

/// `reply`: the event is a reply to another message.
pub fn reply_present(event: &NormalizedEvent) -> bool {
    event.reply_message_id.is_some()
}

/// `reply.other`: reply to a message by a different, observable user.
/// Anonymous or self replies are an explicit miss, never a guess.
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
/// events; `None` when actor, target, or their distinctness is missing.
pub fn interaction(event: &NormalizedEvent) -> Option<Interaction> {
    let actor = event.actor.clone()?;
    let target = event.target.clone()?;
    if actor == target {
        return None;
    }
    Some(Interaction { actor, verb: command_text(event), target })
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
        ts_signature:
            "export declare function textCommand(e: NormalizedEvent, oneOf: string[]): boolean;",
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
        ts_signature:
            "export declare function textFoldContains(e: NormalizedEvent, needle: string): boolean;",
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
        ts_signature:
            "export declare function topicEq(e: NormalizedEvent, value: string): boolean;",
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
        description: "interaction plan element {actor, verb, target} for reply commands",
        input: "NormalizedEvent",
        output: "Interaction | null",
        permission: "readable",
        cost: 1,
        example: "{\"op\":\"interaction\"}",
        error: "no arguments are accepted",
        ts_name: "interaction",
        ts_signature:
            "export declare function interaction(e: NormalizedEvent): Interaction | null;",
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
        "// Generated from telorite::dispatching::event_ops::operations(). Do not edit by hand.\n\
         // Drift is caught by the event_ops tests.\n\
         export interface NormalizedEvent {\n\
         \x20 readonly eventKind: string;\n\
         \x20 readonly botId: string;\n\
         \x20 readonly chatId: string;\n\
         \x20 readonly topicId: string | null;\n\
         \x20 readonly eventId: string;\n\
         \x20 readonly messageId: number | null;\n\
         \x20 readonly replyMessageId: number | null;\n\
         \x20 readonly occurredAt: number;\n\
         \x20 readonly receivedAt: number;\n\
         \x20 readonly revision: number | null;\n\
         \x20 readonly actor: string | null;\n\
         \x20 readonly actorViaSenderChat: boolean;\n\
         \x20 readonly target: string | null;\n\
         \x20 readonly text: string | null;\n\
         \x20 readonly caption: string | null;\n\
         \x20 readonly reactionActors: string[];\n\
         }\n\
         export interface Interaction {\n\
         \x20 readonly actor: string;\n\
         \x20 readonly verb: string;\n\
         \x20 readonly target: string;\n\
         }\n",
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
            Interaction { actor: "1".into(), verb: "пожать руку".into(), target: "2".into() }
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
        assert_eq!(
            validate_command_list(&["  ".into()]),
            Err(OpError::EmptyCommandList)
        );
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
        let ev_rc = NormalizedEvent::from_update(&react_count, "bot-99", 1700000081).expect("ev_rc");
        assert_eq!(ev_rc.event_kind, "reaction.changed");
        assert_eq!(ev_rc.actor, None);
        assert!(ev_rc.reaction_actors.is_empty());
    }
}
