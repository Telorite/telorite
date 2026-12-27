#![cfg(feature = "event-ops")]

use serde_json::{Value, json};
use telorite::{dispatching::event_ops::*, types::Update};

fn message(id: i32, as_chat: bool) -> Value {
    let chat = json!({"id":-1001234567890_i64,"type":"supergroup","title":"Fixture"});
    let mut m = json!({"message_id":id, "date":1700000000, "chat":chat,
        "from":{"id":17,"is_bot":false,"first_name":"User"}, "text":"thanks"});
    if as_chat {
        m["sender_chat"] = chat;
        m["from"] = json!({"id":1087968824,"is_bot":true,"first_name":"Group","username":"GroupAnonymousBot"});
    }
    m
}
fn event(msg: Value) -> NormalizedEvent {
    let update: Update = serde_json::from_value(json!({"update_id":42,"message":msg})).unwrap();
    NormalizedEvent::from_update(&update, "123", 1700000001).unwrap()
}

#[test]
fn sender_chat_takes_precedence_over_compatibility_user() {
    let ev = event(message(1, true));
    assert_eq!((ev.actor, ev.actor_via_sender_chat), (None, true));
}
#[test]
fn reply_to_sender_chat_has_no_user_interaction() {
    let mut msg = message(2, false);
    msg["reply_to_message"] = message(1, true);
    let ev = event(msg);
    assert!(reply_present(&ev));
    assert!(
        !reply_other(&ev) && interaction(&ev).is_none() && ev.target.is_none(),
        "{:?}",
        interaction(&ev)
    );
}
#[test]
fn orphan_alphabetic_combining_mark_is_rejected() {
    // U+05B0 HEBREW POINT SHEVA is both Alphabetic and a NonspacingMark.
    assert_eq!(fold_needle("\u{05b0}"), Err(OpError::EmptyNeedle));
}
#[test]
fn prevalidated_needle_matches_the_same_text() {
    // Removing the hyphen joins two Hangul Jamo that NFKC can compose.
    let raw = "\u{1100}-\u{1161}";
    let mut msg = message(1, false);
    msg["text"] = json!(raw);
    let ev = event(msg);
    assert!(text_fold_contains(&ev, raw));
    let prepared = fold_needle(raw).unwrap();
    assert!(text_fold_contains(&ev, &prepared), "{prepared:?} -> {:?}", fold_text(&prepared));
}
#[test]
fn dropped_emoji_does_not_leave_selector() {
    assert_eq!(fold_text("при❤️вет"), "привет");
}
#[test]
fn ordinary_reply_keeps_both_users() {
    let mut msg = message(2, false);
    msg["reply_to_message"] = message(1, false);
    msg["reply_to_message"]["from"]["id"] = json!(18);
    let ev = event(msg);
    assert_eq!(ev.actor.as_deref(), Some("17"));
    assert_eq!(ev.target.as_deref(), Some("18"));
    assert!(reply_other(&ev) && interaction(&ev).is_some());
}
#[test]
fn self_reply_keeps_target_without_interaction() {
    let mut msg = message(2, false);
    msg["reply_to_message"] = message(1, false);
    let ev = event(msg);
    assert_eq!(ev.reply_message_id, Some(1));
    assert_eq!(ev.target.as_deref(), Some("17"));
    assert!(!reply_other(&ev) && interaction(&ev).is_none());
}
