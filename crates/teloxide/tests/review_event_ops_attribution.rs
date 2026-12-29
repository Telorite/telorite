#![cfg(feature = "event-ops")]

use serde_json::{json, Value};
use telorite::{dispatching::event_ops::*, types::Update};

fn message(id: i32, as_chat: bool) -> Value {
    let chat = json!({"id":-1001234567890_i64,"type":"supergroup","title":"Fixture"});
    let mut msg = json!({"message_id":id,"date":1700000000,"chat":chat,
        "from":{"id":17,"is_bot":false,"first_name":"User"},"text":"thanks"});
    if as_chat {
        msg["sender_chat"] = chat;
        msg["from"] = json!({"id":1087968824,"is_bot":true,"first_name":"Group","username":"GroupAnonymousBot"});
    }
    msg
}

fn event(msg: Value) -> NormalizedEvent {
    let update: Update = serde_json::from_value(json!({"update_id":42,"message":msg})).unwrap();
    NormalizedEvent::from_update(&update, "123", 1700000001).unwrap()
}

#[test]
fn edited_sender_chat_takes_precedence_over_compatibility_user() {
    let mut edited = message(1, true);
    edited["edit_date"] = json!(1700000002);
    let update: Update =
        serde_json::from_value(json!({"update_id":43,"edited_message":edited})).unwrap();
    let ev = NormalizedEvent::from_update(&update, "123", 1700000003).unwrap();
    assert_eq!(ev.event_kind, "message.edited");
    assert_eq!(ev.revision, Some(1700000002));
    assert_eq!((ev.actor, ev.actor_via_sender_chat), (None, true));
}

#[test]
fn sender_chat_without_compatibility_user_is_still_anonymous() {
    let mut msg = message(1, true);
    msg.as_object_mut().unwrap().remove("from");
    let ev = event(msg.clone());
    assert_eq!((ev.actor, ev.actor_via_sender_chat), (None, true));

    msg.as_object_mut().unwrap().remove("sender_chat");
    let ev = event(msg);
    assert_eq!((ev.actor, ev.actor_via_sender_chat), (None, false));
}

#[test]
fn anonymous_reply_to_real_user_cannot_create_interaction() {
    let mut msg = message(2, true);
    msg["reply_to_message"] = message(1, false);
    let ev = event(msg);
    assert!(ev.actor.is_none());
    assert!(ev.actor_via_sender_chat);
    assert_eq!(ev.target.as_deref(), Some("17"));
    assert_eq!(ev.reply_message_id, Some(1));
    assert!(reply_present(&ev));
    assert!(!reply_other(&ev));
    assert!(interaction(&ev).is_none());
}

#[test]
fn reply_to_sender_chat_without_compatibility_from_keeps_reference() {
    let mut msg = message(2, false);
    let mut reply = message(1, true);
    reply.as_object_mut().unwrap().remove("from");
    msg["reply_to_message"] = reply;
    let ev = event(msg);
    assert_eq!(ev.actor.as_deref(), Some("17"));
    assert_eq!(ev.reply_message_id, Some(1));
    assert!(reply_present(&ev));
    assert!(ev.target.is_none() && !reply_other(&ev) && interaction(&ev).is_none());
}

#[test]
fn edited_reply_to_sender_chat_has_no_user_interaction() {
    let mut msg = message(2, false);
    msg["edit_date"] = json!(1700000002);
    msg["reply_to_message"] = message(1, true);
    let update: Update =
        serde_json::from_value(json!({"update_id":43,"edited_message":msg})).unwrap();
    let ev = NormalizedEvent::from_update(&update, "123", 1700000003).unwrap();
    assert_eq!(ev.event_kind, "message.edited");
    assert_eq!(ev.revision, Some(1700000002));
    assert_eq!(ev.actor.as_deref(), Some("17"));
    assert_eq!(ev.reply_message_id, Some(1));
    assert!(reply_present(&ev));
    assert!(ev.target.is_none() && !reply_other(&ev) && interaction(&ev).is_none());
}

#[test]
fn edit_keeps_reply_relationship_without_creating_another_interaction() {
    let mut msg = message(2, false);
    let mut original_reply = message(1, false);
    original_reply["from"]["id"] = json!(18);
    msg["reply_to_message"] = original_reply;
    let created = event(msg.clone());
    assert_eq!(created.event_kind, "message.created");
    assert!(reply_other(&created));
    assert_eq!(
        interaction(&created),
        Some(Interaction { actor: "17".into(), verb: "thanks".into(), target: "18".into() })
    );

    msg["edit_date"] = json!(1700000002);
    msg["text"] = json!("edited thanks");
    let update: Update =
        serde_json::from_value(json!({"update_id":43,"edited_message":msg})).unwrap();
    let edited = NormalizedEvent::from_update(&update, "123", 1700000003).unwrap();
    assert_eq!(edited.event_kind, "message.edited");
    assert_eq!(edited.revision, Some(1700000002));
    assert_eq!(edited.actor, created.actor);
    assert_eq!(edited.target, created.target);
    assert_eq!(edited.reply_message_id, created.reply_message_id);
    assert!(reply_present(&edited));
    assert!(reply_other(&edited));
    assert_eq!(edited.text.as_deref(), Some("edited thanks"));
    assert!(interaction(&edited).is_none());
}

#[test]
fn channel_posts_remain_outside_v1_subscriptions() {
    let mut msg = message(1, true);
    let channel = json!({"id":-1001234567890_i64,"type":"channel","title":"Fixture"});
    msg["chat"] = channel.clone();
    msg["sender_chat"] = channel;
    msg.as_object_mut().unwrap().remove("from");
    let update: Update =
        serde_json::from_value(json!({"update_id":42,"channel_post":msg.clone()})).unwrap();
    assert!(NormalizedEvent::from_update(&update, "123", 1700000001).is_none());

    msg["edit_date"] = json!(1700000002);
    let update: Update =
        serde_json::from_value(json!({"update_id":43,"edited_channel_post":msg})).unwrap();
    assert!(NormalizedEvent::from_update(&update, "123", 1700000003).is_none());
}
