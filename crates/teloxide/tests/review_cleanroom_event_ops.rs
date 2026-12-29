#![cfg(feature = "event-ops")]

//! Oracle fixtures were generated independently from Telegram and Unicode docs.
//! No expectations are derived from the implementation under test.
use serde_json::Value;
use telorite::{dispatching::event_ops::*, types::Update};

fn user(value: &Value) -> Option<String> {
    value.get("user").and_then(Value::as_u64).map(|id| id.to_string())
}

#[test]
fn cleanroom_telegram_identity_matrix() {
    let mut count = 0;
    let mut unsupported = 0;
    let mut checked = 0;
    let mut edits = 0;
    let mut distinct_edits = 0;
    for line in include_str!("fixtures/cleanroom/telegram.jsonl").lines() {
        let row: Value = serde_json::from_str(line).unwrap();
        let id = row["case_id"].as_str().unwrap();
        let input = &row["input"];
        let expected = &row["expected"];
        let update: Update =
            serde_json::from_value(input.clone()).unwrap_or_else(|e| panic!("{id}: {e}"));
        let kind =
            input.as_object().unwrap().keys().find(|k| k.as_str() != "update_id").unwrap().as_str();
        let body = &input[kind];
        let event = NormalizedEvent::from_update(&update, "synthetic", 0);
        count += 1;
        // v1's documented subscription does not include these update kinds.
        if matches!(kind, "channel_post" | "edited_channel_post" | "my_chat_member") {
            assert!(event.is_none(), "{id}: subscription changed; review the independent mapping");
            unsupported += 1;
            continue;
        }
        let e = event.unwrap_or_else(|| panic!("{id}: supported event not normalized"));
        // Fixture identity roles come from the frozen independent oracle.
        // Envelope fields come from the public Telegram / NormalizedEvent
        // contract, not the implementation. A zero wire ID is still observable
        // but the independent durable key deliberately excludes it.
        let message = matches!(kind, "message" | "edited_message");
        let edited = kind == "edited_message";
        let event_kind = match kind {
            "message" => "message.created",
            "edited_message" => "message.edited",
            // The frozen fixture's two membership transitions are joins.
            "chat_member" => {
                assert_eq!(body["old_chat_member"]["status"], "left", "{id}");
                assert_eq!(body["new_chat_member"]["status"], "member", "{id}");
                "member.joined"
            }
            "message_reaction" | "message_reaction_count" => "reaction.changed",
            _ => panic!("{id}: missing supported event contract"),
        };
        let revision = if edited { body["edit_date"].as_i64() } else { None };
        let text = if message { body["text"].as_str().map(str::to_owned) } else { None };
        let caption = if message { body["caption"].as_str().map(str::to_owned) } else { None };
        let reply_id = if message { body["reply_to_message"]["message_id"].as_i64() } else { None };
        assert_eq!(e.event_kind, event_kind, "{id}: event kind");
        assert_eq!(e.bot_id, "synthetic", "{id}: bot");
        assert_eq!(e.event_id, input["update_id"].as_u64().unwrap().to_string(), "{id}: event id");
        assert_eq!(e.chat_id, body["chat"]["id"].as_i64().unwrap().to_string(), "{id}: chat");
        assert_eq!(e.message_id, body["message_id"].as_i64(), "{id}: wire message id");
        assert_eq!(e.reply_message_id, reply_id, "{id}: reply id");
        assert_eq!(
            e.topic_id,
            body["message_thread_id"].as_i64().map(|n| n.to_string()),
            "{id}: topic"
        );
        assert_eq!(e.revision, revision, "{id}: revision");
        assert_eq!(
            e.occurred_at,
            revision.unwrap_or_else(|| body["date"].as_i64().unwrap()),
            "{id}: time"
        );
        assert_eq!(e.received_at, 0, "{id}: received time");
        assert_eq!(e.text, text, "{id}: text");
        assert_eq!(e.caption, caption, "{id}: caption");
        checked += 12;

        let via_chat = if message {
            expected["author"].get("chat").is_some()
        } else {
            expected["actor"].get("chat").is_some()
        };
        let actor = if kind == "chat_member" {
            // Frozen oracle distinguishes performer and subject; the public
            // Telorite member event contract intentionally projects subject.
            user(&expected["target"])
        } else if edited {
            // Approved public projection: the observed original author is the
            // actor for an edit. The independent oracle's editor remains unknown.
            user(&expected["author"])
        } else {
            user(&expected["actor"])
        };
        let target = if message { user(&expected["target"]) } else { None };
        assert_eq!(e.actor_via_sender_chat, via_chat, "{id}: sender-chat role");
        assert_eq!(e.target, target, "{id}: reply target");
        assert_eq!(
            e.reaction_actors,
            if kind == "message_reaction" {
                actor.clone().into_iter().collect::<Vec<_>>()
            } else {
                vec![]
            },
            "{id}: reaction roles"
        );
        assert_eq!(reply_present(&e), reply_id.is_some(), "{id}: reply present");
        checked += 4;

        assert_eq!(e.actor, actor, "{id}: actor");
        checked += 1;
        if edited {
            edits += 1;
            let other = matches!((&actor, &target), (Some(a), Some(t)) if a != t);
            distinct_edits += usize::from(other);
            assert_eq!(reply_other(&e), other, "{id}: edited reply relationship");
            assert!(interaction(&e).is_none(), "{id}: edit cannot create a new interaction");
            checked += 2;
        } else {
            let other = kind == "message"
                && expected["personal_reply"].as_array().is_some_and(|p| p[0] != p[1]);
            assert_eq!(reply_other(&e), other, "{id}: distinct user reply");
            let expected_interaction = if other {
                let edge = expected["personal_reply"].as_array().unwrap();
                // Every positive frozen edge carries literal text "synthetic".
                assert_eq!(body["text"], "synthetic", "{id}: fixture text");
                Some(Interaction {
                    actor: edge[0].as_u64().unwrap().to_string(),
                    target: edge[1].as_u64().unwrap().to_string(),
                    verb: "synthetic".into(),
                })
            } else {
                None
            };
            assert_eq!(interaction(&e), expected_interaction, "{id}: interaction plan");
            checked += 2;
        }
    }
    assert_eq!(count, 102);
    assert_eq!(unsupported, 5);
    assert_eq!(edits, 42, "all supported edit rows");
    assert_eq!(distinct_edits, 6, "edited known distinct author/target rows");
    assert_eq!(checked, 97 * 19, "independent field assertion inventory");
}

// These optional fields are absent from the existing frozen identity corpus.
#[test]
fn cleanroom_typed_identity_nonempty_optional_fields() {
    let update: Update = serde_json::from_value(serde_json::json!({
        "update_id": 421,
        "message": {
            "message_id": 99, "message_thread_id": 7, "is_topic_message": true,
            "date": 1234, "chat": {"id": -1000000000123_i64, "type":"supergroup", "title":"fixture", "is_forum":true},
            "from": {"id":4294967297_u64,"is_bot":false,"first_name":"fixture"},
            "photo":[{"file_id":"fixture","file_unique_id":"unique","width":1,"height":1}],
            "caption":"fixture caption",
            "reply_to_message":{
                "message_id":98,"date":1233,"chat":{"id":-1000000000123_i64,"type":"supergroup","title":"fixture","is_forum":true},
                "from":{"id":41,"is_bot":false,"first_name":"fixture"},"text":"fixture"
            }
        }
    })).unwrap();
    let event = NormalizedEvent::from_update(&update, "another-bot", 5678).unwrap();
    assert_eq!(
        event,
        NormalizedEvent {
            event_kind: "message.created",
            bot_id: "another-bot".into(),
            chat_id: "-1000000000123".into(),
            topic_id: Some("7".into()),
            event_id: "421".into(),
            message_id: Some(99),
            reply_message_id: Some(98),
            occurred_at: 1234,
            received_at: 5678,
            revision: None,
            actor: Some("4294967297".into()),
            actor_via_sender_chat: false,
            target: Some("41".into()),
            text: None,
            caption: Some("fixture caption".into()),
            reaction_actors: Vec::new(),
        }
    );
    assert!(reply_present(&event));
    assert!(reply_other(&event));
    assert!(interaction(&event).is_none(), "caption alone is not command text");
}

fn keyword_event(haystack: &str) -> NormalizedEvent {
    NormalizedEvent {
        event_kind: "message.created",
        bot_id: "synthetic".into(),
        chat_id: "1".into(),
        topic_id: None,
        event_id: "1".into(),
        message_id: Some(1),
        reply_message_id: None,
        occurred_at: 0,
        received_at: 0,
        revision: None,
        actor: None,
        actor_via_sender_chat: false,
        target: None,
        text: Some(haystack.to_owned()),
        caption: None,
        reaction_actors: Vec::new(),
    }
}

#[test]
fn cleanroom_unicode_metamorphic_matrix() {
    let mut counts = [0; 5];
    for line in include_str!("fixtures/cleanroom/unicode.jsonl").lines() {
        type UnicodeRow = (String, Vec<String>, Vec<[usize; 2]>, Option<String>, Option<String>);
        let row: UnicodeRow = serde_json::from_str(line).unwrap();
        let (id, texts, equal_pairs, pattern, haystack) = row;
        counts[0] += 1;
        let folded: Vec<_> = texts.iter().map(|text| fold_text(text)).collect();
        for f in &folded {
            assert_eq!(fold_text(f), *f, "{id}: idempotence");
            counts[1] += 1;
        }
        for [a, b] in equal_pairs {
            assert_eq!(folded[a], folded[b], "{id}: canonical equivalence");
            counts[2] += 1;
        }
        if let (Some(pattern), Some(haystack)) = (pattern, haystack) {
            let event = keyword_event(&haystack);
            let raw = text_fold_contains(&event, &pattern);
            match fold_needle(&pattern) {
                Ok(prepared) => {
                    assert_eq!(
                        raw,
                        text_fold_contains(&event, &prepared),
                        "{id}: raw/prepared equivalence"
                    );
                    counts[3] += 1;
                }
                Err(_) => {
                    assert!(!raw, "{id}: rejected pattern must not match");
                    counts[4] += 1;
                }
            }
        }
    }
    assert_eq!(&counts[..3], &[56025, 212220, 177132]);
    assert_eq!(counts[3] + counts[4], 1560);
    assert!(counts[3] > 0 && counts[4] > 0);
}
