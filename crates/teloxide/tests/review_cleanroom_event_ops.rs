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
        if matches!(
            kind,
            "message" | "edited_message" | "message_reaction" | "message_reaction_count"
        ) {
            if let Some(key) = expected["message_key"].as_array() {
                assert_eq!(e.chat_id, key[0].as_i64().unwrap().to_string(), "{id}");
                assert_eq!(e.message_id, key[1].as_i64(), "{id}");
                checked += 1;
            }
            // Edited author is not necessarily the actual editor. The public
            // projection only guarantees absence of fake/anonymous user IDs.
            if kind != "edited_message" || !body["sender_chat"].is_null() || body["from"].is_null()
            {
                assert_eq!(e.actor, user(&expected["actor"]), "{id}: actor");
                checked += 1;
            }
        }
        if matches!(kind, "message" | "edited_message") {
            assert_eq!(
                e.actor_via_sender_chat,
                !body["sender_chat"].is_null(),
                "{id}: sender-chat attribution"
            );
            assert_eq!(e.target, user(&expected["target"]), "{id}: observable reply author");
            checked += 2;
            if kind == "message" && !expected["message_key"].is_null() {
                let other = expected["personal_reply"].as_array().is_some_and(|p| p[0] != p[1]);
                assert_eq!(reply_other(&e), other, "{id}: distinct user reply");
                if !other {
                    assert!(
                        interaction(&e).is_none(),
                        "{id}: non-personal reply must not create interaction"
                    );
                }
                checked += 1;
            }
        }
    }
    assert_eq!(count, 102);
    assert_eq!(unsupported, 5);
    assert!(checked >= 390, "independent projection coverage shrank: {checked}");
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
