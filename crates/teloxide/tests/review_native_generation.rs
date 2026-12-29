#![cfg(all(feature = "drafter", feature = "webhooks-axum"))]

// This integration binary intentionally contains one test. No other test or
// thread in this process allocates a DraftId, so future IDs can be selected
// without resetting a global allocator or relying on test execution order.
use axum::{routing::post, Json, Router};
use serde_json::{json, Value};
use std::{
    sync::{Arc, Mutex},
    time::Duration,
};
use telorite::{
    drafter::{
        DeliveryCertainty, DraftConfig, DraftId, Drafter, DrafterBackend, DrafterGeneration,
        DrafterOperation, DrafterRequestError, InProcessRateLimiter, NativeRichBackend,
        NativeTextBackend,
    },
    types::{ChatId, InputRichMessage, Message, MessageGenerationStopped, UserId},
    Bot,
};
use tokio::time::timeout;

fn stop_event(generation: DrafterGeneration) -> MessageGenerationStopped {
    serde_json::from_value(json!({
        "chat": {"id": generation.chat_id.0, "type": "private", "first_name": "User"},
        "draft_id": generation.draft_id.get(),
    }))
    .unwrap()
}

fn wire_field(body: &str, key: &str) -> String {
    if let Ok(value) = serde_json::from_str::<Value>(body) {
        return value[key].as_str().map_or_else(|| value[key].to_string(), str::to_owned);
    }
    let marker = format!("name=\"{key}\"\r\n\r\n");
    body.split_once(&marker)
        .and_then(|(_, part)| part.split("\r\n").next())
        .unwrap_or("null")
        .to_owned()
}

async fn check_case<P, B>(
    rich: bool,
    offset: i32,
    make_backend: impl FnOnce(Bot, DraftId) -> B,
    payload: impl Fn(&str) -> P,
) where
    P: Clone + Send + 'static,
    B: DrafterBackend<
        Preview = P,
        Final = P,
        SegmentOutput = Message,
        Output = Message,
        Error = DrafterRequestError,
    >,
{
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    // Exact synthetic remote wire journal: method, chat, draft ID, content.
    let journal = Arc::new(Mutex::new(Vec::<(String, String, String, String)>::new()));
    let recorded = journal.clone();
    let router = Router::new().route(
        "/bot123:offline/{method}",
        post(move |axum::extract::Path(method): axum::extract::Path<String>, body: String| {
            let recorded = recorded.clone();
            async move {
                let method = method.to_ascii_lowercase();
                let content = if rich {
                    serde_json::from_str::<Value>(&wire_field(&body, "rich_message")).unwrap()["html"]
                        .as_str().unwrap().to_owned()
                } else {
                    wire_field(&body, "text")
                };
                let draft_id = wire_field(&body, "draft_id");
                let chat_id = wire_field(&body, "chat_id");
                assert_eq!(chat_id, "7", "request target");
                let mut history = recorded.lock().unwrap();
                history.push((method.clone(), chat_id, draft_id, content.clone()));
                if content == "REJECT" {
                    Json(json!({"ok":false,"error_code":400,"description":"Bad Request: synthetic rejection"}))
                } else if method.ends_with("draft") {
                    Json(json!({"ok":true,"result":true}))
                } else {
                    let mut msg = json!({"message_id":100+history.len(),"date":1700000000,
                        "chat":{"id":7,"type":"private"}});
                    if rich {
                        msg["rich_message"] = json!({"blocks":[{"type":"paragraph","text":content}]});
                    } else {
                        msg["text"] = json!(content);
                    }
                    Json(json!({"ok":true,"result":msg}))
                }
            }
        }),
    );
    let server = tokio::spawn(async move { axum::serve(listener, router).await.unwrap() });
    let bot =
        Bot::with_client("123:offline", reqwest::Client::builder().no_proxy().build().unwrap())
            .set_api_url(format!("http://{addr}").parse().unwrap());
    // The automatic ID consumed by new() is probe+1. Offset 2 collides
    // at the very next successful rotation; offset 3 collides one later.
    let probe = DraftId::next().get();
    let custom = DraftId::new(probe.checked_add(offset).unwrap()).unwrap();
    let mut backend = make_backend(bot, custom);
    assert_eq!(backend.draft_id(), Some(custom));
    let rejected =
        timeout(Duration::from_secs(3), backend.commit_segment(&payload("REJECT"))).await.unwrap();
    let rejected = rejected.expect_err("mock explicitly rejected the commit");
    assert_eq!(
        backend.classify_error(DrafterOperation::SegmentCommit, &rejected).delivery,
        DeliveryCertainty::Rejected
    );
    assert_eq!(backend.draft_id(), Some(custom), "rejected commit must not rotate");
    // Run the two successful rotations through the real worker and handle.
    let config = DraftConfig {
        min_update_interval: Duration::from_millis(10),
        coalesce_window: Duration::from_millis(10),
        request_timeout: Duration::from_secs(2),
        ..DraftConfig::default()
    };
    let (mut owner, sink) = Drafter::snapshots(
        backend,
        InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO),
        config,
    )
    .unwrap();
    let handle = owner.handle();
    let mut generations = vec![handle.generation().unwrap()];
    assert_eq!(generations[0], DrafterGeneration::new(ChatId(7), custom));
    for (preview, final_text) in [("A", "B"), ("C", "D")] {
        let old = *generations.last().unwrap();
        assert!(handle.matches_generation_stopped(&stop_event(old)));
        sink.push(payload(preview)).unwrap();
        timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
        let receipt = timeout(Duration::from_secs(3), owner.commit_segment(payload(final_text)))
            .await
            .unwrap()
            .unwrap();
        assert_eq!(receipt.chat.id, ChatId(7));
        let next = handle.generation().unwrap();
        assert_eq!(next.chat_id, old.chat_id);
        if generations.contains(&next) {
            eprintln!("native generation reuse context: rich={rich}, offset={offset}");
            panic!("custom draft identity reused after successful commit");
        }
        for prior in &generations {
            assert!(
                !handle.matches_generation_stopped(&stop_event(*prior)),
                "stale Stop matched: rich={rich}, offset={offset}"
            );
        }
        assert!(handle.matches_generation_stopped(&stop_event(next)));
        generations.push(next);
    }
    sink.push(payload("E")).unwrap();
    timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
    timeout(Duration::from_secs(3), owner.finish(payload("F"))).await.unwrap().unwrap();
    assert_eq!(handle.generation(), None);
    assert!(generations
        .iter()
        .all(|generation| !handle.matches_generation_stopped(&stop_event(*generation))));
    server.abort();
    let drafts = if rich { "sendrichmessagedraft" } else { "sendmessagedraft" };
    let sends = if rich { "sendrichmessage" } else { "sendmessage" };
    let expected = [
        (sends, "null".to_owned(), "REJECT"),
        (drafts, generations[0].draft_id.get().to_string(), "A"),
        (sends, "null".to_owned(), "B"),
        (drafts, generations[1].draft_id.get().to_string(), "C"),
        (sends, "null".to_owned(), "D"),
        (drafts, generations[2].draft_id.get().to_string(), "E"),
        (sends, "null".to_owned(), "F"),
    ];
    let got = journal.lock().unwrap();
    assert_eq!(got.len(), expected.len(), "exact native draft and final delivery count");
    for (actual, (method, draft, text)) in got.iter().zip(expected) {
        assert_eq!(actual, &(method.to_owned(), "7".to_owned(), draft, text.to_owned()));
    }
}

#[tokio::test]
async fn caller_draft_id_never_reuses_previous_segment_generation() {
    for offset in [2, 3] {
        check_case(
            false,
            offset,
            |bot, id| NativeTextBackend::new(bot, UserId(7)).unwrap().with_draft_id(id),
            str::to_owned,
        )
        .await;
        check_case(
            true,
            offset,
            |bot, id| NativeRichBackend::new(bot, UserId(7)).unwrap().with_draft_id(id),
            |text| InputRichMessage::html(text),
        )
        .await;
    }
}
