#![cfg(all(feature = "drafter", feature = "webhooks-axum"))]

use axum::{routing::post, Json, Router};
use serde_json::{json, Value};
use std::{
    sync::{Arc, Mutex},
    time::Duration,
};
use telorite::{
    drafter::{
        DeliveryCertainty, DraftCommitError, DraftConfig, DraftFinishError, Drafter,
        DrafterBackend, DrafterRequestError, EditAbortPolicy, EditInPlaceBackend,
        InProcessRateLimiter, NativeRichBackend, RichEditInPlaceBackend,
    },
    types::{ChatId, InputRichMessage, Message, MessageId, UserId},
    Bot,
};
use tokio::time::timeout;

#[derive(Clone, Copy, PartialEq)]
enum Path {
    Restore,
    Finish,
    Cancel,
    Commit,
    Control,
    ControlCommit,
    RetryFinish,
    RetryCommit,
    RetryChanged,
    RetryWithoutOutput,
    RetryTwice,
    RetryThenTimeout,
    RejectFinish,
    RejectCommit,
}

fn wire_field(body: &str, key: &str) -> String {
    if let Ok(value) = serde_json::from_str::<Value>(body) {
        return value[key].as_str().map(str::to_owned).unwrap_or_else(|| value[key].to_string());
    }
    let marker = format!("name=\"{key}\"\r\n\r\n");
    body.split_once(&marker)
        .and_then(|(_, part)| part.split("\r\n").next())
        .unwrap_or("null")
        .to_owned()
}

fn receipt(rich: bool, id: i32, text: &str) -> Json<Value> {
    let mut msg = json!({"message_id":id,"date":1700000000,"chat":{"id":7,"type":"private"}});
    if rich {
        msg["rich_message"] = json!({"blocks":[{"type":"paragraph","text":text}]});
    } else {
        msg["text"] = json!(text);
    }
    Json(json!({"ok":true,"result":msg}))
}

fn check_output(msg: Message, rich: bool) {
    assert_eq!(msg.chat.id, ChatId(7));
    assert_eq!(msg.id, MessageId(7));
    if rich {
        assert_eq!(msg.text(), None);
        let wire = serde_json::to_value(msg).unwrap();
        assert_eq!(wire["rich_message"]["blocks"][0], json!({"type":"paragraph","text":"B"}));
    } else {
        assert_eq!(msg.text(), Some("B"));
    }
}

async fn exercise(case: Path) {
    exercise_with(case, InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO)).await;
}

async fn exercise_with<L: telorite::drafter::DrafterRateLimiter>(case: Path, limiter: L) {
    exercise_backend(
        case,
        limiter,
        |bot| {
            EditInPlaceBackend::new(bot, ChatId(7)).abort_policy(
                if matches!(case, Path::RejectCommit | Path::RejectFinish) {
                    EditAbortPolicy::KeepPreview
                } else {
                    EditAbortPolicy::DeletePreviewBestEffort
                },
            )
        },
        str::to_owned,
        false,
    )
    .await;
}

async fn exercise_backend<P, B, L>(
    case: Path,
    limiter: L,
    make_backend: impl FnOnce(Bot) -> B,
    payload: impl Fn(&str) -> P,
    rich: bool,
) where
    P: Clone + Send + Sync + 'static,
    B: DrafterBackend<
        Preview = P,
        Final = P,
        Output = Message,
        SegmentOutput = Message,
        Error = DrafterRequestError,
    >,
    L: telorite::drafter::DrafterRateLimiter,
{
    let retries = match case {
        Path::RetryTwice => 2,
        Path::RetryFinish
        | Path::RetryCommit
        | Path::RetryChanged
        | Path::RetryWithoutOutput
        | Path::RetryThenTimeout => 1,
        _ => 0,
    };
    let retry = retries > 0;
    let lose_edit = case == Path::RetryWithoutOutput
        || (!retry
            && !matches!(
                case,
                Path::Control | Path::ControlCommit | Path::RejectCommit | Path::RejectFinish
            ));
    let first_terminal_request = if lose_edit { 4 } else { 3 };
    let socket = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = socket.local_addr().unwrap();
    let history = Arc::new(Mutex::new(Vec::<String>::new()));
    let changes = history.clone();
    let methods = Arc::new(Mutex::new(Vec::new()));
    let recorded_methods = methods.clone();
    let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel();
    let router = Router::new().route("/bot123:offline/{method}", post(move |axum::extract::Path(method): axum::extract::Path<String>, body: String| {
        let changes = changes.clone();
        let tx = tx.clone();
        let recorded_methods = recorded_methods.clone();
        async move {
            let field = |key: &str| wire_field(&body, key);
            let method = method.to_ascii_lowercase();
            // The test task checks every request, even if a handler fails or times out.
            recorded_methods.lock().unwrap().push((method.clone(), field("chat_id"), field("message_id")));
            if method == "deletemessage" { return Json(json!({"ok":true,"result":true})); }
            let text = if rich {
                let raw = field("rich_message");
                serde_json::from_str::<Value>(&raw).unwrap()["html"].as_str().unwrap().to_owned()
            } else { field("text") };
            let call_index = recorded_methods.lock().unwrap().len();
            if retry && (first_terminal_request .. first_terminal_request + retries).contains(&call_index) {
                // The terminal edit was definitely rejected. In the changed case,
                // another writer sets D before the next request.
                if case == Path::RetryChanged {
                    changes.lock().unwrap().push("D".to_owned());
                }
                return Json(json!({"ok":false,"error_code":429,
                    "description":"Too Many Requests: retry after 1","parameters":{"retry_after":1}}));
            }
            if case == Path::RetryThenTimeout && call_index == first_terminal_request + retries {
                // The retry loses its response. No prior receipt can turn an
                // unknown terminal outcome into a confirmed result.
                std::future::pending::<()>().await;
            }
            if text == "D" && matches!(case, Path::RejectCommit | Path::RejectFinish) {
                return Json(json!({"ok":false,"error_code":400,
                    "description":"Bad Request: message to edit not found"}));
            }
            if text == "C" && matches!(case, Path::Commit | Path::ControlCommit | Path::RetryCommit) {
                changes.lock().unwrap().push(text.clone());
                return receipt(rich,8,&text);
            }
            let (n, same) = {
                let mut history = changes.lock().unwrap();
                let same = history.last() == Some(&text);
                history.push(text.clone());
                (history.len(), same)
            };
            if n == 2 && lose_edit {
                // The server applies the edit. The response is lost.
                tx.send(()).unwrap();
                std::future::pending::<()>().await;
            }
            if same {
                return Json(json!({"ok":false,"error_code":400,
                    "description":"Bad Request: message is not modified: specified new message content and reply markup are exactly the same as a current content and reply markup of the message"}));
            }
            receipt(rich,7,&text)
        }
    }));
    let check_requests = |rotate: bool| {
        let log = methods.lock().unwrap();
        let send = if rich { "sendrichmessage" } else { "sendmessage" };
        assert!(log.len() >= 2, "{log:?}");
        for (i, (method, chat, id)) in log.iter().enumerate() {
            assert_eq!(chat, "7", "{log:?}");
            if i == 0 || (rotate && i + 1 == log.len()) {
                assert_eq!(method, send, "{log:?}");
                assert_eq!(id, "null", "{log:?}");
            } else {
                assert_eq!(method, "editmessagetext", "{log:?}");
                assert_eq!(id, "7", "{log:?}");
            }
        }
    };
    let server = tokio::spawn(async move { axum::serve(socket, router).await.unwrap() });
    let bot =
        Bot::with_client("123:offline", reqwest::Client::builder().no_proxy().build().unwrap())
            .set_api_url(format!("http://{addr}").parse().unwrap());
    let backend = make_backend(bot);
    let config = DraftConfig {
        request_timeout: Duration::from_millis(300),
        min_update_interval: Duration::from_millis(10),
        coalesce_window: Duration::from_millis(10),
        retry_initial: Duration::from_millis(20),
        ..DraftConfig::default()
    };
    let (mut owner, sink) = Drafter::snapshots(backend, limiter, config).unwrap();
    sink.push(payload("A")).unwrap();
    owner.flush().await.unwrap();
    sink.push(payload("B")).unwrap();
    if lose_edit {
        timeout(Duration::from_secs(2), rx.recv()).await.unwrap().unwrap();

        assert_eq!(&history.lock().unwrap()[..2], ["A", "B"]);
    }
    if case == Path::Cancel {
        // Fill the command queue with flush calls that their callers cancelled.
        for _ in 0..16 {
            let future = owner.flush();
            tokio::pin!(future);
            assert!(futures::poll!(&mut future).is_pending());
        }
        {
            let commit = owner.commit_segment(payload("never enqueued"));
            tokio::pin!(commit);
            assert!(futures::poll!(&mut commit).is_pending());
        }
        timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
        // A safe preview retry of B is now expected after reopening; the
        // cancelled commit itself must never be dispatched.
        assert!(history.lock().unwrap().iter().all(|text| text == "A" || text == "B"));
        let outcome = sink.push(payload("C"));
        assert!(outcome.is_ok(), "cancel before admission: {outcome:?}");
        timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
        server.abort();
        let sent = history.lock().unwrap();
        assert_eq!(sent.last().unwrap(), "C");
        assert!(!sent.iter().any(|text| text == "never enqueued"));
        check_requests(false);
        return;
    }
    if case == Path::Restore {
        sink.push(payload("A")).unwrap();
    }
    let flushed = timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
    let before = methods.lock().unwrap().len();
    if matches!(case, Path::RejectCommit | Path::RejectFinish) {
        if case == Path::RejectCommit {
            let result = owner.commit_segment(payload("D")).await;
            assert!(
                matches!(
                    result,
                    Err(DraftCommitError::Backend { delivery: DeliveryCertainty::Rejected, .. })
                ),
                "{result:?}"
            );
        } else {
            let result = owner.finish(payload("D")).await;
            assert!(
                matches!(
                    result,
                    Err(DraftFinishError::Backend { delivery: DeliveryCertainty::Rejected, .. })
                ),
                "{result:?}"
            );
        }
        server.abort();
        assert_eq!(methods.lock().unwrap().len(), before + 1);
        assert_eq!(history.lock().unwrap().last().unwrap(), "B");
        check_requests(false);
    } else if case == Path::RetryChanged {
        let reply = owner.finish(payload("D")).await;
        server.abort();
        assert!(
            matches!(
                reply,
                Err(DraftFinishError::AcknowledgedWithoutOutput { message_id: MessageId(7) })
            ),
            "{reply:?}"
        );
        check_requests(false);
        assert_eq!(methods.lock().unwrap().len(), before + 2);
    } else if case == Path::RetryThenTimeout {
        let reply = owner.finish(payload("B")).await;
        server.abort();
        assert!(
            matches!(
                reply,
                Err(DraftFinishError::RequestTimeout { delivery: DeliveryCertainty::Unknown })
            ),
            "{reply:?}"
        );
        check_requests(false);
        assert_eq!(methods.lock().unwrap().len(), before + 2);
        assert_eq!(history.lock().unwrap().last().unwrap(), "B");
    } else if case == Path::Restore {
        server.abort();
        check_requests(false);
        let sent = history.lock().unwrap().clone();
        assert_eq!(sent.last().unwrap(), "A", "flush={flushed:?}, server history={sent:?}");
    } else if matches!(case, Path::Commit | Path::ControlCommit | Path::RetryCommit) {
        let reply = owner.commit_segment(payload("B")).await;
        if lose_edit {
            assert!(
                matches!(
                    reply,
                    Err(DraftCommitError::AcknowledgedWithoutOutput { message_id: MessageId(7) })
                ),
                "{reply:?}"
            );
        } else {
            check_output(reply.unwrap(), rich);
        }
        // Acknowledged without output must rotate, not close or retry B.
        sink.push(payload("C")).unwrap();
        timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
        server.abort();
        let sent = history.lock().unwrap();
        assert_eq!(sent.last().unwrap(), "C");
        check_requests(true);
        // One terminal edit at most, plus a fresh send after rotation.
        if retry {
            assert_eq!(methods.lock().unwrap().len(), before + 3);
        } else {
            assert!(methods.lock().unwrap().len() <= before + 2, "repeated acknowledged edit");
        }
    } else {
        let reply = owner.finish(payload("B")).await;
        server.abort();
        let sent = history.lock().unwrap();
        assert_eq!(sent.last().unwrap(), "B");
        check_requests(false);
        // One terminal edit at most, plus a fresh send after rotation.
        if retry {
            assert_eq!(methods.lock().unwrap().len(), before + 1 + retries);
        } else {
            assert!(methods.lock().unwrap().len() <= before + 1, "repeated acknowledged edit");
        }
        if lose_edit {
            assert!(
                matches!(
                    reply,
                    Err(DraftFinishError::AcknowledgedWithoutOutput { message_id: MessageId(7) })
                ),
                "{reply:?}; {sent:?}"
            );
        } else {
            check_output(reply.unwrap(), rich);
        }
    }
}
#[tokio::test]
async fn review_newer_revision_restores_original_text() {
    exercise(Path::Restore).await;
}
#[tokio::test]
async fn review_final_message_after_lost_edit_reply() {
    exercise(Path::Finish).await;
}
#[tokio::test]
async fn review_cancelled_before_command_admission() {
    exercise(Path::Cancel).await;
}
#[tokio::test]
async fn review_control_acknowledged_edit() {
    exercise(Path::Control).await;
}

fn outbound_limiter() -> telorite::drafter::DrafterOutboundLimiter {
    use telorite::outbound::{AgingPolicy, OutboundLimits, OutboundQueue, OutboundSettings};
    let queue = OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 16,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap();
    telorite::drafter::DrafterOutboundLimiter::new(queue)
}

#[tokio::test]
async fn review_newer_revision_via_outbound() {
    exercise_with(Path::Restore, outbound_limiter()).await;
}

#[tokio::test]
async fn review_commit_without_output_rotates() {
    exercise(Path::Commit).await;
}
#[tokio::test]
async fn review_control_commit_with_output_rotates() {
    exercise(Path::ControlCommit).await;
}

async fn rich_case(case: Path) {
    exercise_backend(
        case,
        InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO),
        |bot| {
            RichEditInPlaceBackend::new(bot, ChatId(7)).abort_policy(
                if matches!(case, Path::RejectCommit | Path::RejectFinish) {
                    EditAbortPolicy::KeepPreview
                } else {
                    EditAbortPolicy::DeletePreviewBestEffort
                },
            )
        },
        |text| InputRichMessage::html(text),
        true,
    )
    .await;
}
#[tokio::test]
async fn review_rich_restore() {
    rich_case(Path::Restore).await;
}
#[tokio::test]
async fn review_rich_finish_without_output() {
    rich_case(Path::Finish).await;
}
#[tokio::test]
async fn review_rich_commit_without_output_rotates() {
    rich_case(Path::Commit).await;
}
#[tokio::test]
async fn review_rich_control() {
    rich_case(Path::Control).await;
}
#[tokio::test]
async fn review_rich_cancel_before_admission() {
    rich_case(Path::Cancel).await;
}

async fn rich_outbound_case(case: Path) {
    exercise_backend(
        case,
        outbound_limiter(),
        |bot| {
            RichEditInPlaceBackend::new(bot, ChatId(7)).abort_policy(
                if matches!(case, Path::RejectCommit | Path::RejectFinish) {
                    EditAbortPolicy::KeepPreview
                } else {
                    EditAbortPolicy::DeletePreviewBestEffort
                },
            )
        },
        |text| InputRichMessage::html(text),
        true,
    )
    .await;
}
#[tokio::test]
async fn review_text_outbound_finish() {
    exercise_with(Path::Finish, outbound_limiter()).await;
}
#[tokio::test]
async fn review_text_outbound_commit() {
    exercise_with(Path::Commit, outbound_limiter()).await;
}
#[tokio::test]
async fn review_text_outbound_cancel() {
    exercise_with(Path::Cancel, outbound_limiter()).await;
}
#[tokio::test]
async fn review_text_outbound_control() {
    exercise_with(Path::Control, outbound_limiter()).await;
}
#[tokio::test]
async fn review_text_outbound_control_commit() {
    exercise_with(Path::ControlCommit, outbound_limiter()).await;
}
#[tokio::test]
async fn review_rich_outbound_restore() {
    rich_outbound_case(Path::Restore).await;
}
#[tokio::test]
async fn review_rich_outbound_finish() {
    rich_outbound_case(Path::Finish).await;
}
#[tokio::test]
async fn review_rich_outbound_commit() {
    rich_outbound_case(Path::Commit).await;
}
#[tokio::test]
async fn review_rich_outbound_cancel() {
    rich_outbound_case(Path::Cancel).await;
}
#[tokio::test]
async fn review_rich_outbound_control() {
    rich_outbound_case(Path::Control).await;
}
#[tokio::test]
async fn review_rich_outbound_control_commit() {
    rich_outbound_case(Path::ControlCommit).await;
}
#[tokio::test]
async fn review_rich_control_commit() {
    rich_case(Path::ControlCommit).await;
}

#[tokio::test]
async fn rejected_terminal_edit_is_not_an_ack() {
    exercise(Path::RejectFinish).await;
}
#[tokio::test]
async fn rejected_segment_edit_is_not_an_ack() {
    exercise(Path::RejectCommit).await;
}
#[tokio::test]
async fn rejected_rich_terminal_edit_is_not_an_ack() {
    rich_case(Path::RejectFinish).await;
}
#[tokio::test]
async fn rejected_rich_segment_edit_is_not_an_ack() {
    rich_case(Path::RejectCommit).await;
}

#[tokio::test]
async fn text_retry_after_finish() {
    exercise(Path::RetryFinish).await;
}

#[tokio::test]
async fn text_retry_after_commit() {
    exercise(Path::RetryCommit).await;
}

#[tokio::test]
async fn text_retry_after_changed() {
    exercise(Path::RetryChanged).await;
}

#[tokio::test]
async fn rich_retry_after_finish() {
    rich_case(Path::RetryFinish).await;
}

#[tokio::test]
async fn rich_retry_after_commit() {
    rich_case(Path::RetryCommit).await;
}

#[tokio::test]
async fn rich_retry_after_changed() {
    rich_case(Path::RetryChanged).await;
}

#[tokio::test]
async fn text_outbound_retry_after_finish() {
    exercise_with(Path::RetryFinish, outbound_limiter()).await;
}

#[tokio::test]
async fn text_outbound_retry_after_commit() {
    exercise_with(Path::RetryCommit, outbound_limiter()).await;
}

#[tokio::test]
async fn text_outbound_retry_after_changed() {
    exercise_with(Path::RetryChanged, outbound_limiter()).await;
}

#[tokio::test]
async fn text_outbound_reject_finish() {
    exercise_with(Path::RejectFinish, outbound_limiter()).await;
}

#[tokio::test]
async fn text_outbound_reject_commit() {
    exercise_with(Path::RejectCommit, outbound_limiter()).await;
}

#[tokio::test]
async fn rich_outbound_retry_after_finish() {
    rich_outbound_case(Path::RetryFinish).await;
}

#[tokio::test]
async fn rich_outbound_retry_after_commit() {
    rich_outbound_case(Path::RetryCommit).await;
}

#[tokio::test]
async fn rich_outbound_retry_after_changed() {
    rich_outbound_case(Path::RetryChanged).await;
}

#[tokio::test]
async fn rich_outbound_reject_finish() {
    rich_outbound_case(Path::RejectFinish).await;
}

#[tokio::test]
async fn rich_outbound_reject_commit() {
    rich_outbound_case(Path::RejectCommit).await;
}

#[tokio::test]
async fn text_retry_after_no_receipt() {
    exercise(Path::RetryWithoutOutput).await;
}

#[tokio::test]
async fn text_retry_after_twice() {
    exercise(Path::RetryTwice).await;
}

#[tokio::test]
async fn text_retry_after_then_timeout() {
    exercise(Path::RetryThenTimeout).await;
}

#[tokio::test]
async fn rich_retry_after_no_receipt() {
    rich_case(Path::RetryWithoutOutput).await;
}

#[tokio::test]
async fn rich_retry_after_twice() {
    rich_case(Path::RetryTwice).await;
}

#[tokio::test]
async fn rich_retry_after_then_timeout() {
    rich_case(Path::RetryThenTimeout).await;
}

#[tokio::test]
async fn text_outbound_retry_after_no_receipt() {
    exercise_with(Path::RetryWithoutOutput, outbound_limiter()).await;
}

#[tokio::test]
async fn text_outbound_retry_after_twice() {
    exercise_with(Path::RetryTwice, outbound_limiter()).await;
}

#[tokio::test]
async fn text_outbound_retry_after_then_timeout() {
    exercise_with(Path::RetryThenTimeout, outbound_limiter()).await;
}

#[tokio::test]
async fn rich_outbound_retry_after_no_receipt() {
    rich_outbound_case(Path::RetryWithoutOutput).await;
}

#[tokio::test]
async fn rich_outbound_retry_after_twice() {
    rich_outbound_case(Path::RetryTwice).await;
}

#[tokio::test]
async fn rich_outbound_retry_after_then_timeout() {
    rich_outbound_case(Path::RetryThenTimeout).await;
}

// Native draft preview acknowledges a *temporary* object with true. It must
// not be confused with the permanent Message returned by sendRichMessage.
async fn native_rich_commit_boundary<L: telorite::drafter::DrafterRateLimiter>(limiter: L) {
    fn require_clone<T: Clone>(_: &T) {}

    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let journal = Arc::new(Mutex::new(Vec::<(String, String, String, String, String)>::new()));
    let received = journal.clone();
    let router = Router::new().route(
        "/bot123:offline/{method}",
        post(move |axum::extract::Path(method): axum::extract::Path<String>, body: String| {
            let received = received.clone();
            async move {
                let method = method.to_ascii_lowercase();
                let rich = wire_field(&body, "rich_message");
                let input = serde_json::from_str::<Value>(&rich).unwrap();
                let content = input["html"].as_str().unwrap().to_owned();
                received.lock().unwrap().push((
                    method.clone(),
                    wire_field(&body, "chat_id"),
                    wire_field(&body, "draft_id"),
                    wire_field(&body, "message_id"),
                    content.clone(),
                ));
                if method == "sendrichmessagedraft" {
                    Json(json!({"ok":true,"result":true}))
                } else {
                    receipt(true, if content == "B" { 7 } else { 8 }, &content)
                }
            }
        }),
    );
    let server = tokio::spawn(async move { axum::serve(listener, router).await.unwrap() });
    let bot =
        Bot::with_client("123:offline", reqwest::Client::builder().no_proxy().build().unwrap())
            .set_api_url(format!("http://{addr}").parse().unwrap());
    let config = DraftConfig {
        min_update_interval: Duration::from_millis(10),
        coalesce_window: Duration::from_millis(10),
        request_timeout: Duration::from_secs(2),
        ..DraftConfig::default()
    };
    let (mut owner, sink) =
        Drafter::snapshots(NativeRichBackend::new(bot, UserId(7)).unwrap(), limiter, config)
            .unwrap();
    let initial = owner.generation().unwrap();
    let first = owner.handle();
    require_clone(&first);
    let second = first.clone();
    assert_eq!(first.generation(), Some(initial));
    assert_eq!(second.generation(), Some(initial));
    sink.push(InputRichMessage::html("A")).unwrap();
    timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
    assert_eq!(journal.lock().unwrap().len(), 1, "preview must not create permanent receipt");
    let output = timeout(Duration::from_secs(3), owner.commit_segment(InputRichMessage::html("B")))
        .await
        .unwrap()
        .unwrap();
    check_output(output, true);
    let rotated = owner.generation().unwrap();
    assert_ne!(initial.draft_id, rotated.draft_id);
    assert_eq!(first.generation(), Some(rotated));
    assert_eq!(second.generation(), Some(rotated));
    sink.push(InputRichMessage::html("C")).unwrap();
    timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
    let output = timeout(Duration::from_secs(3), owner.finish(InputRichMessage::html("D")))
        .await
        .unwrap()
        .unwrap();
    assert_eq!(output.chat.id, ChatId(7));
    assert_eq!(output.id, MessageId(8));
    assert_eq!(output.text(), None);
    assert_eq!(first.generation(), None);
    assert_eq!(second.generation(), None);
    assert_eq!(
        serde_json::to_value(output).unwrap()["rich_message"]["blocks"][0],
        json!({"type":"paragraph","text":"D"})
    );
    server.abort();
    let expected = [
        ("sendrichmessagedraft", initial.draft_id.get().to_string(), "A"),
        ("sendrichmessage", "null".into(), "B"),
        ("sendrichmessagedraft", rotated.draft_id.get().to_string(), "C"),
        ("sendrichmessage", "null".into(), "D"),
    ];
    let trace = journal.lock().unwrap();
    assert_eq!(trace.len(), expected.len());
    for (got, (method, draft, content)) in trace.iter().zip(expected) {
        assert_eq!(
            got,
            &(method.to_owned(), "7".to_owned(), draft, "null".to_owned(), content.to_owned())
        );
    }
}
#[tokio::test]
async fn native_rich_true_preview_then_permanent_commit() {
    native_rich_commit_boundary(InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO)).await;
}
#[tokio::test]
async fn native_rich_true_preview_then_permanent_commit_outbound() {
    native_rich_commit_boundary(outbound_limiter()).await;
}

// Contract: a definitely rejected edit does not alter the previous remote
// message. A lost or cancelled edit cannot certify its previous receipt.
#[derive(Clone, Copy, Debug)]
enum PreviewInterruption {
    RateLimit,
    Rejected,
    TargetMissing,
    Unknown,
    Cancelled,
}

async fn preview_rejection_contract<P, B>(
    make: impl FnOnce(Bot) -> B,
    payload: impl Fn(&str) -> P,
    rich: bool,
    commit: bool,
    issue: PreviewInterruption,
    terminal_attempt: bool,
) where
    P: Clone + Send + Sync + 'static,
    B: DrafterBackend<
        Preview = P,
        Final = P,
        Output = Message,
        SegmentOutput = Message,
        Error = DrafterRequestError,
    >,
{
    use telorite::drafter::DrafterTerminalOutcome;
    let socket = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = socket.local_addr().unwrap();
    let history = Arc::new(Mutex::new(Vec::new()));
    let remote = history.clone();
    let entered = Arc::new(tokio::sync::Notify::new());
    let observed = entered.clone();
    let router = Router::new().route("/bot123:offline/{method}", post(move |axum::extract::Path(method): axum::extract::Path<String>, body: String| {
        let remote = remote.clone();
        let observed = observed.clone();
        async move {
            let text = if rich {
                serde_json::from_str::<Value>(&wire_field(&body,"rich_message")).unwrap()["html"].as_str().unwrap().to_owned()
            } else { wire_field(&body,"text") };
            let method = method.to_ascii_lowercase();
            assert_eq!(wire_field(&body,"chat_id"), "7");
            let n = { let mut calls = remote.lock().unwrap(); calls.push((method.clone(),text.clone())); calls.len() };
            if n == 1 {
                assert_eq!(method, if rich {"sendrichmessage"} else {"sendmessage"});
                assert_eq!(text, "A");
                return receipt(rich,7,"A");
            }
            assert_eq!(method,"editmessagetext");
            assert_eq!(wire_field(&body,"message_id"), "7");
            if n == 2 {
                assert_eq!(text,"B");
                observed.notify_one();
                return match issue {
                    PreviewInterruption::RateLimit => Json(json!({"ok":false,"error_code":429,"description":"Too Many Requests: retry after 1","parameters":{"retry_after":1}})),
                    PreviewInterruption::Rejected => Json(json!({"ok":false,"error_code":400,"description":"Bad Request: message text is empty"})),
                    PreviewInterruption::TargetMissing => Json(json!({"ok":false,"error_code":400,"description":"Bad Request: message to edit not found"})),
                    PreviewInterruption::Unknown => Json(json!({"ok":false,"error_code":500,"description":"Internal Server Error"})),
                    PreviewInterruption::Cancelled => std::future::pending().await,
                };
            }
            assert_eq!(n,3);
            assert_eq!(text,"A");
            Json(json!({"ok":false,"error_code":400,"description":"Bad Request: message is not modified: specified new message content and reply markup are exactly the same as a current content and reply markup of the message"}))
        }
    }));
    let server = tokio::spawn(async move { axum::serve(socket, router).await.unwrap() });
    let bot =
        Bot::with_client("123:offline", reqwest::Client::builder().no_proxy().build().unwrap())
            .set_api_url(format!("http://{addr}").parse().unwrap());
    let mut backend = make(bot);
    backend.update_outcome(payload("A")).await.unwrap();
    if matches!(issue, PreviewInterruption::Cancelled) {
        let future = backend.update_outcome(payload("B"));
        tokio::pin!(future);
        tokio::select! { biased; _ = entered.notified() => {}, result = &mut future => panic!("edit unexpectedly resolved: {result:?}"), _ = tokio::time::sleep(Duration::from_secs(2)) => panic!("edit not observed") }
    } else if terminal_attempt {
        let result = if commit {
            backend.commit_segment_outcome(&payload("B")).await
        } else {
            backend.finish_outcome(&payload("B")).await
        };
        assert!(result.is_err(), "{issue:?}");
    } else {
        assert!(backend.update_outcome(payload("B")).await.is_err(), "{issue:?}");
    }
    let outcome = if commit {
        backend.commit_segment_outcome(&payload("A")).await.unwrap()
    } else {
        backend.finish_outcome(&payload("A")).await.unwrap()
    };
    server.abort();
    assert_eq!(history.lock().unwrap().len(), 3);
    match (issue, outcome) {
        (
            PreviewInterruption::RateLimit | PreviewInterruption::Rejected,
            DrafterTerminalOutcome::Acknowledged(msg),
        ) => {
            assert_eq!(msg.chat.id, ChatId(7));
            assert_eq!(msg.id, MessageId(7));
            if rich {
                assert_eq!(
                    serde_json::to_value(msg).unwrap()["rich_message"]["blocks"][0],
                    json!({"type":"paragraph","text":"A"})
                );
            } else {
                assert_eq!(msg.text(), Some("A"));
            }
        }
        (
            PreviewInterruption::Unknown
            | PreviewInterruption::Cancelled
            | PreviewInterruption::TargetMissing,
            DrafterTerminalOutcome::AcknowledgedWithoutOutput { message_id },
        ) => assert_eq!(message_id, MessageId(7)),
        (issue, outcome) => {
            panic!("contract mismatch: {issue:?}, rich={rich}, commit={commit}, {outcome:?}")
        }
    }
}

async fn preview_contract_matrix(issue: PreviewInterruption, terminal_attempt: bool) {
    for commit in [false, true] {
        preview_rejection_contract(
            |bot| EditInPlaceBackend::new(bot, ChatId(7)),
            str::to_owned,
            false,
            commit,
            issue,
            terminal_attempt,
        )
        .await;
        preview_rejection_contract(
            |bot| RichEditInPlaceBackend::new(bot, ChatId(7)),
            |v| InputRichMessage::html(v),
            true,
            commit,
            issue,
            terminal_attempt,
        )
        .await;
    }
}

#[tokio::test]
async fn preview_rate_limit_preserves_receipt() {
    preview_contract_matrix(PreviewInterruption::RateLimit, false).await;
}
#[tokio::test]
async fn preview_definite_rejection_preserves_receipt() {
    preview_contract_matrix(PreviewInterruption::Rejected, false).await;
}
#[tokio::test]
async fn preview_unknown_never_restores_stale_receipt() {
    preview_contract_matrix(PreviewInterruption::Unknown, false).await;
}
#[tokio::test]
async fn preview_cancelled_never_restores_stale_receipt() {
    preview_contract_matrix(PreviewInterruption::Cancelled, false).await;
}

#[tokio::test]
async fn preview_target_loss_never_restores_receipt() {
    preview_contract_matrix(PreviewInterruption::TargetMissing, false).await;
}
#[tokio::test]
async fn terminal_definite_rejections_preserve_prior_payload() {
    preview_contract_matrix(PreviewInterruption::RateLimit, true).await;
    preview_contract_matrix(PreviewInterruption::Rejected, true).await;
}
#[tokio::test]
async fn terminal_unknown_or_target_loss_never_restores_receipt() {
    preview_contract_matrix(PreviewInterruption::Unknown, true).await;
    preview_contract_matrix(PreviewInterruption::TargetMissing, true).await;
}

// Contract: a successfully acknowledged revision interrupts consecutive preview
// failures, regardless of which limiter or local no-request path supplies it.
async fn preview_failure_streak_contract<P, B, L>(
    limiter: L,
    make: impl FnOnce(Bot) -> B,
    payload: impl Fn(&str) -> P,
    rich: bool,
    confirmed_between: bool,
    unknown_first: bool,
    post_grant: Option<&GatedPreviewLimiter>,
) where
    P: Clone + Send + Sync + 'static,
    B: DrafterBackend<
        Preview = P,
        Final = P,
        Output = Message,
        SegmentOutput = Message,
        Error = DrafterRequestError,
    >,
    L: telorite::drafter::DrafterRateLimiter,
{
    use telorite::drafter::{DraftFlushError, DrafterEvent, DrafterEventKind, DrafterObserver};
    struct RetryObserver(tokio::sync::mpsc::UnboundedSender<()>);
    impl DrafterObserver for RetryObserver {
        fn record(&self, event: DrafterEvent) {
            if matches!(event.kind, DrafterEventKind::RetryAfter | DrafterEventKind::TransientRetry)
            {
                let _ = self.0.send(());
            }
        }
    }
    let (tx, mut retries) = tokio::sync::mpsc::unbounded_channel();
    let socket = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = socket.local_addr().unwrap();
    let history = Arc::new(Mutex::new(Vec::<String>::new()));
    let remote = history.clone();
    let router = Router::new().route("/bot123:offline/{method}", post(move |axum::extract::Path(method): axum::extract::Path<String>, body: String| {
        let remote = remote.clone();
        async move {
            let text = if rich { serde_json::from_str::<Value>(&wire_field(&body,"rich_message")).unwrap()["html"].as_str().unwrap().to_owned() } else { wire_field(&body,"text") };
            assert_eq!(wire_field(&body,"chat_id"), "7");
            let n = {let mut h = remote.lock().unwrap(); h.push(text.clone()); h.len()};
            if n==1 { assert_eq!(method.to_ascii_lowercase(), if rich {"sendrichmessage"} else {"sendmessage"}); assert_eq!(text,"A"); return receipt(rich,7,"A"); }
            assert_eq!(method.to_ascii_lowercase(), "editmessagetext");
            assert_eq!(wire_field(&body,"message_id"),"7");
            if unknown_first && n==2 { return Json(json!({"ok":false,"error_code":500,"description":"Internal Server Error"})); }
            if n==2 || n==if unknown_first {4} else {3} { return Json(json!({"ok":false,"error_code":429,"description":"Too Many Requests: retry after 1","parameters":{"retry_after":1}})); }
            receipt(rich,7,&text)
        }
    }));
    let server = tokio::spawn(async move { axum::serve(socket, router).await.unwrap() });
    let bot =
        Bot::with_client("123:offline", reqwest::Client::builder().no_proxy().build().unwrap())
            .set_api_url(format!("http://{addr}").parse().unwrap());
    let (owner, sink) = Drafter::snapshots_with_observer(
        make(bot),
        limiter,
        DraftConfig {
            min_update_interval: Duration::from_millis(10),
            coalesce_window: Duration::from_millis(10),
            request_timeout: Duration::from_secs(2),
            max_consecutive_preview_failures: Some(2),
            retry_initial: Duration::from_secs(1),
            ..DraftConfig::default()
        },
        Arc::new(RetryObserver(tx)),
    )
    .unwrap();
    sink.push(payload("A")).unwrap();
    timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
    sink.push(payload("B")).unwrap();
    timeout(Duration::from_secs(3), retries.recv()).await.unwrap().unwrap();
    if confirmed_between {
        if let Some(gate) = post_grant {
            gate.armed.store(true, std::sync::atomic::Ordering::SeqCst);
            sink.push(payload("C")).unwrap();
            timeout(Duration::from_secs(3), gate.acquired.notified()).await.unwrap();
            assert_eq!(gate.inner.queue().handle().snapshot().await.unwrap().in_flight, 1);
        }
        sink.push(payload("A")).unwrap();
        if let Some(gate) = post_grant {
            gate.release.notify_one();
            timeout(Duration::from_secs(3), async {
                loop {
                    if gate.inner.queue().handle().snapshot().await.unwrap().in_flight == 0 {
                        break;
                    }
                    tokio::task::yield_now().await;
                }
            })
            .await
            .unwrap();
        }
        timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
        if unknown_first {
            assert_eq!(
                *history.lock().unwrap(),
                ["A", "B", "A"],
                "unknown delivery must require new confirmation"
            );
        } else {
            assert_eq!(
                *history.lock().unwrap(),
                ["A", "B"],
                "confirmed no-op must make no request"
            );
        }
    }
    sink.push(payload("C")).unwrap();
    let result = timeout(Duration::from_secs(5), owner.flush()).await.unwrap();
    if confirmed_between {
        assert!(result.is_ok(), "successful confirmation interrupted the error streak: {result:?}");
        if unknown_first {
            assert_eq!(*history.lock().unwrap(), ["A", "B", "A", "C", "C"]);
        } else {
            assert_eq!(*history.lock().unwrap(), ["A", "B", "C", "C"]);
        }
    } else {
        assert!(
            matches!(result, Err(DraftFlushError::PreviewDisabled)),
            "two successive failures must disable previews: {result:?}"
        );
        assert_eq!(*history.lock().unwrap(), ["A", "B", "C"]);
    }
    server.abort();
}

#[tokio::test]
async fn text_inprocess_confirmed_preview_resets_failure_streak() {
    for (confirmed, unknown) in [(true, false), (false, false), (true, true)] {
        preview_failure_streak_contract(
            InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO),
            |bot| EditInPlaceBackend::new(bot, ChatId(7)),
            str::to_owned,
            false,
            confirmed,
            unknown,
            None,
        )
        .await;
    }
}
#[tokio::test]
async fn text_outbound_confirmed_preview_resets_failure_streak() {
    for (confirmed, unknown) in [(true, false), (false, false), (true, true)] {
        preview_failure_streak_contract(
            outbound_limiter(),
            |bot| EditInPlaceBackend::new(bot, ChatId(7)),
            str::to_owned,
            false,
            confirmed,
            unknown,
            None,
        )
        .await;
    }
}
#[tokio::test]
async fn rich_inprocess_confirmed_preview_resets_failure_streak() {
    for (confirmed, unknown) in [(true, false), (false, false), (true, true)] {
        preview_failure_streak_contract(
            InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO),
            |bot| RichEditInPlaceBackend::new(bot, ChatId(7)),
            |v| InputRichMessage::html(v),
            true,
            confirmed,
            unknown,
            None,
        )
        .await;
    }
}
#[tokio::test]
async fn rich_outbound_confirmed_preview_resets_failure_streak() {
    for (confirmed, unknown) in [(true, false), (false, false), (true, true)] {
        preview_failure_streak_contract(
            outbound_limiter(),
            |bot| RichEditInPlaceBackend::new(bot, ChatId(7)),
            |v| InputRichMessage::html(v),
            true,
            confirmed,
            unknown,
            None,
        )
        .await;
    }
}

#[derive(Clone)]
struct GatedPreviewLimiter {
    inner: telorite::drafter::DrafterOutboundLimiter,
    armed: Arc<std::sync::atomic::AtomicBool>,
    acquired: Arc<tokio::sync::Notify>,
    release: Arc<tokio::sync::Notify>,
}
impl GatedPreviewLimiter {
    fn new() -> Self {
        Self {
            inner: outbound_limiter(),
            armed: Default::default(),
            acquired: Default::default(),
            release: Default::default(),
        }
    }
}
impl telorite::drafter::DrafterRateLimiter for GatedPreviewLimiter {
    async fn acquire(
        &self,
        key: telorite::drafter::DrafterRateLimitKey,
        priority: telorite::drafter::DrafterPriority,
        class: telorite::drafter::DrafterRequestClass,
    ) -> Result<telorite::drafter::DrafterPermit, telorite::drafter::DrafterAcquireError> {
        let permit = self.inner.acquire(key, priority, class).await?;
        if self.armed.swap(false, std::sync::atomic::Ordering::SeqCst) {
            self.acquired.notify_one();
            self.release.notified().await;
        }
        Ok(permit)
    }
    fn penalize(&self, scope: telorite::drafter::DrafterRateLimitScope, delay: Duration) {
        self.inner.penalize(scope, delay);
    }
    fn completion_handles_retry_after(&self) -> bool {
        self.inner.completion_handles_retry_after()
    }
    fn request_context(
        &self,
        permit: telorite::drafter::DrafterPermit,
        key: telorite::drafter::DrafterRateLimitKey,
        priority: telorite::drafter::DrafterPriority,
    ) -> Result<telorite::drafter::DrafterRequestContext, telorite::drafter::DrafterPermit> {
        self.inner.request_context(permit, key, priority)
    }
    fn uses_request_scheduler(&self) -> bool {
        true
    }
}

#[tokio::test]
async fn text_post_grant_confirmed_preview_resets_failure_streak() {
    let gate = GatedPreviewLimiter::new();
    preview_failure_streak_contract(
        gate.clone(),
        |bot| EditInPlaceBackend::new(bot, ChatId(7)),
        str::to_owned,
        false,
        true,
        false,
        Some(&gate),
    )
    .await;
}
#[tokio::test]
async fn rich_post_grant_confirmed_preview_resets_failure_streak() {
    let gate = GatedPreviewLimiter::new();
    preview_failure_streak_contract(
        gate.clone(),
        |bot| RichEditInPlaceBackend::new(bot, ChatId(7)),
        |v| InputRichMessage::html(v),
        true,
        true,
        false,
        Some(&gate),
    )
    .await;
}

// Frozen independent DrafterProtocol: a successful flush must match the
// authoritative server payload even when the desired revision changes more
// than once while an earlier edit response is suspended.
async fn independent_drafter_desired_trace<P, B, L>(
    limiter: L,
    make: impl FnOnce(Bot) -> B,
    payload: impl Fn(&str) -> P,
    rich: bool,
    lost: bool,
    desired: &[&str],
    final_text: &str,
) where
    P: Clone + Send + Sync + 'static,
    B: DrafterBackend<
        Preview = P,
        Final = P,
        Output = Message,
        SegmentOutput = Message,
        Error = DrafterRequestError,
    >,
    L: telorite::drafter::DrafterRateLimiter,
{
    let socket = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = socket.local_addr().unwrap();
    let history = Arc::new(Mutex::new(Vec::<String>::new()));
    let entered = Arc::new(tokio::sync::Notify::new());
    let release = Arc::new(tokio::sync::Notify::new());
    let router=Router::new().route("/bot123:offline/{method}",post({
        let history=history.clone(); let entered=entered.clone(); let release=release.clone();
        move |axum::extract::Path(method):axum::extract::Path<String>,body:String| {
            let history=history.clone(); let entered=entered.clone(); let release=release.clone();
            async move {
                let method=method.to_ascii_lowercase();
                assert_eq!(wire_field(&body,"chat_id"),"7");
                let text=if rich {
                    serde_json::from_str::<Value>(&wire_field(&body,"rich_message")).unwrap()["html"].as_str().unwrap().to_owned()
                } else {wire_field(&body,"text")};
                let (n,same)={
                    let mut h=history.lock().unwrap();
                    if h.is_empty() {
                        assert_eq!(method,if rich{"sendrichmessage"}else{"sendmessage"});
                        assert_eq!(wire_field(&body,"message_id"),"null");
                    } else {
                        assert_eq!(method,"editmessagetext");
                        assert_eq!(wire_field(&body,"message_id"),"7");
                    }
                    let same=h.last()==Some(&text);
                    h.push(text.clone()); (h.len(),same)
                };
                if n==2 {
                    assert_eq!(text,"B");
                    entered.notify_one();
                    if lost { std::future::pending::<()>().await; }
                    else {release.notified().await;}
                }
                if same {
                    return Json(json!({"ok":false,"error_code":400,"description":"Bad Request: message is not modified: specified new message content and reply markup are exactly the same as a current content and reply markup of the message"}));
                }
                receipt(rich,7,&text)
            }
        }
    }));
    let server = tokio::spawn(async move { axum::serve(socket, router).await.unwrap() });
    let bot =
        Bot::with_client("123:offline", reqwest::Client::builder().no_proxy().build().unwrap())
            .set_api_url(format!("http://{addr}").parse().unwrap());
    let config = DraftConfig {
        request_timeout: Duration::from_millis(300),
        min_update_interval: Duration::from_millis(10),
        coalesce_window: Duration::from_millis(10),
        retry_initial: Duration::from_millis(20),
        ..Default::default()
    };
    let (owner, sink) = Drafter::snapshots(make(bot), limiter, config).unwrap();
    let a = sink.push(payload("A")).unwrap();
    assert!(
        timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap().get() >= a.get()
    );
    sink.push(payload("B")).unwrap();
    timeout(Duration::from_secs(3), entered.notified()).await.unwrap();
    assert_eq!(&*history.lock().unwrap(), &["A", "B"]);
    let mut revision = None;
    for text in desired {
        revision = Some(sink.push(payload(text)).unwrap());
    }
    if !lost {
        release.notify_one();
    }
    assert_eq!(desired.last().copied(), Some(final_text));
    let delivered = timeout(Duration::from_secs(4), owner.flush()).await.unwrap().unwrap();
    assert!(delivered.get() >= revision.unwrap().get());
    assert_eq!(
        history.lock().unwrap().last().unwrap(),
        final_text,
        "flush success must match independent server state: lost={lost} desired={desired:?}"
    );
    let before = history.lock().unwrap().len();
    match timeout(Duration::from_secs(4), owner.finish(payload(final_text))).await.unwrap() {
        Ok(msg) => {
            assert_eq!(msg.chat.id, ChatId(7));
            assert_eq!(msg.id, MessageId(7));
            if rich {
                assert_eq!(
                    serde_json::to_value(msg).unwrap()["rich_message"]["blocks"][0]["text"],
                    final_text
                );
            } else {
                assert_eq!(msg.text(), Some(final_text));
            }
        }
        Err(DraftFinishError::AcknowledgedWithoutOutput { message_id }) => {
            assert_eq!(message_id, MessageId(7))
        }
        Err(err) => panic!("unexpected terminal result {err:?}; lost={lost} desired={desired:?}"),
    }
    {
        let h = history.lock().unwrap();
        assert_eq!(h.last().unwrap(), final_text);
        assert!(h.len() <= before + 1, "duplicate terminal edit {h:?}");
    }
    server.abort();
    let _ = server.await;
}

#[tokio::test]
async fn independent_drafter_desired_interleavings() {
    let mut count = 0;
    for row in include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/async-protocol-traces.tsv"
    ))
    .lines()
    .filter(|x| x.starts_with("drafter\t"))
    {
        let cols: Vec<_> = row.split('\t').collect();
        assert_eq!(cols.len(), 6);
        let flag = |x: &str| match x {
            "0" => false,
            "1" => true,
            _ => panic!("invalid model boolean"),
        };
        let lost = flag(cols[1]);
        let desired: Vec<_> = cols[2].split(',').collect();
        let rich = flag(cols[3]);
        let outbound = flag(cols[4]);
        let final_text = cols[5];
        match (rich, outbound) {
            (false, false) => {
                independent_drafter_desired_trace(
                    InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO),
                    |bot| EditInPlaceBackend::new(bot, ChatId(7)),
                    str::to_owned,
                    false,
                    lost,
                    &desired,
                    final_text,
                )
                .await
            }
            (false, true) => {
                independent_drafter_desired_trace(
                    outbound_limiter(),
                    |bot| EditInPlaceBackend::new(bot, ChatId(7)),
                    str::to_owned,
                    false,
                    lost,
                    &desired,
                    final_text,
                )
                .await
            }
            (true, false) => {
                independent_drafter_desired_trace(
                    InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO),
                    |bot| RichEditInPlaceBackend::new(bot, ChatId(7)),
                    |text| InputRichMessage::html(text),
                    true,
                    lost,
                    &desired,
                    final_text,
                )
                .await
            }
            (true, true) => {
                independent_drafter_desired_trace(
                    outbound_limiter(),
                    |bot| RichEditInPlaceBackend::new(bot, ChatId(7)),
                    |text| InputRichMessage::html(text),
                    true,
                    lost,
                    &desired,
                    final_text,
                )
                .await
            }
        }
        println!("TRACE {row}");
        count += 1;
    }
    assert_eq!(count, 32);
    println!("independent drafter desired-transition traces: {count}");
}

// Independent abort contract: deletion acknowledgement invalidates both
// address and payload receipt. A refused operation preserves receipt only
// when it proves no mutation/target loss. Uncertain delivery must not
// authorize a local no-op or a replacement send; an explicit subsequent
// update after confirmed deletion may start a new message.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum AbortCase {
    Deleted,
    Rejected,
    Missing,
    Unknown,
    Cancelled,
    Keep,
    NoTarget,
}

async fn abort_contract<P, B>(
    make: impl FnOnce(Bot, EditAbortPolicy) -> B,
    payload: impl Fn(&str) -> P,
    rich: bool,
    case: AbortCase,
) where
    P: Send + 'static,
    B: DrafterBackend<Preview = P, Error = DrafterRequestError>,
{
    let socket = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = socket.local_addr().unwrap();
    let history = Arc::new(Mutex::new(Vec::new()));
    let remote = history.clone();
    let entered = Arc::new(tokio::sync::Notify::new());
    let observed = entered.clone();
    let send_method = if rich { "sendrichmessage" } else { "sendmessage" };
    let router = Router::new().route(
        "/bot123:offline/{method}",
        post(move |axum::extract::Path(method): axum::extract::Path<String>, body: String| {
            let remote = remote.clone();
            let observed = observed.clone();
            async move {
                let method = method.to_ascii_lowercase();
                assert_eq!(wire_field(&body, "chat_id"), "7");
                let n = {
                    let mut calls = remote.lock().unwrap();
                    calls.push(method.clone());
                    calls.len()
                };
                if method == "deletemessage" {
                    assert_eq!(n, 2);
                    assert_eq!(wire_field(&body, "message_id"), "7");
                    observed.notify_one();
                    return match case {
                        AbortCase::Deleted => Json(json!({"ok":true,"result":true})),
                        AbortCase::Rejected => Json(json!({"ok":false,"error_code":400,
                                "description":"Bad Request: message can't be deleted"})),
                        AbortCase::Missing => Json(json!({"ok":false,"error_code":400,
                                "description":"Bad Request: message to delete not found"})),
                        AbortCase::Unknown => Json(json!({"ok":false,"error_code":500,
                                "description":"Internal Server Error"})),
                        AbortCase::Cancelled => std::future::pending().await,
                        _ => panic!("a no-request cleanup sent delete"),
                    };
                }
                assert_eq!(method, send_method);
                assert!(n == 1 || (case == AbortCase::Deleted && n == 3));
                let text = if rich {
                    serde_json::from_str::<Value>(&wire_field(&body, "rich_message")).unwrap()
                        ["html"]
                        .as_str()
                        .unwrap()
                        .to_owned()
                } else {
                    wire_field(&body, "text")
                };
                assert_eq!(text, "A");
                receipt(rich, if n == 1 { 7 } else { 8 }, "A")
            }
        }),
    );
    let server = tokio::spawn(async move { axum::serve(socket, router).await.unwrap() });
    let bot =
        Bot::with_client("123:offline", reqwest::Client::builder().no_proxy().build().unwrap())
            .set_api_url(format!("http://{addr}").parse().unwrap());
    let policy = if case == AbortCase::Keep {
        EditAbortPolicy::KeepPreview
    } else {
        EditAbortPolicy::DeletePreviewBestEffort
    };
    let mut backend = make(bot, policy);
    if case != AbortCase::NoTarget {
        timeout(Duration::from_secs(3), backend.update_outcome(payload("A")))
            .await
            .unwrap()
            .unwrap();
        assert_eq!(backend.preview_message_id(), Some(MessageId(7)));
        assert!(backend.preview_is_noop(&payload("A")));
    }
    if case == AbortCase::Cancelled {
        let abort = backend.abort();
        tokio::pin!(abort);
        timeout(Duration::from_secs(3), async {
            tokio::select! {
                _ = entered.notified() => {}
                _ = &mut abort => panic!("pending delete completed"),
            }
        })
        .await
        .unwrap();
        // Drop in the pending operation scope.
    } else {
        timeout(Duration::from_secs(3), backend.abort()).await.unwrap().unwrap();
    }
    match case {
        AbortCase::Deleted | AbortCase::NoTarget => {
            assert_eq!(backend.preview_message_id(), None);
            assert!(!backend.preview_is_noop(&payload("A")));
        }
        AbortCase::Keep | AbortCase::Rejected => {
            assert_eq!(backend.preview_message_id(), Some(MessageId(7)));
            assert!(backend.preview_is_noop(&payload("A")));
        }
        AbortCase::Missing | AbortCase::Unknown | AbortCase::Cancelled => {
            assert_eq!(backend.preview_message_id(), Some(MessageId(7)));
            assert!(!backend.preview_is_noop(&payload("A")));
        }
    }
    let observed_address =
        backend.preview_message_id().map_or_else(|| "-".to_owned(), |id| id.0.to_string());
    let observed_noop = u8::from(backend.preview_is_noop(&payload("A")));
    let observed_cleanup_calls = history.lock().unwrap().len();
    let failure = backend.take_cleanup_failure();
    let observed_failure = u8::from(failure.is_some());
    if matches!(case, AbortCase::Rejected | AbortCase::Missing | AbortCase::Unknown) {
        assert_eq!(failure.unwrap().message_id, MessageId(7));
    } else {
        assert!(failure.is_none());
    }
    assert!(backend.take_cleanup_failure().is_none());
    let mut observed_replacement = "-".to_owned();
    if case == AbortCase::Deleted {
        timeout(Duration::from_secs(3), backend.update_outcome(payload("A")))
            .await
            .unwrap()
            .unwrap();
        assert_eq!(backend.preview_message_id(), Some(MessageId(8)));
        assert!(backend.preview_is_noop(&payload("A")));
        observed_replacement = backend.preview_message_id().unwrap().0.to_string();
    }
    {
        let calls = history.lock().unwrap();
        let expected = match case {
            AbortCase::NoTarget => vec![],
            AbortCase::Keep => vec![send_method],
            AbortCase::Deleted => vec![send_method, "deletemessage", send_method],
            _ => vec![send_method, "deletemessage"],
        };
        assert_eq!(calls.iter().map(String::as_str).collect::<Vec<_>>(), expected);
    }
    // Keep libtest capture for the ordinary named-regression inventory.
    // The independent trace stage emits captured output with --show-output.
    println!(
        concat!("DRAFTER_ABORT_TRACE {}\t{:?}\t{}\t{}", "\t{}\t{}\t{}"),
        if rich { "rich" } else { "text" },
        case,
        observed_address,
        observed_noop,
        observed_failure,
        observed_cleanup_calls,
        observed_replacement,
    );
    server.abort();
}

#[tokio::test]
async fn independent_drafter_abort_lifecycle() {
    for case in [
        AbortCase::Deleted,
        AbortCase::Rejected,
        AbortCase::Missing,
        AbortCase::Unknown,
        AbortCase::Cancelled,
        AbortCase::Keep,
        AbortCase::NoTarget,
    ] {
        abort_contract(
            |bot, policy| EditInPlaceBackend::new(bot, ChatId(7)).abort_policy(policy),
            str::to_owned,
            false,
            case,
        )
        .await;
        abort_contract(
            |bot, policy| RichEditInPlaceBackend::new(bot, ChatId(7)).abort_policy(policy),
            |text| InputRichMessage::html(text),
            true,
            case,
        )
        .await;
    }
}

// Observe the worker's direct feedback separately from per-request queue
// completion; forward all ordinary limiter operations unchanged.
struct AbortFeedbackLimiter<L> {
    inner: L,
    observed: Arc<Mutex<Vec<(telorite::drafter::DrafterRateLimitScope, Duration)>>>,
}

impl<L: telorite::drafter::DrafterRateLimiter> telorite::drafter::DrafterRateLimiter
    for AbortFeedbackLimiter<L>
{
    async fn acquire(
        &self,
        key: telorite::drafter::DrafterRateLimitKey,
        priority: telorite::drafter::DrafterPriority,
        class: telorite::drafter::DrafterRequestClass,
    ) -> Result<telorite::drafter::DrafterPermit, telorite::drafter::DrafterAcquireError> {
        self.inner.acquire(key, priority, class).await
    }

    fn penalize(&self, scope: telorite::drafter::DrafterRateLimitScope, delay: Duration) {
        self.observed.lock().unwrap().push((scope, delay));
        self.inner.penalize(scope, delay);
    }

    fn completion_handles_retry_after(&self) -> bool {
        self.inner.completion_handles_retry_after()
    }

    fn request_context(
        &self,
        permit: telorite::drafter::DrafterPermit,
        key: telorite::drafter::DrafterRateLimitKey,
        priority: telorite::drafter::DrafterPriority,
    ) -> Result<telorite::drafter::DrafterRequestContext, telorite::drafter::DrafterPermit> {
        self.inner.request_context(permit, key, priority)
    }

    fn uses_request_scheduler(&self) -> bool {
        self.inner.uses_request_scheduler()
    }
}

struct AbortFeedbackObserver(tokio::sync::mpsc::UnboundedSender<telorite::outbound::OutboundEvent>);

impl telorite::outbound::OutboundObserver for AbortFeedbackObserver {
    fn observe(&self, event: telorite::outbound::OutboundEvent) {
        let _ = self.0.send(event);
    }
}

// The actor completion ACK and snapshot do not acknowledge observer delivery:
// callbacks execute on a separate OS thread. After all fixture operations
// complete, remove that observer, synchronize actor removal, and read through
// EOF. Dropping the actor's sender drains every buffered callback before the
// dedicated observer's final sender drops. Timeout or actor loss is a failure,
// not evidence of zero observed completions.
async fn drain_cleanup_completions(
    queue: &telorite::outbound::OutboundQueue,
    mut events: tokio::sync::mpsc::UnboundedReceiver<telorite::outbound::OutboundEvent>,
) -> Vec<telorite::outbound::OutboundCompletion> {
    timeout(Duration::from_secs(3), async {
        queue.handle().clear_observer();
        assert!(queue.handle().snapshot().await.is_some(), "observer removal actor unavailable");
        let mut outcomes = Vec::new();
        while let Some(event) = events.recv().await {
            if let telorite::outbound::OutboundEventKind::Completed { outcome } = event.kind {
                outcomes.push(outcome);
            }
        }
        outcomes
    })
    .await
    .expect("observer did not drain to EOF")
}

// A typed refusal from a synthetic cleanup request is feedback even when
// the public best-effort abort succeeds. Inspect only feedback ownership
// and completed operations; no subsequent request is attempted during it.
async fn abort_typed_feedback<P, B, L>(
    make: impl FnOnce(Bot) -> B,
    payload: impl Fn(&str) -> P,
    rich: bool,
    limiter: L,
    worker_owns_feedback: bool,
) where
    P: Clone + Send + Sync + 'static,
    B: DrafterBackend<Preview = P, Final = P, Error = DrafterRequestError>,
    L: telorite::drafter::DrafterRateLimiter,
{
    use telorite::drafter::{DrafterMetricsCollector, DrafterRateLimitScope};
    let socket = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = socket.local_addr().unwrap();
    let history = Arc::new(Mutex::new(Vec::new()));
    let remote = history.clone();
    let send_method = if rich { "sendrichmessage" } else { "sendmessage" };
    let router = Router::new().route(
        "/bot123:offline/{method}",
        post(move |axum::extract::Path(method): axum::extract::Path<String>, body: String| {
            let remote = remote.clone();
            async move {
                assert_eq!(wire_field(&body, "chat_id"), "7");
                let method = method.to_ascii_lowercase();
                let n = {
                    let mut calls = remote.lock().unwrap();
                    calls.push(method.clone());
                    calls.len()
                };
                if n == 1 {
                    assert_eq!(method, send_method);
                    receipt(rich, 7, "A")
                } else {
                    assert_eq!(n, 2);
                    assert_eq!(method, "deletemessage");
                    assert_eq!(wire_field(&body, "message_id"), "7");
                    Json(json!({"ok":false,"error_code":429,
                            "description":"Too Many Requests: retry after 1",
                            "parameters":{"retry_after":1}}))
                }
            }
        }),
    );
    let server = tokio::spawn(async move { axum::serve(socket, router).await.unwrap() });
    let bot =
        Bot::with_client("123:offline", reqwest::Client::builder().no_proxy().build().unwrap())
            .set_api_url(format!("http://{addr}").parse().unwrap());
    let direct = Arc::new(Mutex::new(Vec::new()));
    let metrics = Arc::new(DrafterMetricsCollector::default());
    let limiter = AbortFeedbackLimiter { inner: limiter, observed: direct.clone() };
    let config = DraftConfig {
        min_update_interval: Duration::from_millis(10),
        coalesce_window: Duration::from_millis(10),
        request_timeout: Duration::from_secs(2),
        ..DraftConfig::default()
    };
    let (owner, sink) =
        Drafter::snapshots_with_observer(make(bot), limiter, config, metrics.clone()).unwrap();
    sink.push(payload("A")).unwrap();
    timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
    // Best-effort keeps the public abort result while observing typed feedback.
    timeout(Duration::from_secs(3), owner.abort()).await.unwrap().unwrap();
    let snapshot = metrics.snapshot();
    assert_eq!(snapshot.rate_limit_count, 1);
    assert_eq!(snapshot.cleanup_failures, 1);
    assert_eq!(snapshot.final_failures, 0);
    {
        let direct = direct.lock().unwrap();
        if worker_owns_feedback {
            assert_eq!(
                direct.as_slice(),
                &[(DrafterRateLimitScope::Global, Duration::from_secs(1))]
            );
        } else {
            assert!(direct.is_empty(), "the completion owner already handled feedback");
        }
    }
    {
        let calls = history.lock().unwrap();
        assert_eq!(
            calls.iter().map(String::as_str).collect::<Vec<_>>(),
            [send_method, "deletemessage"]
        );
    }
    server.abort();
    let _ = server.await;
}

async fn abort_feedback_case<L: telorite::drafter::DrafterRateLimiter>(
    rich: bool,
    limiter: L,
    worker_owns_feedback: bool,
) {
    if rich {
        abort_typed_feedback(
            |bot| {
                RichEditInPlaceBackend::new(bot, ChatId(7))
                    .abort_policy(EditAbortPolicy::DeletePreviewBestEffort)
            },
            |text| InputRichMessage::html(text),
            true,
            limiter,
            worker_owns_feedback,
        )
        .await;
    } else {
        abort_typed_feedback(
            |bot| {
                EditInPlaceBackend::new(bot, ChatId(7))
                    .abort_policy(EditAbortPolicy::DeletePreviewBestEffort)
            },
            str::to_owned,
            false,
            limiter,
            worker_owns_feedback,
        )
        .await;
    }
}

#[tokio::test]
async fn abort_typed_retry_guidance_single_owner() {
    use telorite::outbound::{
        AgingPolicy, OutboundCompletion, OutboundLimits, OutboundQueue, OutboundScope,
        OutboundSettings,
    };
    for rich in [false, true] {
        abort_feedback_case(rich, InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO), true)
            .await;

        let (sender, events) = tokio::sync::mpsc::unbounded_channel();
        let queue = OutboundQueue::new_spawn(OutboundSettings {
            limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
            queue_capacity: 16,
            aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
        })
        .unwrap()
        .with_observer(Arc::new(AbortFeedbackObserver(sender)));
        // Synchronize observer admission before issuing fixture operations.
        let _ = queue.handle().snapshot().await.unwrap();
        let limiter = telorite::drafter::DrafterOutboundLimiter::new(queue.clone());
        abort_feedback_case(rich, limiter, false).await;
        // The per-request completion owner must observe the typed response,
        // not simply suppress a second direct callback. No new acquisition.
        let outcomes = drain_cleanup_completions(&queue, events).await;
        assert_eq!(
            outcomes,
            [
                OutboundCompletion::Success,
                OutboundCompletion::RetryAfter {
                    scope: OutboundScope::Global,
                    duration: Duration::from_secs(1),
                },
            ]
        );
        let snapshot = queue.handle().snapshot().await.unwrap();
        assert_eq!(snapshot.pending, 0);
        assert_eq!(snapshot.in_flight, 0);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CleanupOwnerProfile {
    Legacy,
    ContextUnused,
    ContextExecuted,
}

#[derive(Clone, Copy, Debug)]
enum CleanupOwnerPath {
    Abort,
    CommitSuccess,
    FinishSuccess,
    CommitRejected,
    FinishRejected,
}

struct CustomCleanupFeedback {
    profile: CleanupOwnerProfile,
    path: CleanupOwnerPath,
    suppressed: bool,
    context: Option<telorite::drafter::DrafterRequestContext>,
    failure: Option<telorite::drafter::CleanupFailure<DrafterRequestError>>,
    cleanups: Arc<Mutex<usize>>,
}

impl CustomCleanupFeedback {
    fn retry_error() -> telorite::RequestError {
        telorite::RequestError::RetryAfter(telorite::types::Seconds::from_seconds(1))
    }

    async fn terminal(&mut self, payload: &str) -> Result<String, DrafterRequestError> {
        let rejected = matches!(
            self.path,
            CleanupOwnerPath::CommitRejected | CleanupOwnerPath::FinishRejected
        );
        let result = || {
            if rejected {
                Err(telorite::RequestError::Api(telorite::ApiError::Unknown(
                    "synthetic refusal".into(),
                )))
            } else {
                Ok(payload.to_owned())
            }
        };
        if let Some(mut context) = self.context.take() {
            context
                .execute(telorite::drafter::DrafterRequestClass::Send, || async { result() })
                .await
        } else {
            result().map_err(DrafterRequestError::Inner)
        }
    }

    async fn cleanup(&mut self) -> Result<(), DrafterRequestError> {
        *self.cleanups.lock().unwrap() += 1;
        let error = if let Some(mut context) = self.context.take() {
            if self.profile == CleanupOwnerProfile::ContextExecuted {
                context
                    .execute(telorite::drafter::DrafterRequestClass::Mutation, || async {
                        Err::<(), _>(Self::retry_error())
                    })
                    .await
                    .unwrap_err()
            } else {
                context.cancel_unused().await;
                DrafterRequestError::Inner(Self::retry_error())
            }
        } else {
            DrafterRequestError::Inner(Self::retry_error())
        };
        if self.suppressed {
            self.failure =
                Some(telorite::drafter::CleanupFailure { message_id: MessageId(7), error });
            Ok(())
        } else {
            Err(error)
        }
    }
}

impl DrafterBackend for CustomCleanupFeedback {
    type Preview = String;
    type Final = String;
    type SegmentOutput = String;
    type Output = String;
    type Error = DrafterRequestError;

    fn capabilities(&self) -> telorite::drafter::DrafterCapabilities {
        telorite::drafter::DrafterCapabilities {
            mode: telorite::drafter::DrafterMode::StatusEditThenSendFinal,
            expires_without_refresh: false,
            supports_draft_thinking: false,
            supports_rich_preview: false,
        }
    }
    fn supports_request_scheduler(&self) -> bool {
        self.profile != CleanupOwnerProfile::Legacy
    }
    fn set_request_context(&mut self, context: Option<telorite::drafter::DrafterRequestContext>) {
        self.context = context;
    }
    fn cleanup_after_delivery_possible(&self) -> bool {
        true
    }
    fn abort_request_possible(&self) -> bool {
        true
    }
    fn preview_message_id(&self) -> Option<MessageId> {
        Some(MessageId(7))
    }
    async fn update(&mut self, _: String) -> Result<telorite::drafter::PreviewAck, Self::Error> {
        if let Some(context) = self.context.take() {
            context.cancel_unused().await;
        }
        Ok(telorite::drafter::PreviewAck)
    }
    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.terminal(payload).await
    }
    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.terminal(payload).await
    }
    async fn cleanup_after_delivery(&mut self) -> Result<(), Self::Error> {
        self.cleanup().await
    }
    async fn abort(&mut self) -> Result<(), Self::Error> {
        self.cleanup().await
    }
    fn take_cleanup_failure(&mut self) -> Option<telorite::drafter::CleanupFailure<Self::Error>> {
        self.failure.take()
    }
    fn classify_error(
        &self,
        _: telorite::drafter::DrafterOperation,
        error: &Self::Error,
    ) -> telorite::drafter::DrafterErrorDisposition {
        let class = match error {
            DrafterRequestError::Inner(telorite::RequestError::RetryAfter(_)) => {
                telorite::drafter::DrafterErrorClass::RetryAfter {
                    delay: Duration::from_secs(1),
                    scope: telorite::drafter::DrafterRateLimitScope::Global,
                }
            }
            _ => telorite::drafter::DrafterErrorClass::Permanent,
        };
        telorite::drafter::DrafterErrorDisposition { class, delivery: DeliveryCertainty::Rejected }
    }
}

async fn custom_cleanup_feedback_case<L: telorite::drafter::DrafterRateLimiter>(
    profile: CleanupOwnerProfile,
    path: CleanupOwnerPath,
    suppressed: bool,
    limiter: L,
    direct_expected: bool,
) -> (usize, &'static str) {
    use telorite::drafter::{DraftAbortError, DrafterMetricsCollector, DrafterRateLimitScope};
    let direct = Arc::new(Mutex::new(Vec::new()));
    let cleanups = Arc::new(Mutex::new(0));
    let metrics = Arc::new(DrafterMetricsCollector::default());
    let backend = CustomCleanupFeedback {
        profile,
        path,
        suppressed,
        context: None,
        failure: None,
        cleanups: cleanups.clone(),
    };
    let limiter = AbortFeedbackLimiter { inner: limiter, observed: direct.clone() };
    let (mut owner, _sink) =
        Drafter::snapshots_with_observer(backend, limiter, DraftConfig::default(), metrics.clone())
            .unwrap();
    let public = match path {
        CleanupOwnerPath::Abort => {
            let result = timeout(Duration::from_secs(3), owner.abort()).await.unwrap();
            let public = if result.is_ok() { "ok" } else { "error" };
            if suppressed {
                assert!(result.is_ok());
            } else {
                assert!(matches!(result, Err(DraftAbortError::Backend(_))));
            }
            public
        }
        CleanupOwnerPath::CommitSuccess => {
            assert_eq!(
                timeout(Duration::from_secs(3), owner.commit_segment("B".into()))
                    .await
                    .unwrap()
                    .unwrap(),
                "B"
            );
            "ok"
        }
        CleanupOwnerPath::FinishSuccess => {
            assert_eq!(
                timeout(Duration::from_secs(3), owner.finish("B".into())).await.unwrap().unwrap(),
                "B"
            );
            "ok"
        }
        CleanupOwnerPath::CommitRejected => {
            assert!(matches!(
                timeout(Duration::from_secs(3), owner.commit_segment("B".into())).await.unwrap(),
                Err(DraftCommitError::Backend { delivery: DeliveryCertainty::Rejected, .. })
            ));
            "error"
        }
        CleanupOwnerPath::FinishRejected => {
            assert!(matches!(
                timeout(Duration::from_secs(3), owner.finish("B".into())).await.unwrap(),
                Err(DraftFinishError::Backend { delivery: DeliveryCertainty::Rejected, .. })
            ));
            "error"
        }
    };
    assert_eq!(*cleanups.lock().unwrap(), 1, "{profile:?} {path:?} {suppressed}");
    let result = metrics.snapshot();
    assert_eq!(result.rate_limit_count, 1);
    assert_eq!(result.cleanup_failures, 1);
    let direct = direct.lock().unwrap();
    if direct_expected {
        assert_eq!(&*direct, &[(DrafterRateLimitScope::Global, Duration::from_secs(1))]);
    } else {
        assert!(direct.is_empty());
    }
    (direct.len(), public)
}

#[tokio::test]
async fn custom_cleanup_retry_guidance_single_owner_matrix() {
    use telorite::outbound::{
        AgingPolicy, OutboundCompletion, OutboundLimits, OutboundQueue, OutboundScope,
        OutboundSettings,
    };
    let mut expected = include_str!("fixtures/cleanroom/cleanup-feedback-ownership.tsv")
        .lines()
        .filter(|line| !line.starts_with('#'));
    for profile in [
        CleanupOwnerProfile::Legacy,
        CleanupOwnerProfile::ContextUnused,
        CleanupOwnerProfile::ContextExecuted,
    ] {
        for path in [
            CleanupOwnerPath::Abort,
            CleanupOwnerPath::CommitSuccess,
            CleanupOwnerPath::FinishSuccess,
            CleanupOwnerPath::CommitRejected,
            CleanupOwnerPath::FinishRejected,
        ] {
            for suppressed in [false, true] {
                let (direct, public) = custom_cleanup_feedback_case(
                    profile,
                    path,
                    suppressed,
                    InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO),
                    true,
                )
                .await;
                assert_eq!(
                    expected.next(),
                    Some(
                        format!(
                            "{profile:?}\t{path:?}\t{suppressed}\tLocal\t{direct}\t0\t{public}"
                        )
                        .as_str()
                    )
                );
                let (sender, events) = tokio::sync::mpsc::unbounded_channel();
                let queue = OutboundQueue::new_spawn(OutboundSettings {
                    limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
                    queue_capacity: 16,
                    aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
                })
                .unwrap()
                .with_observer(Arc::new(AbortFeedbackObserver(sender)));
                let _ = queue.handle().snapshot().await.unwrap();
                let owned = profile == CleanupOwnerProfile::ContextExecuted;
                let (direct, public) = custom_cleanup_feedback_case(
                    profile,
                    path,
                    suppressed,
                    telorite::drafter::DrafterOutboundLimiter::new(queue.clone()),
                    !owned,
                )
                .await;
                let snapshot = queue.handle().snapshot().await.unwrap();
                assert_eq!(snapshot.pending, 0);
                assert_eq!(snapshot.in_flight, 0);
                let completions = drain_cleanup_completions(&queue, events).await;
                let mut expected_completions = Vec::new();
                match path {
                    CleanupOwnerPath::Abort => {}
                    CleanupOwnerPath::CommitSuccess | CleanupOwnerPath::FinishSuccess => {
                        expected_completions.push(OutboundCompletion::Success);
                    }
                    CleanupOwnerPath::CommitRejected | CleanupOwnerPath::FinishRejected => {
                        expected_completions.push(OutboundCompletion::Failed);
                    }
                }
                match profile {
                    CleanupOwnerProfile::Legacy => {}
                    CleanupOwnerProfile::ContextUnused => {
                        expected_completions.push(OutboundCompletion::NoRequest)
                    }
                    CleanupOwnerProfile::ContextExecuted => {
                        expected_completions.push(OutboundCompletion::RetryAfter {
                            scope: OutboundScope::Global,
                            duration: Duration::from_secs(1),
                        })
                    }
                }
                assert_eq!(completions, expected_completions, "{profile:?} {path:?} {suppressed}");
                let completed_retry = completions
                    .iter()
                    .filter(|outcome| matches!(outcome, OutboundCompletion::RetryAfter { .. }))
                    .count();
                assert_eq!(
                    completed_retry,
                    usize::from(owned),
                    "{profile:?} {path:?} {suppressed}"
                );
                assert_eq!(
                    expected.next(),
                    Some(
                        format!(
                            "{profile:?}\t{path:?}\t{suppressed}\tOutbound\t{}\t{}\t{}",
                            direct, completed_retry, public
                        )
                        .as_str()
                    )
                );
            }
        }
    }
    assert_eq!(expected.next(), None);
}

// A custom limiter may provide a request context carrying a non-owning permit.
// This distinguishes actual completion ownership from installed context alone.
struct NonOwningContextLimiter(telorite::drafter::DrafterOutboundLimiter);
impl telorite::drafter::DrafterRateLimiter for NonOwningContextLimiter {
    async fn acquire(
        &self,
        _: telorite::drafter::DrafterRateLimitKey,
        _: telorite::drafter::DrafterPriority,
        _: telorite::drafter::DrafterRequestClass,
    ) -> Result<telorite::drafter::DrafterPermit, telorite::drafter::DrafterAcquireError> {
        Ok(telorite::drafter::DrafterPermit::new())
    }
    fn penalize(&self, scope: telorite::drafter::DrafterRateLimitScope, delay: Duration) {
        telorite::drafter::DrafterRateLimiter::penalize(&self.0, scope, delay);
    }
    fn completion_handles_retry_after(&self) -> bool {
        true
    }
    fn uses_request_scheduler(&self) -> bool {
        true
    }
    fn request_context(
        &self,
        permit: telorite::drafter::DrafterPermit,
        key: telorite::drafter::DrafterRateLimitKey,
        priority: telorite::drafter::DrafterPriority,
    ) -> Result<telorite::drafter::DrafterRequestContext, telorite::drafter::DrafterPermit> {
        telorite::drafter::DrafterRateLimiter::request_context(&self.0, permit, key, priority)
    }
}

#[tokio::test]
async fn cleanup_context_without_owning_permit_reports_direct_feedback() {
    use telorite::outbound::{AgingPolicy, OutboundLimits, OutboundQueue, OutboundSettings};
    for suppressed in [false, true] {
        let (sender, events) = tokio::sync::mpsc::unbounded_channel();
        let queue = OutboundQueue::new_spawn(OutboundSettings {
            limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
            queue_capacity: 16,
            aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
        })
        .unwrap()
        .with_observer(Arc::new(AbortFeedbackObserver(sender)));
        let _ = queue.handle().snapshot().await.unwrap();
        custom_cleanup_feedback_case(
            CleanupOwnerProfile::ContextExecuted,
            CleanupOwnerPath::Abort,
            suppressed,
            NonOwningContextLimiter(telorite::drafter::DrafterOutboundLimiter::new(queue.clone())),
            true,
        )
        .await;
        let snapshot = queue.handle().snapshot().await.unwrap();
        assert_eq!(snapshot.pending, 0);
        assert_eq!(snapshot.in_flight, 0);
        let completions = drain_cleanup_completions(&queue, events).await;
        assert!(completions.is_empty(), "non-owning context produced a queue completion");
    }
}
