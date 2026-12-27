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
    sink.push(InputRichMessage::html("C")).unwrap();
    timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
    let output = timeout(Duration::from_secs(3), owner.finish(InputRichMessage::html("D")))
        .await
        .unwrap()
        .unwrap();
    assert_eq!(output.chat.id, ChatId(7));
    assert_eq!(output.id, MessageId(8));
    assert_eq!(output.text(), None);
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
