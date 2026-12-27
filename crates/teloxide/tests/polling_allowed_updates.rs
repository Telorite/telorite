mod support;

use std::{io::Write, time::Duration};

use futures::StreamExt;
use serde_json::{json, Value};
use support::read_http_request;
use telorite::{
    prelude::*,
    types::AllowedUpdate,
    update_listeners::{AsUpdateStream, Polling, UpdateListener},
};
use tokio::net::TcpListener;

struct Exchange {
    allowed: Option<Value>,
    offset: i64,
    accepts: bool,
    updates: Vec<Value>,
}

impl Exchange {
    fn new(allowed: Option<Value>, offset: i64, accepts: bool, update: Option<u32>) -> Self {
        Self {
            allowed,
            offset,
            accepts,
            updates: update
                .into_iter()
                .map(|id| json!({"update_id": id, "future_update": {}}))
                .collect(),
        }
    }
}

async fn serve(listener: TcpListener, exchanges: Vec<Exchange>) {
    for (index, exchange) in exchanges.into_iter().enumerate() {
        let (socket, _) = listener.accept().await.unwrap();
        let mut socket = socket.into_std().unwrap();
        socket.set_nonblocking(false).unwrap();
        tokio::task::spawn_blocking(move || {
            socket.set_write_timeout(Some(Duration::from_secs(2))).unwrap();
            let raw = read_http_request(&mut socket);
            let (head, body) = std::str::from_utf8(&raw).unwrap().split_once("\r\n\r\n").unwrap();
            assert!(head.starts_with("POST /bot123:offline/GetUpdates "), "{head}");
            let body: Value = serde_json::from_str(body).unwrap();
            assert_eq!(body.get("allowed_updates"), exchange.allowed.as_ref(), "request {}", index + 1);
            assert_eq!(body["offset"], json!(exchange.offset), "request {}", index + 1);
            let (status, response) = if exchange.accepts {
                ("200 OK", json!({"ok": true, "result": exchange.updates}))
            } else {
                ("400 Bad Request", json!({"ok": false, "error_code": 400, "description": "Bad Request: offline fixture"}))
            };
            let response = response.to_string();
            write!(
                socket,
                "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{response}",
                response.len()
            )
            .unwrap();
        })
        .await
        .unwrap();
    }
}

async fn exercise(
    configuration: Option<Vec<AllowedUpdate>>,
    discard_pending: bool,
    exchanges: Vec<Exchange>,
    visible_id: Option<u32>,
) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap()).parse().unwrap();
    let mut builder = Polling::builder(Bot::new("123:offline").set_api_url(url))
        .backoff_strategy(|_| Duration::ZERO);
    if let Some(configuration) = configuration {
        builder = builder.allowed_updates(configuration);
    }
    if discard_pending {
        builder = builder.drop_pending_updates();
    }
    let mut polling = builder.build();
    let stop = polling.stop_token();
    let mut stream = Box::pin(polling.as_stream());
    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            assert!(stream.next().await.unwrap().is_err(), "the first request must fail");
            if let Some(id) = visible_id {
                assert_eq!(stream.next().await.unwrap().unwrap().id.0, id);
            }
            stop.stop();
            assert!(stream.next().await.is_none());
        });
    })
    .await
    .expect("scripted request sequence completes");
}

#[tokio::test]
async fn nonempty_selection_repeats_until_acknowledged() {
    let pick = Some(json!(["message"]));
    exercise(
        Some(vec![AllowedUpdate::Message]),
        false,
        vec![
            Exchange::new(pick.clone(), 0, false, None),
            Exchange::new(pick, 0, true, None),
            Exchange::new(None, 0, true, Some(42)),
            Exchange::new(None, 43, true, None),
        ],
        Some(42),
    )
    .await;
}

#[tokio::test]
async fn explicit_empty_selection_is_not_an_omitted_field() {
    exercise(
        Some(vec![]),
        false,
        vec![
            Exchange::new(Some(json!([])), 0, false, None),
            Exchange::new(Some(json!([])), 0, true, Some(42)),
            Exchange::new(None, 43, true, None),
        ],
        Some(42),
    )
    .await;
}

#[tokio::test]
async fn omitted_selection_stays_omitted() {
    exercise(
        None,
        false,
        vec![
            Exchange::new(None, 0, false, None),
            Exchange::new(None, 0, true, Some(42)),
            Exchange::new(None, 43, true, None),
        ],
        Some(42),
    )
    .await;
}

#[tokio::test]
async fn discard_pending_acknowledges_the_selection_without_yielding_old_update() {
    let pick = Some(json!(["message"]));
    exercise(
        Some(vec![AllowedUpdate::Message]),
        true,
        vec![
            Exchange::new(pick.clone(), -1, false, None),
            Exchange::new(pick, -1, true, Some(41)),
            Exchange::new(None, 42, true, Some(42)),
            Exchange::new(None, 43, true, None),
        ],
        Some(42),
    )
    .await;
}

#[tokio::test]
async fn stopping_before_acknowledgement_preserves_the_pending_selection() {
    let pick = Some(json!(["message"]));
    exercise(
        Some(vec![AllowedUpdate::Message]),
        false,
        vec![Exchange::new(pick.clone(), 0, false, None), Exchange::new(pick, 0, true, None)],
        None,
    )
    .await;
}

#[tokio::test]
async fn recreated_stream_resends_selection_and_resumes_after_the_last_issued_id() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap()).parse().unwrap();
    let mut polling = Polling::builder(Bot::new("123:offline").set_api_url(url))
        .allowed_updates(vec![AllowedUpdate::Message])
        .build();
    let pick = Some(json!(["message"]));
    let mut first = Exchange::new(pick.clone(), 0, true, Some(u32::MAX - 1));
    first.updates.push(json!({"update_id": u32::MAX, "future_update": {}}));
    let exchanges = vec![
        first,
        Exchange::new(pick, i64::from(u32::MAX), true, Some(u32::MAX)),
        Exchange::new(None, 4_294_967_296, true, None),
    ];

    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let mut first = Box::pin(polling.as_stream());
            assert_eq!(first.next().await.unwrap().unwrap().id.0, u32::MAX - 1);
            drop(first);

            let stop = polling.stop_token();
            let mut next = Box::pin(polling.as_stream());
            assert_eq!(next.next().await.unwrap().unwrap().id.0, u32::MAX);
            stop.stop();
            assert!(next.next().await.is_none());
        });
    })
    .await
    .expect("resumed polling and final acknowledgement complete");
}

#[cfg(feature = "webhooks-axum")]
async fn exercise_dispatcher_subscription<L>(
    make_listener: impl FnOnce(Bot) -> L,
    expected: Value,
    deliver_message: bool,
) where
    L: UpdateListener + Send,
    L::Err: std::fmt::Debug,
{
    use axum::{routing::post, Json, Router};
    use telorite::error_handlers::IgnoringErrorHandler;

    let socket = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = socket.local_addr().unwrap();
    let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel();
    let router = Router::new().route(
        "/bot123:offline/GetMe",
        post(|| async {
            Json(json!({"ok":true,"result":{
                "id":1,"is_bot":true,"first_name":"Demo","username":"fixture_bot",
                "can_join_groups":true,"can_read_all_group_messages":false,
                "supports_inline_queries":false,"needs_inline_query_location":false,
                "can_connect_to_business":false,"supports_guest_queries":false,
                "supports_join_request_queries":false,"has_topics_enabled":false,
                "allows_users_to_create_topics":false,"has_topic_sidebar":false,
                "can_manage_bots":false,"has_main_web_app":false
            }}))
        }),
    );
    let sent = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let router = router.route(
        "/bot123:offline/GetUpdates",
        post(move |Json(body): Json<Value>| {
            let tx = tx.clone();
            let sent = sent.clone();
            async move {
                let _ = tx.send(body);
                let updates = if deliver_message && !sent.swap(true, std::sync::atomic::Ordering::SeqCst) {
                    json!([{"update_id":42,"message":{"message_id":9,"date":1,"chat":{"id":7,"type":"private","first_name":"fixture"},"text":"fixture"}}])
                } else { json!([]) };
                Json(json!({"ok":true,"result":updates}))
            }
        }),
    );
    let server = tokio::spawn(async move { axum::serve(socket, router).await.unwrap() });
    let bot =
        Bot::with_client("123:offline", reqwest::Client::builder().no_proxy().build().unwrap())
            .set_api_url(format!("http://{addr}").parse().unwrap());
    let listener = make_listener(bot.clone());
    let handled = std::sync::Arc::new(tokio::sync::Notify::new());
    let handled_count = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let handler = Update::filter_message().endpoint({
        let handled = handled.clone();
        let handled_count = handled_count.clone();
        move |message: telorite::types::Message| {
            let handled = handled.clone();
            let handled_count = handled_count.clone();
            async move {
                assert_eq!(message.id, telorite::types::MessageId(9));
                handled_count.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                handled.notify_one();
                Ok::<(), ()>(())
            }
        }
    });
    let mut dispatcher = Dispatcher::builder(bot, handler).build();
    let token = dispatcher.shutdown_token();
    let first = tokio::time::timeout(Duration::from_secs(5), async {
        let run = dispatcher.try_dispatch_with_listener(listener, IgnoringErrorHandler::new());
        let control = async {
            let first = rx.recv().await.unwrap();
            if deliver_message {
                handled.notified().await;
            }
            token.shutdown().unwrap().await;
            first
        };
        let (result, first) = tokio::join!(run, control);
        result.unwrap();
        first
    })
    .await
    .unwrap();
    server.abort();
    assert_eq!(first["allowed_updates"], expected);
    if deliver_message {
        assert_eq!(handled_count.load(std::sync::atomic::Ordering::SeqCst), 1);
        assert!(
            std::iter::from_fn(|| rx.try_recv().ok()).any(|body| body["offset"] == 43),
            "delivered update must be acknowledged"
        );
    }
}

// Explicit subscriptions belong to the listener, not to the dispatcher hint.
// A listener with no explicit subscription uses the message handler's hint.
// Exercise the real dispatcher for both listener modes, including shutdown.
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_durable_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |bot| {
            Polling::builder(bot)
                .allowed_updates(vec![AllowedUpdate::Message, AllowedUpdate::MessageReaction])
                .try_build_durable(|_| std::future::ready(Ok(())))
                .unwrap()
        },
        json!(["message", "message_reaction"]),
        false,
    )
    .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_ordinary_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |bot| {
            Polling::builder(bot)
                .allowed_updates(vec![AllowedUpdate::Message, AllowedUpdate::MessageReaction])
                .build()
        },
        json!(["message", "message_reaction"]),
        false,
    )
    .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_durable_empty_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |bot| {
            Polling::builder(bot)
                .allowed_updates(vec![])
                .try_build_durable(|_| std::future::ready(Ok(())))
                .unwrap()
        },
        json!([]),
        false,
    )
    .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_ordinary_empty_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |bot| Polling::builder(bot).allowed_updates(vec![]).build(),
        json!([]),
        false,
    )
    .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_durable_inferred_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |bot| Polling::builder(bot).try_build_durable(|_| std::future::ready(Ok(()))).unwrap(),
        json!(["message"]),
        false,
    )
    .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_ordinary_inferred_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |bot| Polling::builder(bot).build(),
        json!(["message"]),
        false,
    )
    .await;
}

#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_ordinary_dispatcher_delivers_and_acknowledges_message() {
    exercise_dispatcher_subscription(|bot| Polling::builder(bot).build(), json!(["message"]), true)
        .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_durable_dispatcher_delivers_and_acknowledges_message() {
    exercise_dispatcher_subscription(
        |bot| Polling::builder(bot).try_build_durable(|_| std::future::ready(Ok(()))).unwrap(),
        json!(["message"]),
        true,
    )
    .await;
}
