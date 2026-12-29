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
    final_ack: bool,
}

impl Exchange {
    fn new(allowed: Option<Value>, offset: i64, accepts: bool, update: Option<u32>) -> Self {
        Self {
            allowed,
            offset,
            accepts,
            final_ack: false,
            updates: update
                .into_iter()
                .map(|id| json!({"update_id": id, "future_update": {}}))
                .collect(),
        }
    }
    fn final_ack(offset: i64) -> Self {
        Self { final_ack: true, ..Self::new(None, offset, true, None) }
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
            if exchange.final_ack {
                assert_eq!(body["timeout"], 0);
                assert_eq!(body["limit"], 1);
            }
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

type AdmissionLog = std::sync::Arc<std::sync::Mutex<Vec<u32>>>;

fn record_admission(
    log: AdmissionLog,
) -> impl FnMut(Update) -> std::future::Ready<Result<(), telorite::update_listeners::AdmissionUnconfirmed>>
{
    move |update| {
        log.lock().unwrap().push(update.id.0);
        std::future::ready(Ok(()))
    }
}

// Independent generation contract: a failed first request retains the
// explicit selection; recreation re-sends it, without rewinding delivery.
#[tokio::test]
async fn explicit_selection_recreation_delivery_ack_matrix() {
    for empty in [false, true] {
        let selection = if empty { vec![] } else { vec![AllowedUpdate::Message] };
        let expected = if empty { json!([]) } else { json!(["message"]) };
        for durable in [false, true] {
            let socket = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let url = format!("http://{}", socket.local_addr().unwrap()).parse().unwrap();
            let client = reqwest::Client::builder()
                .no_proxy()
                .redirect(reqwest::redirect::Policy::none())
                .build()
                .unwrap();
            let builder =
                Polling::builder(Bot::with_client("123:offline", client).set_api_url(url))
                    .allowed_updates(selection.clone())
                    .backoff_strategy(|_| Duration::ZERO);
            let log = AdmissionLog::default();
            let exchanges = vec![
                Exchange::new(Some(expected.clone()), 0, false, None),
                Exchange::new(Some(expected.clone()), 0, true, Some(42)),
                Exchange::new(Some(expected.clone()), 43, true, Some(43)),
                Exchange::final_ack(44),
            ];
            let check = async {
                if durable {
                    let listener =
                        builder.try_build_durable(record_admission(log.clone())).unwrap();
                    recreate_and_stop(listener).await;
                    assert_eq!(&*log.lock().unwrap(), &[42, 43]);
                } else {
                    recreate_and_stop(builder.build()).await;
                    assert!(log.lock().unwrap().is_empty());
                }
            };
            tokio::time::timeout(Duration::from_secs(10), async {
                tokio::join!(serve(socket, exchanges), check);
            })
            .await
            .expect("explicit selection generation trace completes");
        }
    }
}

async fn recreate_and_stop<L: UpdateListener>(mut listener: L)
where
    L::Err: std::fmt::Debug,
{
    let mut stream = Box::pin(listener.as_stream());
    assert!(stream.next().await.unwrap().is_err());
    assert_eq!(stream.next().await.unwrap().unwrap().id.0, 42);
    drop(stream);
    let stop = listener.stop_token();
    let mut stream = Box::pin(listener.as_stream());
    assert_eq!(stream.next().await.unwrap().unwrap().id.0, 43);
    stop.stop();
    assert!(stream.next().await.is_none());
    assert!(stream.next().await.is_none());
}

#[cfg(feature = "webhooks-axum")]
async fn exercise_dispatcher_subscription<L>(
    make_listener: impl FnOnce(telorite::update_listeners::PollingBuilder<Bot>, AdmissionLog) -> L,
    expected: Value,
    deliver_message: bool,
    durable: bool,
) where
    L: UpdateListener + Send,
    L::Err: std::fmt::Debug,
{
    use axum::{http::StatusCode, routing::post, Json, Router};
    use std::sync::{Arc, Mutex};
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
    let requests = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let admitted: AdmissionLog = Arc::new(Mutex::new(Vec::new()));
    let server_admitted = admitted.clone();
    let router = router.route(
        "/bot123:offline/GetUpdates",
        post(move |Json(body): Json<Value>| {
            let tx = tx.clone();
            let requests = requests.clone();
            let admitted = server_admitted.clone();
            async move {
                let index = requests.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                let committed = admitted.lock().unwrap().clone();
                let _ = tx.send((body.clone(), committed));
                // Distinguish loss of the initial subscription request from its
                // acknowledgement, and actual final ACK from ordinary polling.
                let final_ack = body["timeout"] == 0 && body["limit"] == 1;
                if deliver_message && index == 0 {
                    return (StatusCode::BAD_REQUEST, Json(json!({
                        "ok": false, "error_code": 400, "description": "Bad Request: offline fixture"
                    })));
                }
                let updates = if deliver_message && index == 1 {
                    json!([{"update_id":42,"message":{"message_id":9,"date":1,"chat":{"id":7,"type":"private","first_name":"fixture"},"text":"fixture"}}])
                } else {
                    if deliver_message && !final_ack {
                        // This ordinary long poll may be cancelled during stop.
                        // It must not be mistaken for the final acknowledgement.
                        std::future::pending::<()>().await;
                    }
                    json!([])
                };
                (StatusCode::OK, Json(json!({"ok":true,"result":updates})))
            }
        }),
    );
    let server = tokio::spawn(async move { axum::serve(socket, router).await.unwrap() });
    let bot = Bot::with_client(
        "123:offline",
        reqwest::Client::builder()
            .no_proxy()
            .redirect(reqwest::redirect::Policy::none())
            .build()
            .unwrap(),
    )
    .set_api_url(format!("http://{addr}").parse().unwrap());
    let listener = make_listener(
        Polling::builder(bot.clone())
            .timeout(Duration::from_secs(13))
            .limit(5)
            .backoff_strategy(|_| Duration::ZERO),
        admitted.clone(),
    );
    let handled = std::sync::Arc::new(tokio::sync::Notify::new());
    let handled_count = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let handler = Update::filter_message().endpoint({
        let handled = handled.clone();
        let handled_count = handled_count.clone();
        let admitted = admitted.clone();
        move |message: telorite::types::Message| {
            let handled = handled.clone();
            let handled_count = handled_count.clone();
            let admitted = admitted.clone();
            async move {
                if durable {
                    assert_eq!(&*admitted.lock().unwrap(), &[42]);
                }
                assert_eq!(message.id, telorite::types::MessageId(9));
                handled_count.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                handled.notify_one();
                Ok::<(), ()>(())
            }
        }
    });
    let mut dispatcher = Dispatcher::builder(bot, handler).build();
    let token = dispatcher.shutdown_token();
    let mut transcript = tokio::time::timeout(Duration::from_secs(5), async {
        let run = dispatcher.try_dispatch_with_listener(listener, IgnoringErrorHandler::new());
        let control = async {
            let mut observed = vec![rx.recv().await.unwrap()];
            if deliver_message {
                handled.notified().await;
                // Wait for the retry and the next ordinary poll to arrive
                // before stopping. Cancellation and the final ACK are now
                // observed separately without relying on scheduler timing.
                observed.push(rx.recv().await.unwrap());
                observed.push(rx.recv().await.unwrap());
            }
            token.shutdown().unwrap().await;
            observed
        };
        let (result, observed) = tokio::join!(run, control);
        result.unwrap();
        observed
    })
    .await
    .unwrap();
    server.abort();
    assert_eq!(transcript[0].0["allowed_updates"], expected);
    if deliver_message {
        assert_eq!(handled_count.load(std::sync::atomic::Ordering::SeqCst), 1);
        transcript.extend(std::iter::from_fn(|| rx.try_recv().ok()));
        // First failure, retry with selection, cancelled ordinary long poll,
        // and exactly one terminal ACK. No other request is legitimate.
        assert_eq!(transcript.len(), 4, "{transcript:?}");
        for (request, progress) in &transcript[..2] {
            assert_eq!(request["allowed_updates"], expected);
            assert_eq!(request["offset"], 0);
            assert_eq!(request["timeout"], 13);
            assert_eq!(request["limit"], 5);
            assert!(progress.is_empty(), "commit before delivery");
        }
        let expected_progress: &[u32] = if durable { &[42] } else { &[] };
        for (request, progress) in &transcript[2..transcript.len() - 1] {
            assert_eq!(request["offset"], 43);
            assert_eq!(request["timeout"], 13);
            assert_eq!(request["limit"], 5);
            assert!(request.get("allowed_updates").is_none());
            assert_eq!(progress, expected_progress, "ACK before admission");
        }
        let (ack, progress) = transcript.last().unwrap();
        assert_eq!(ack["offset"], 43);
        assert_eq!(ack["timeout"], 0);
        assert_eq!(ack["limit"], 1);
        assert!(ack.get("allowed_updates").is_none());
        assert_eq!(progress, expected_progress, "final ACK before admission");
        assert_eq!(&*admitted.lock().unwrap(), expected_progress);
    }
}
// Explicit subscriptions belong to the listener, not to the dispatcher hint.
// A listener with no explicit subscription uses the message handler's hint.
// Exercise the real dispatcher for both listener modes, including shutdown.
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_durable_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |builder, log| {
            builder
                .allowed_updates(vec![AllowedUpdate::Message, AllowedUpdate::MessageReaction])
                .try_build_durable(record_admission(log))
                .unwrap()
        },
        json!(["message", "message_reaction"]),
        true,
        true,
    )
    .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_ordinary_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |builder, _| {
            builder
                .allowed_updates(vec![AllowedUpdate::Message, AllowedUpdate::MessageReaction])
                .build()
        },
        json!(["message", "message_reaction"]),
        true,
        false,
    )
    .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_durable_empty_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |builder, log| {
            builder.allowed_updates(vec![]).try_build_durable(record_admission(log)).unwrap()
        },
        json!([]),
        true,
        true,
    )
    .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_ordinary_empty_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |builder, _| builder.allowed_updates(vec![]).build(),
        json!([]),
        true,
        false,
    )
    .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_durable_inferred_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |builder, log| builder.try_build_durable(record_admission(log)).unwrap(),
        json!(["message"]),
        false,
        true,
    )
    .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_ordinary_inferred_subscription_with_dispatcher() {
    exercise_dispatcher_subscription(
        |builder, _| builder.build(),
        json!(["message"]),
        false,
        false,
    )
    .await;
}

#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_ordinary_dispatcher_delivers_and_acknowledges_message() {
    exercise_dispatcher_subscription(|builder, _| builder.build(), json!(["message"]), true, false)
        .await;
}
#[cfg(feature = "webhooks-axum")]
#[tokio::test]
async fn review_durable_dispatcher_delivers_and_acknowledges_message() {
    exercise_dispatcher_subscription(
        |builder, log| builder.try_build_durable(record_admission(log)).unwrap(),
        json!(["message"]),
        true,
        true,
    )
    .await;
}
