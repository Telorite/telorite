//! Regression tests for #214: polling generations.
//!
//! The offset watermark (`last issued update id + 1`) and the one-time
//! initial-drop state live in the parent `Polling`, not in a stream
//! generation. A stream recreation must therefore resume at the last
//! *issued* update + 1 — never at `0`, never at the last *buffered*
//! (but unissued) update + 1 — and a stop token from an earlier
//! generation must not stop a later stream.

mod support;

use std::{
    io::Write,
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};

use futures::StreamExt;
use serde_json::{json, Value};
use support::read_http_request;
use telorite::{
    prelude::*,
    update_listeners::{AsUpdateStream, Polling, UpdateListener},
};
use tokio::{net::TcpListener, sync::oneshot};

enum Action {
    /// Respond `200 OK` with these update ids as `result`.
    Updates(Vec<u32>),
    /// Respond with an explicit Telegram API error (400).
    ApiError,
    /// Respond with a parameterized Bot API rejection.
    ApiErrorWithParameters(u16, Value),
    /// Send a response whose payload cannot be decoded as a Bot API envelope.
    InvalidJson,
    /// Respond with the given HTTP status and an `ok:false` envelope
    /// carrying that `error_code` (used to exercise the core 5xx delay
    /// inside a polling cycle).
    Status(u16),
    /// Close the connection without any response (ambiguous transport
    /// outcome: the request may or may not have been applied).
    DropConnection,
    /// Acknowledge receipt to the test but keep the HTTP response pending.
    HoldResponse(oneshot::Sender<()>),
}

struct Exchange {
    offset: i64,
    graceful: bool,
    expected_timeout: Option<u32>,
    action: Action,
}

impl Exchange {
    fn new(offset: i64, ids: &[u32]) -> Self {
        Self {
            offset,
            graceful: false,
            expected_timeout: None,
            action: Action::Updates(ids.to_vec()),
        }
    }

    fn graceful(offset: i64, ids: &[u32]) -> Self {
        Self {
            offset,
            graceful: true,
            expected_timeout: Some(0),
            action: Action::Updates(ids.to_vec()),
        }
    }

    fn api_error(offset: i64) -> Self {
        Self { offset, graceful: false, expected_timeout: None, action: Action::ApiError }
    }

    fn drop_connection(offset: i64) -> Self {
        Self { offset, graceful: false, expected_timeout: None, action: Action::DropConnection }
    }
}

async fn serve(listener: TcpListener, exchanges: Vec<Exchange>) {
    serve_inner(listener, exchanges, None).await;
}

/// Like [`serve`], but records the arrival instant of every request
/// (after it is fully read) into `arrivals` when provided.
async fn serve_inner(
    listener: TcpListener,
    exchanges: Vec<Exchange>,
    arrivals: Option<Arc<Mutex<Vec<Instant>>>>,
) {
    let mut held_connections = Vec::new();
    for (index, exchange) in exchanges.into_iter().enumerate() {
        let (socket, _) = listener.accept().await.unwrap();
        let mut socket = socket.into_std().unwrap();
        socket.set_nonblocking(false).unwrap();
        let arrivals = arrivals.clone();
        let held = tokio::task::spawn_blocking(move || {
            socket.set_write_timeout(Some(Duration::from_secs(2))).unwrap();
            let raw = read_http_request(&mut socket);
            if let Some(arrivals) = &arrivals {
                arrivals.lock().unwrap().push(Instant::now());
            }
            let (head, body) = std::str::from_utf8(&raw).unwrap().split_once("\r\n\r\n").unwrap();
            assert!(head.starts_with("POST /bot123:offline/GetUpdates "), "{head}");
            let body: Value = serde_json::from_str(body).unwrap();
            assert_eq!(body["offset"], json!(exchange.offset), "request {}", index + 1);
            if exchange.graceful {
                assert_eq!(body.get("limit"), Some(&json!(1)), "request {}", index + 1);
            }
            if let Some(timeout) = exchange.expected_timeout {
                assert_eq!(body.get("timeout"), Some(&json!(timeout)), "request {}", index + 1);
            }
            match exchange.action {
                Action::Updates(ids) => {
                    let updates: Vec<Value> =
                        ids.iter().map(|id| json!({"update_id": id, "future_update": {}})).collect();
                    let response = json!({"ok": true, "result": updates}).to_string();
                    write!(
                        socket,
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{response}",
                        response.len()
                    )
                    .unwrap();
                }
                Action::ApiError => {
                    let response = json!({"ok": false, "error_code": 400, "description": "Bad Request: offline fixture"}).to_string();
                    write!(
                        socket,
                        "HTTP/1.1 400 Bad Request\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{response}",
                        response.len()
                    )
                    .unwrap();
                }
                Action::ApiErrorWithParameters(status, parameters) => {
                    let response = json!({
                        "ok": false,
                        "error_code": status,
                        "description": "offline fixture",
                        "parameters": parameters,
                    })
                    .to_string();
                    write!(
                        socket,
                        "HTTP/1.1 {status} Rejected\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{response}",
                        response.len()
                    )
                    .unwrap();
                }
                Action::InvalidJson => {
                    write!(
                        socket,
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 1\r\nConnection: close\r\n\r\n{{"
                    )
                    .unwrap();
                }
                Action::Status(status) => {
                    let reason = match status {
                        400 => "Bad Request",
                        500 => "Internal Server Error",
                        _ => "Status",
                    };
                    let response = json!({"ok": false, "error_code": status, "description": "offline fixture"}).to_string();
                    write!(
                        socket,
                        "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{response}",
                        response.len()
                    )
                    .unwrap();
                }
                // Ambiguous outcome: consume the request, then close
                // without responding.
                Action::DropConnection => {}
                Action::HoldResponse(received) => {
                    received.send(()).unwrap();
                    return Some(socket);
                }
            }
            None
        })
        .await
        .unwrap();
        held_connections.extend(held);
    }
}

fn build_polling(addr: String, drop_pending: bool) -> Polling<Bot> {
    let url = format!("http://{addr}").parse().unwrap();
    let mut builder = Polling::builder(Bot::new("123:offline").set_api_url(url))
        .backoff_strategy(|_| Duration::ZERO);
    if drop_pending {
        builder = builder.drop_pending_updates();
    }
    builder.build()
}

#[tokio::test]
async fn watermark_resumes_at_last_issued_plus_one_across_generations() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let mut polling = build_polling(addr, false);

    let exchanges = vec![
        Exchange::new(0, &[10, 11, 12]),
        // After issuing only 10 and dropping the stream, the next
        // generation must request offset 11 — not 0 (fresh stream),
        // not 13 (last buffered update of the dropped generation).
        Exchange::new(11, &[11, 12]),
        Exchange::graceful(13, &[]),
    ];

    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let token1 = polling.stop_token();
            let mut stream1 = Box::pin(polling.as_stream());
            assert_eq!(stream1.next().await.unwrap().unwrap().id.0, 10);
            drop(stream1);
            drop(token1);

            let token2 = polling.stop_token();
            let mut stream2 = Box::pin(polling.as_stream());
            assert_eq!(stream2.next().await.unwrap().unwrap().id.0, 11);
            assert_eq!(stream2.next().await.unwrap().unwrap().id.0, 12);
            token2.stop();
            assert!(stream2.next().await.is_none(), "graceful stop ends the stream");
        });
    })
    .await
    .expect("scripted request sequence completes");
}

#[tokio::test]
async fn repoll_after_graceful_none_does_not_reissue_ack_request() {
    // Hunt (dispatcher scout candidate 2): after a graceful stop the
    // stream returns None; termination must be sticky like the
    // stopping-error arm (force_stop). Re-polling must return None
    // immediately without issuing another acknowledgement request
    // (the scripted server has no third exchange to serve).
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let mut polling = build_polling(addr, false);

    let exchanges = vec![Exchange::new(0, &[10]), Exchange::graceful(11, &[])];

    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let token = polling.stop_token();
            let mut stream = Box::pin(polling.as_stream());
            assert_eq!(stream.next().await.unwrap().unwrap().id.0, 10);
            token.stop();
            assert!(stream.next().await.is_none(), "graceful stop ends the stream");
            let repoll = tokio::time::timeout(Duration::from_secs(2), stream.next()).await;
            assert!(
                matches!(repoll, Ok(None)),
                "re-poll after None must be an immediate sticky None, got {repoll:?}"
            );
        });
    })
    .await
    .expect("scripted request sequence completes");
}

#[tokio::test]
async fn old_generation_token_does_not_stop_new_stream() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let mut polling = build_polling(addr, false);

    let exchanges = vec![Exchange::new(0, &[20]), Exchange::graceful(21, &[])];

    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let old_token = polling.stop_token();
            let stream1 = Box::pin(polling.as_stream());
            drop(stream1);

            // Firing the previous generation's token must not affect
            // the next generation (and recreating the stream after
            // `stop_token` must not panic).
            old_token.stop();

            let token2 = polling.stop_token();
            let mut stream2 = Box::pin(polling.as_stream());
            assert_eq!(stream2.next().await.unwrap().unwrap().id.0, 20);
            token2.stop();
            assert!(stream2.next().await.is_none());
        });
    })
    .await
    .expect("scripted request sequence completes");
}

#[tokio::test]
async fn stop_before_first_poll_does_not_acknowledge_unobserved_updates() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let mut polling = build_polling(addr, false);

    let exchanges = vec![
        // Graceful shutdown request; whatever it returns is discarded.
        Exchange::graceful(0, &[10, 11, 12]),
        // Nothing was issued, so the next generation still starts at 0.
        Exchange::new(0, &[10, 11]),
        Exchange::graceful(12, &[]),
    ];

    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let token1 = polling.stop_token();
            let mut stream1 = Box::pin(polling.as_stream());
            token1.stop();
            assert!(stream1.next().await.is_none());
            drop(stream1);

            let token2 = polling.stop_token();
            let mut stream2 = Box::pin(polling.as_stream());
            assert_eq!(stream2.next().await.unwrap().unwrap().id.0, 10);
            assert_eq!(stream2.next().await.unwrap().unwrap().id.0, 11);
            token2.stop();
            assert!(stream2.next().await.is_none());
        });
    })
    .await
    .expect("scripted request sequence completes");
}

#[tokio::test]
async fn successful_initial_drop_is_not_repeated_across_generations() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let mut polling = build_polling(addr, true);

    let exchanges = vec![
        Exchange::new(-1, &[41]),
        Exchange::new(42, &[42, 43]),
        // Second generation: ordinary request at the watermark
        // (42 was issued, so 43; 43 is still unissued), no repeated
        // destructive drop.
        Exchange::new(43, &[43]),
        Exchange::graceful(44, &[]),
    ];

    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let token1 = polling.stop_token();
            let mut stream1 = Box::pin(polling.as_stream());
            assert_eq!(stream1.next().await.unwrap().unwrap().id.0, 42);
            drop(stream1);
            drop(token1);

            let token2 = polling.stop_token();
            let mut stream2 = Box::pin(polling.as_stream());
            assert_eq!(stream2.next().await.unwrap().unwrap().id.0, 43);
            token2.stop();
            assert!(stream2.next().await.is_none());
        });
    })
    .await
    .expect("scripted request sequence completes");
}

#[tokio::test]
async fn api_error_initial_drop_is_retried() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let mut polling = build_polling(addr, true);

    let exchanges = vec![
        Exchange::api_error(-1),
        // An explicit API rejection proves the drop was not applied,
        // so retrying the destructive request once is safe.
        Exchange::new(-1, &[41]),
        Exchange::new(42, &[42]),
        Exchange::graceful(43, &[]),
    ];

    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let token = polling.stop_token();
            let mut stream = Box::pin(polling.as_stream());
            assert!(stream.next().await.unwrap().is_err(), "the drop request is rejected");
            assert_eq!(stream.next().await.unwrap().unwrap().id.0, 42);
            token.stop();
            assert!(stream.next().await.is_none());
        });
    })
    .await
    .expect("scripted request sequence completes");
}

#[tokio::test]
async fn ambiguous_initial_drop_response_loss_is_not_replayed() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let mut polling = build_polling(addr, true);

    let exchanges = vec![
        // The response to the destructive drop is lost: it may or may
        // not have been applied server-side.
        Exchange::drop_connection(-1),
        // Documented #214 policy: never silently replay. Polling
        // continues with ordinary requests at the unchanged watermark.
        Exchange::new(0, &[30, 31]),
        Exchange::graceful(32, &[]),
    ];

    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let token = polling.stop_token();
            let mut stream = Box::pin(polling.as_stream());
            assert!(
                stream.next().await.unwrap().is_err(),
                "the lost drop response surfaces as an error"
            );
            assert_eq!(stream.next().await.unwrap().unwrap().id.0, 30);
            assert_eq!(stream.next().await.unwrap().unwrap().id.0, 31);
            token.stop();
            assert!(stream.next().await.is_none());
        });
    })
    .await
    .expect("scripted request sequence completes");
}

#[tokio::test]
async fn outbound_polling_replays_only_the_confirmed_rejection() {
    use telorite::outbound::{OutboundQueue, OutboundSettings};

    let initial_drop =
        |action| Exchange { offset: -1, graceful: false, expected_timeout: Some(0), action };
    for (kind, action, retry_offset) in [
        ("API rejection", Action::ApiError, -1),
        ("retry after", Action::ApiErrorWithParameters(429, json!({"retry_after": 0})), -1),
        (
            "migration",
            Action::ApiErrorWithParameters(400, json!({"migrate_to_chat_id": -1000000000042_i64})),
            -1,
        ),
        ("lost response", Action::DropConnection, 0),
        ("invalid envelope", Action::InvalidJson, 0),
    ] {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap()).parse().unwrap();
        let queue = OutboundQueue::new_spawn(OutboundSettings::default()).unwrap();
        let bot = Bot::new("123:offline").set_api_url(url).outbound(queue);
        let mut polling = Polling::builder(bot)
            .drop_pending_updates()
            .backoff_strategy(|_| Duration::ZERO)
            .build();

        let mut exchanges = vec![initial_drop(action)];
        if retry_offset < 0 {
            exchanges.push(Exchange::new(retry_offset, &[41]));
            exchanges.push(Exchange::new(42, &[42]));
        } else {
            exchanges.push(Exchange::new(0, &[42]));
        }
        exchanges.push(Exchange::graceful(43, &[]));

        tokio::time::timeout(Duration::from_secs(10), async {
            tokio::join!(serve(listener, exchanges), async {
                let token = polling.stop_token();
                let mut stream = Box::pin(polling.as_stream());
                assert!(stream.next().await.unwrap().is_err());
                assert_eq!(stream.next().await.unwrap().unwrap().id.0, 42);
                token.stop();
                assert!(stream.next().await.is_none());
            });
        })
        .await
        .unwrap_or_else(|_| panic!("{kind}: outbound polling did not follow the expected offsets"));
    }
}

#[tokio::test]
async fn dropping_a_stream_cannot_replay_an_initial_drop_with_no_response() {
    cancelled_initial_drop_is_not_replayed(false).await;
}

#[tokio::test]
async fn stop_token_cannot_replay_an_initial_drop_with_no_response() {
    cancelled_initial_drop_is_not_replayed(true).await;
}

async fn cancelled_initial_drop_is_not_replayed(graceful_stop: bool) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = build_polling(listener.local_addr().unwrap().to_string(), true);
    let (received, accepted) = oneshot::channel();
    let mut exchanges = vec![Exchange {
        offset: -1,
        graceful: false,
        expected_timeout: None,
        action: Action::HoldResponse(received),
    }];
    if graceful_stop {
        exchanges.push(Exchange::graceful(0, &[]));
    }
    exchanges.extend([Exchange::new(0, &[51]), Exchange::graceful(52, &[])]);

    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let token1 = polling.stop_token();
            let mut stream1 = Box::pin(polling.as_stream());
            tokio::select! {
                accepted = accepted => accepted.expect("mock saw the destructive request"),
                _ = stream1.next() => panic!("destructive request completed without a response"),
            }
            if graceful_stop {
                token1.stop();
                assert!(stream1.next().await.is_none());
            }
            drop(stream1);

            let token2 = polling.stop_token();
            let mut stream2 = Box::pin(polling.as_stream());
            assert_eq!(stream2.next().await.unwrap().unwrap().id.0, 51);
            token2.stop();
            assert!(stream2.next().await.is_none());
        });
    })
    .await
    .expect("scripted request sequence completes");
}

#[tokio::test]
async fn forgetting_unpolled_stream_keeps_the_initial_drop_and_allows_recreation() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = build_polling(listener.local_addr().unwrap().to_string(), true);
    let token1 = polling.stop_token();
    std::mem::forget(Box::pin(polling.as_stream()));
    token1.stop();

    let exchanges =
        vec![Exchange::new(-1, &[61]), Exchange::new(62, &[62]), Exchange::graceful(63, &[])];
    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let token2 = polling.stop_token();
            let mut stream2 = Box::pin(polling.as_stream());
            assert_eq!(stream2.next().await.unwrap().unwrap().id.0, 62);
            token2.stop();
            assert!(stream2.next().await.is_none());
        });
    })
    .await
    .expect("scripted request sequence completes");
}

#[tokio::test]
async fn configured_timeout_uses_whole_seconds_on_the_wire() {
    // The limit here is local representation, not a Telegram server limit.
    let cases = [
        ("zero", Duration::ZERO, 0),
        ("subsecond", Duration::from_millis(999), 0),
        ("fractional", Duration::new(1, 999_999_999), 1),
        ("maximum with nanos", Duration::new(u64::from(u32::MAX), 999_999_999), u32::MAX),
    ];
    for (name, timeout, expected) in cases {
        for direct_assignment in [false, true] {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            let builder = Polling::builder(
                Bot::new("123:offline").set_api_url(format!("http://{addr}").parse().unwrap()),
            );
            let mut polling = if direct_assignment {
                let mut builder = builder;
                builder.timeout = Some(timeout);
                builder.build()
            } else {
                builder.timeout(timeout).build()
            };
            let request = Exchange { expected_timeout: Some(expected), ..Exchange::new(0, &[71]) };

            tokio::time::timeout(Duration::from_secs(10), async {
                tokio::join!(serve(listener, vec![request, Exchange::graceful(72, &[])]), async {
                    let stop = polling.stop_token();
                    let mut stream = Box::pin(polling.as_stream());
                    assert_eq!(stream.next().await.unwrap().unwrap().id.0, 71);
                    stop.stop();
                    assert!(stream.next().await.is_none());
                });
            })
            .await
            .unwrap_or_else(|_| {
                panic!("timeout case {name}, direct assignment: {direct_assignment}")
            });
        }
    }
}

/// #273 composition measurement (D1): with the *default* polling
/// backoff, the inter-arrival gap between the failed `getUpdates`
/// request and its polling retry is ~1s after a 400 (polling backoff
/// only) and ~11s after a 500 (core 10s `DELAY_ON_SERVER_ERROR` inside
/// the call, then the same 1s polling backoff). Real clock, ~12s
/// total; run explicitly with `--ignored`.
#[tokio::test]
#[ignore = "real-clock polling 5xx composition measurement (#273 D1); run explicitly"]
async fn polling_5xx_stacks_core_delay_and_polling_backoff() {
    let mut deltas = Vec::new();
    for status in [400_u16, 500_u16] {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let url = format!("http://{addr}").parse().unwrap();
        // Default backoff strategy (first step 1s): do not override.
        let mut polling = Polling::builder(Bot::new("123:offline").set_api_url(url)).build();
        let arrivals = Arc::new(Mutex::new(Vec::new()));
        let exchanges = vec![
            Exchange {
                offset: 0,
                graceful: false,
                expected_timeout: None,
                action: Action::Status(status),
            },
            Exchange::new(0, &[91]),
            Exchange::graceful(92, &[]),
        ];
        tokio::time::timeout(Duration::from_secs(40), async {
            tokio::join!(serve_inner(listener, exchanges, Some(Arc::clone(&arrivals))), async {
                let stop = polling.stop_token();
                let mut stream = Box::pin(polling.as_stream());
                assert!(stream.next().await.unwrap().is_err(), "status {status} errors");
                assert_eq!(stream.next().await.unwrap().unwrap().id.0, 91);
                stop.stop();
                assert!(stream.next().await.is_none());
            });
        })
        .await
        .unwrap_or_else(|_| panic!("status {status} composition run completes"));
        let arrivals = arrivals.lock().unwrap();
        assert_eq!(arrivals.len(), 3, "status {status}: request, retry, graceful stop");
        let delta = arrivals[1] - arrivals[0];
        eprintln!("status {status}: retry inter-arrival delta={delta:?}");
        deltas.push(delta);
    }
    let [after_400, after_500] = deltas.as_slice() else { panic!("expected two measured deltas") };
    assert!(
        *after_400 >= Duration::from_millis(900) && *after_400 < Duration::from_secs(5),
        "400 retry waits only the first polling backoff (~1s), got {after_400:?}"
    );
    assert!(
        *after_500 >= Duration::from_millis(10_900) && *after_500 < Duration::from_secs(17),
        "500 retry stacks core 10s + polling backoff (~11s), got {after_500:?}"
    );
    assert!(
        *after_500 > *after_400 + Duration::from_secs(9),
        "500 must add the core 10s on top of the identical polling backoff: 400={after_400:?} \
         500={after_500:?}"
    );
}

#[tokio::test]
async fn uninterrupted_polling_advances_offset_after_each_batch() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = build_polling(listener.local_addr().unwrap().to_string(), false);
    let exchanges = vec![
        Exchange::new(0, &[10, 11]),
        Exchange::new(12, &[15]),
        Exchange::new(16, &[16]),
        Exchange::graceful(17, &[]),
    ];

    tokio::time::timeout(Duration::from_secs(10), async {
        tokio::join!(serve(listener, exchanges), async {
            let stop = polling.stop_token();
            let mut stream = Box::pin(polling.as_stream());
            for id in [10, 11, 15, 16] {
                assert_eq!(stream.next().await.unwrap().unwrap().id.0, id);
            }
            stop.stop();
            assert!(stream.next().await.is_none());
        });
    })
    .await
    .expect("successive batches and final acknowledgement complete");
}

fn durable_builder(addr: String) -> telorite::update_listeners::PollingBuilder<Bot> {
    let url = format!("http://{addr}").parse().unwrap();
    let client = reqwest::Client::builder()
        .no_proxy()
        .redirect(reqwest::redirect::Policy::none())
        .build()
        .unwrap();
    Polling::builder(Bot::with_client("123:offline", client).set_api_url(url))
        .backoff_strategy(|_| Duration::ZERO)
}

#[tokio::test]
async fn durable_polling_final_ack_only_covers_confirmed_prefix() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let admitted = Arc::new(Mutex::new(Vec::new()));
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_durable({
            let admitted = admitted.clone();
            move |upd| {
                admitted.lock().unwrap().push(upd.id.0);
                std::future::ready(Ok(()))
            }
        })
        .unwrap();
    let server = tokio::spawn(serve(
        listener,
        vec![Exchange::new(0, &[10, 11, 12]), Exchange::graceful(11, &[11])],
    ));
    let stop = polling.stop_token();
    let mut stream = Box::pin(polling.as_stream());
    let first = tokio::time::timeout(Duration::from_secs(5), stream.next())
        .await
        .unwrap()
        .unwrap()
        .unwrap();
    assert_eq!(first.id.0, 10);
    assert_eq!(*admitted.lock().unwrap(), vec![10]);
    stop.stop();
    assert!(tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap().is_none());
    assert!(stream.next().await.is_none());
    assert_eq!(*admitted.lock().unwrap(), vec![10]);
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

#[tokio::test]
async fn durable_polling_failed_admission_poison_survives_stop_and_generation() {
    use telorite::update_listeners::{AdmissionUnconfirmed, DurablePollingError};
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_durable(|upd| {
            std::future::ready(if upd.id.0 == 10 { Ok(()) } else { Err(AdmissionUnconfirmed) })
        })
        .unwrap();
    let server = tokio::spawn(serve(listener, vec![Exchange::new(0, &[10, 11, 12])]));
    {
        let stop = polling.stop_token();
        let mut stream = Box::pin(polling.as_stream());
        assert_eq!(
            tokio::time::timeout(Duration::from_secs(5), stream.next())
                .await
                .unwrap()
                .unwrap()
                .unwrap()
                .id
                .0,
            10
        );
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
            Some(Err(DurablePollingError::Admission(_)))
        ));
        stop.stop();
        assert!(stream.next().await.is_none());
    }
    let mut next = Box::pin(polling.as_stream());
    assert!(matches!(
        tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
        Some(Err(DurablePollingError::Admission(_)))
    ));
    assert!(next.next().await.is_none());
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

#[tokio::test]
async fn durable_polling_pending_commit_is_poisoned_on_stop_or_drop() {
    use telorite::update_listeners::DurablePollingError;
    for stop_pending in [false, true] {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let entered = Arc::new(tokio::sync::Notify::new());
        let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
            .try_build_durable({
                let entered = entered.clone();
                move |_upd| {
                    let entered = entered.clone();
                    async move {
                        entered.notify_one();
                        std::future::pending().await
                    }
                }
            })
            .unwrap();
        let server = tokio::spawn(serve(listener, vec![Exchange::new(0, &[10, 11])]));
        let stop = polling.stop_token();
        {
            let mut stream = Box::pin(polling.as_stream());
            tokio::select! {
                item = stream.next() => panic!("unexpected admission completion: {item:?}"),
                result = tokio::time::timeout(Duration::from_secs(5), entered.notified()) => { result.expect("hook did not start"); }
            }
            if stop_pending {
                stop.stop();
                assert!(matches!(
                    tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                    Some(Err(DurablePollingError::Admission(_)))
                ));
                assert!(stream.next().await.is_none());
            }
        }
        let mut next = Box::pin(polling.as_stream());
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
            Some(Err(DurablePollingError::Admission(_)))
        ));
        assert!(next.next().await.is_none());
        tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
    }
}

// The offset is one more than the highest issued ID. Sorting must happen
// before any yield so a cancelled generation cannot acknowledge a lower
// update which it has not issued yet.
#[tokio::test]
async fn ordinary_polling_out_of_order_batch_preserves_prefix_across_drop() {
    for ids in [[7, 10, 42], [7, 42, 10], [10, 7, 42], [10, 42, 7], [42, 7, 10], [42, 10, 7]] {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let mut polling = build_polling(listener.local_addr().unwrap().to_string(), false);
        let server = tokio::spawn(serve(
            listener,
            vec![Exchange::new(0, &ids), Exchange::new(8, &[10, 42]), Exchange::graceful(43, &[])],
        ));
        let mut stream = Box::pin(polling.as_stream());
        assert_eq!(stream.next().await.unwrap().unwrap().id.0, 7);
        drop(stream);
        let stop = polling.stop_token();
        let mut stream = Box::pin(polling.as_stream());
        tokio::time::timeout(Duration::from_secs(5), async {
            for id in [10, 42] {
                assert_eq!(stream.next().await.unwrap().unwrap().id.0, id);
            }
            stop.stop();
            assert!(stream.next().await.is_none());
        })
        .await
        .unwrap();
        server.await.unwrap();
    }
}

#[tokio::test]
async fn ordinary_polling_duplicate_batch_is_not_acknowledged() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = build_polling(listener.local_addr().unwrap().to_string(), false);
    let server = tokio::spawn(serve(
        listener,
        vec![
            Exchange::new(0, &[10, 7, 7]),
            Exchange::new(0, &[7, 10]),
            Exchange::graceful(11, &[]),
        ],
    ));
    tokio::time::timeout(Duration::from_secs(5), async {
        {
            let mut stream = Box::pin(polling.as_stream());
            assert!(
                stream.next().await.is_none(),
                "duplicate batch must not issue its first member"
            );
            assert!(stream.next().await.is_none());
        }
        let stop = polling.stop_token();
        let mut stream = Box::pin(polling.as_stream());
        for id in [7, 10] {
            assert_eq!(stream.next().await.unwrap().unwrap().id.0, id);
        }
        stop.stop();
        assert!(stream.next().await.is_none());
    })
    .await
    .unwrap();
    server.await.unwrap();
}

#[tokio::test]
async fn ordinary_polling_stale_batch_preserves_preexisting_watermark() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = build_polling(listener.local_addr().unwrap().to_string(), false);
    let server = tokio::spawn(serve(
        listener,
        vec![
            Exchange::new(0, &[7]),
            Exchange::new(8, &[10, 7]),
            Exchange::new(8, &[10]),
            Exchange::graceful(11, &[]),
        ],
    ));
    tokio::time::timeout(Duration::from_secs(5), async {
        {
            let mut first = Box::pin(polling.as_stream());
            assert_eq!(first.next().await.unwrap().unwrap().id.0, 7);
        }
        {
            let mut stale = Box::pin(polling.as_stream());
            assert!(stale.next().await.is_none());
        }
        let stop = polling.stop_token();
        let mut next = Box::pin(polling.as_stream());
        assert_eq!(next.next().await.unwrap().unwrap().id.0, 10);
        stop.stop();
        assert!(next.next().await.is_none());
    })
    .await
    .unwrap();
    server.await.unwrap();
}

#[tokio::test]
async fn ordinary_polling_initial_drop_uses_highest_received_id() {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = build_polling(listener.local_addr().unwrap().to_string(), true);
    let server = tokio::spawn(serve(
        listener,
        vec![Exchange::new(-1, &[10, 7]), Exchange::new(11, &[15]), Exchange::graceful(16, &[])],
    ));
    let stop = polling.stop_token();
    let mut stream = Box::pin(polling.as_stream());
    tokio::time::timeout(Duration::from_secs(5), async {
        assert_eq!(stream.next().await.unwrap().unwrap().id.0, 15);
        stop.stop();
        assert!(stream.next().await.is_none());
    })
    .await
    .unwrap();
    server.await.unwrap();
}

#[tokio::test]
async fn durable_polling_rejects_non_monotonic_batch_before_hook() {
    use telorite::update_listeners::DurablePollingError;
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_durable(|_| async { panic!("inadmissible batch must not invoke hook") })
        .unwrap();
    let server = tokio::spawn(serve(listener, vec![Exchange::new(0, &[11, 10])]));
    let mut stream = Box::pin(polling.as_stream());
    assert!(matches!(
        tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
        Some(Err(DurablePollingError::InvalidBatchOrder))
    ));
    assert!(stream.next().await.is_none());
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

#[test]
fn durable_polling_rejects_destructive_initial_drop() {
    use telorite::update_listeners::PollingConfigError;
    let result = durable_builder("127.0.0.1:9".into())
        .drop_pending_updates()
        .try_build_durable(|_| std::future::ready(Ok(())));
    assert!(matches!(result, Err(PollingConfigError::DurableDropConflict)));
}

#[tokio::test]
async fn durable_polling_fresh_owner_can_replay_and_survive_lost_ack_reply() {
    use std::collections::BTreeSet;
    use telorite::update_listeners::DurablePollingError;
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let server = tokio::spawn(serve(
        listener,
        vec![
            // First owner admits 10 then disappears before any acknowledgement.
            Exchange::new(0, &[10, 11]),
            // Fresh owner replays that committed ID from the same fixture ledger.
            Exchange::new(0, &[10]),
            // Ack is received but its response is lost.
            Exchange::drop_connection(11),
            // Another fresh owner receives only the unacknowledged suffix.
            Exchange::new(0, &[11]),
            Exchange::graceful(12, &[]),
        ],
    ));
    // Represents durable hook's externally recoverable ledger, not proof of
    // storage durability. The actual Anatase inbox test is a separate gate.
    let ledger = Arc::new(Mutex::new(BTreeSet::new()));
    let seen = Arc::new(Mutex::new(Vec::new()));
    for generation in 0..3 {
        let mut polling = durable_builder(addr.clone())
            .try_build_durable({
                let ledger = ledger.clone();
                let seen = seen.clone();
                move |upd| {
                    let fresh = ledger.lock().unwrap().insert(upd.id.0);
                    seen.lock().unwrap().push((upd.id.0, fresh));
                    std::future::ready(Ok(()))
                }
            })
            .unwrap();
        let stop = polling.stop_token();
        let mut stream = Box::pin(polling.as_stream());
        assert_eq!(
            tokio::time::timeout(Duration::from_secs(5), stream.next())
                .await
                .unwrap()
                .unwrap()
                .unwrap()
                .id
                .0,
            if generation == 2 { 11 } else { 10 }
        );
        match generation {
            0 => {}
            1 => assert!(matches!(
                tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                Some(Err(DurablePollingError::Request(_)))
            )),
            _ => {
                stop.stop();
                assert!(tokio::time::timeout(Duration::from_secs(5), stream.next())
                    .await
                    .unwrap()
                    .is_none());
            }
        }
    }
    assert_eq!(*seen.lock().unwrap(), vec![(10, true), (10, false), (11, true)]);
    assert_eq!(*ledger.lock().unwrap(), BTreeSet::from([10, 11]));
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

#[tokio::test]
async fn durable_polling_panicking_hook_poison_survives_generation() {
    use futures::FutureExt;
    use std::panic::AssertUnwindSafe;
    use telorite::update_listeners::DurablePollingError;
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_durable(|_| async { panic!("synthetic hook panic") })
        .unwrap();
    let server = tokio::spawn(serve(listener, vec![Exchange::new(0, &[10, 11])]));
    {
        let mut stream = Box::pin(polling.as_stream());
        let result = tokio::time::timeout(
            Duration::from_secs(5),
            AssertUnwindSafe(stream.next()).catch_unwind(),
        )
        .await
        .unwrap();
        assert!(result.is_err());
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
            Some(Err(DurablePollingError::Admission(_)))
        ));
        assert!(stream.next().await.is_none());
    }
    let mut next = Box::pin(polling.as_stream());
    assert!(matches!(
        tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
        Some(Err(DurablePollingError::Admission(_)))
    ));
    assert!(next.next().await.is_none());
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

// The first patch already covers panic while polling a hook future. These
// two separate boundaries execute the user's synchronous hook constructor
// and the destructor of an already-ready future. Neither may advance the
// offset or turn sticky poison into a successful subsequent generation.
async fn durable_polling_assert_panic_boundary<F, Fut>(hook: F)
where
    F: FnMut(telorite::types::Update) -> Fut + Send + 'static,
    Fut: std::future::Future<Output = Result<(), telorite::update_listeners::AdmissionUnconfirmed>>
        + Send
        + 'static,
{
    use futures::FutureExt;
    use std::panic::AssertUnwindSafe;
    use telorite::update_listeners::DurablePollingError;
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_durable(hook)
        .unwrap();
    let server = tokio::spawn(serve(listener, vec![Exchange::new(0, &[10, 11])]));
    {
        let stop = polling.stop_token();
        let mut stream = Box::pin(polling.as_stream());
        let result = tokio::time::timeout(
            Duration::from_secs(5),
            AssertUnwindSafe(stream.next()).catch_unwind(),
        )
        .await
        .unwrap();
        assert!(result.is_err());
        stop.stop();
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
            Some(Err(DurablePollingError::Admission(_)))
        ));
        assert!(stream.next().await.is_none());
    }
    let mut next = Box::pin(polling.as_stream());
    assert!(matches!(
        tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
        Some(Err(DurablePollingError::Admission(_)))
    ));
    assert!(next.next().await.is_none());
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

#[tokio::test]
async fn durable_polling_panicking_hook_constructor_poison() {
    use telorite::update_listeners::AdmissionUnconfirmed;
    durable_polling_assert_panic_boundary(
        |_| -> std::future::Ready<Result<(), AdmissionUnconfirmed>> {
            panic!("synthetic hook constructor panic")
        },
    )
    .await;
}

#[tokio::test]
async fn durable_polling_panicking_ready_future_destructor_poison() {
    use std::{
        future::Future,
        pin::Pin,
        task::{Context, Poll},
    };
    use telorite::update_listeners::AdmissionUnconfirmed;
    struct PanicOnDrop;
    impl Future for PanicOnDrop {
        type Output = Result<(), AdmissionUnconfirmed>;
        fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Self::Output> {
            Poll::Ready(Ok(()))
        }
    }
    impl Drop for PanicOnDrop {
        fn drop(&mut self) {
            panic!("synthetic ready hook destructor panic")
        }
    }
    durable_polling_assert_panic_boundary(|_| PanicOnDrop).await;
}

#[tokio::test]
async fn durable_polling_rejects_cross_batch_regression_and_duplicate_before_hook() {
    use telorite::update_listeners::DurablePollingError;
    for invalid in [vec![9, 12], vec![11, 11]] {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let admitted = Arc::new(Mutex::new(Vec::new()));
        let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
            .try_build_durable({
                let admitted = admitted.clone();
                move |upd| {
                    admitted.lock().unwrap().push(upd.id.0);
                    std::future::ready(Ok(()))
                }
            })
            .unwrap();
        let server = tokio::spawn(serve(
            listener,
            vec![Exchange::new(0, &[10]), Exchange::new(11, &invalid)],
        ));
        {
            let mut stream = Box::pin(polling.as_stream());
            assert_eq!(
                tokio::time::timeout(Duration::from_secs(5), stream.next())
                    .await
                    .unwrap()
                    .unwrap()
                    .unwrap()
                    .id
                    .0,
                10
            );
            assert!(matches!(
                tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                Some(Err(DurablePollingError::InvalidBatchOrder))
            ));
            assert!(stream.next().await.is_none());
        }
        let mut next = Box::pin(polling.as_stream());
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
            Some(Err(DurablePollingError::InvalidBatchOrder))
        ));
        assert!(next.next().await.is_none());
        assert_eq!(*admitted.lock().unwrap(), vec![10]);
        tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
    }
}

// Request-time fence tests use only the existing offline Bot and TCP fixture.
// The independent epoch/cursor authority is represented by explicit synthetic
// values; the library must neither infer it nor choose a substitute offset.
#[tokio::test]
async fn guarded_durable_refuses_stale_initial_offset_stickily_without_wire() {
    use telorite::update_listeners::{DurablePollingError, RequestPermitUnconfirmed};
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_guarded_durable(901, |_| std::future::ready(Ok(())), {
            let seen = seen.clone();
            move |request| {
                seen.lock().unwrap().push(request);
                Err(RequestPermitUnconfirmed)
            }
        })
        .unwrap();
    for _ in 0..2 {
        let mut stream = Box::pin(polling.as_stream());
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
            Some(Err(DurablePollingError::RequestPermit(_)))
        ));
        assert!(stream.next().await.is_none());
    }
    let requests = seen.lock().unwrap().clone();
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0].offset, 901);
    assert!(!requests[0].final_ack);
    assert!(tokio::time::timeout(Duration::from_millis(100), listener.accept()).await.is_err());
}

#[tokio::test]
async fn guarded_durable_rechecks_lazy_request_before_first_poll() {
    use telorite::update_listeners::{DurablePollingError, RequestPermitUnconfirmed};
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut checks = 0;
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_guarded_durable(
            0,
            |_| std::future::ready(Ok(())),
            move |request| {
                assert_eq!(request.offset, 0);
                checks += 1;
                if checks == 1 {
                    Ok(())
                } else {
                    Err(RequestPermitUnconfirmed)
                }
            },
        )
        .unwrap();
    let mut stream = Box::pin(polling.as_stream());
    assert!(matches!(
        tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
        Some(Err(DurablePollingError::RequestPermit(_)))
    ));
    assert!(stream.next().await.is_none());
    assert!(tokio::time::timeout(Duration::from_millis(100), listener.accept()).await.is_err());
}

#[tokio::test]
async fn guarded_durable_lost_reply_retry_refuses_old_epoch_and_new_owner_discovers() {
    use std::sync::atomic::{AtomicU64, Ordering};
    use telorite::update_listeners::{DurablePollingError, RequestPermitUnconfirmed};
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let server = tokio::spawn(serve(
        listener,
        vec![
            Exchange::new(0, &[900]),
            Exchange::drop_connection(901),
            // New independently selected epoch. The lower ID must be seen
            // via an explicit zero-offset discovery, never old high offset.
            Exchange::new(0, &[2]),
            Exchange::graceful(3, &[]),
        ],
    ));
    let epoch = Arc::new(AtomicU64::new(1));
    let cursor = Arc::new(AtomicU64::new(0));
    let seen = Arc::new(Mutex::new(Vec::new()));
    for generation in 1..=2 {
        let mut polling = durable_builder(addr.clone())
            .try_build_guarded_durable(
                0,
                {
                    let cursor = cursor.clone();
                    move |upd| {
                        cursor.store(u64::from(upd.id.0) + 1, Ordering::Release);
                        std::future::ready(Ok(()))
                    }
                },
                {
                    let epoch = epoch.clone();
                    let cursor = cursor.clone();
                    let seen = seen.clone();
                    move |request| {
                        seen.lock().unwrap().push((generation, request));
                        if epoch.load(Ordering::Acquire) == generation
                            && u64::try_from(request.offset).ok()
                                == Some(cursor.load(Ordering::Acquire))
                        {
                            Ok(())
                        } else {
                            Err(RequestPermitUnconfirmed)
                        }
                    }
                },
            )
            .unwrap();
        let stop = polling.stop_token();
        {
            let mut stream = Box::pin(polling.as_stream());
            assert_eq!(
                tokio::time::timeout(Duration::from_secs(5), stream.next())
                    .await
                    .unwrap()
                    .unwrap()
                    .unwrap()
                    .id
                    .0,
                if generation == 1 { 900 } else { 2 }
            );
            if generation == 1 {
                assert!(matches!(
                    tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                    Some(Err(DurablePollingError::Request(_)))
                ));
                // A delivered ACK with missing reply is not evidence that
                // the old physical/current owner is still authorized.
                epoch.store(2, Ordering::Release);
                assert!(matches!(
                    tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                    Some(Err(DurablePollingError::RequestPermit(_)))
                ));
                stop.stop();
                assert!(stream.next().await.is_none());
            } else {
                stop.stop();
                assert!(tokio::time::timeout(Duration::from_secs(5), stream.next())
                    .await
                    .unwrap()
                    .is_none());
            }
        }
        if generation == 1 {
            let mut next = Box::pin(polling.as_stream());
            assert!(matches!(
                tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
                Some(Err(DurablePollingError::RequestPermit(_)))
            ));
            // Synthetic independent recovery chooses discovery for new
            // epoch; the library has no API to rewind an existing owner.
            cursor.store(0, Ordering::Release);
        }
    }
    {
        let seen = seen.lock().unwrap();
        assert!(seen.iter().any(|(generation, request)| *generation == 1 && request.offset == 901));
        assert!(seen.iter().any(|(generation, request)| *generation == 2 && request.offset == 0));
        assert!(seen.iter().any(|(generation, request)| *generation == 2
            && request.offset == 3
            && request.final_ack));
    }
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

#[tokio::test]
async fn guarded_durable_refuses_stale_final_ack_without_wire() {
    use std::sync::atomic::{AtomicBool, Ordering};
    use telorite::update_listeners::{DurablePollingError, RequestPermitUnconfirmed};
    let socket = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    socket.set_nonblocking(true).unwrap();
    let observer = TcpListener::from_std(socket.try_clone().unwrap()).unwrap();
    let listener = TcpListener::from_std(socket).unwrap();
    let mut polling = {
        let current = Arc::new(AtomicBool::new(true));
        let seen = Arc::new(Mutex::new(Vec::new()));
        let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
            .try_build_guarded_durable(0, |_| std::future::ready(Ok(())), {
                let current = current.clone();
                let seen = seen.clone();
                move |request| {
                    seen.lock().unwrap().push(request);
                    if current.load(Ordering::Acquire) {
                        Ok(())
                    } else {
                        Err(RequestPermitUnconfirmed)
                    }
                }
            })
            .unwrap();
        let server = tokio::spawn(serve(listener, vec![Exchange::new(0, &[10, 11])]));
        let stop = polling.stop_token();
        {
            let mut stream = Box::pin(polling.as_stream());
            assert_eq!(
                tokio::time::timeout(Duration::from_secs(5), stream.next())
                    .await
                    .unwrap()
                    .unwrap()
                    .unwrap()
                    .id
                    .0,
                10
            );
            current.store(false, Ordering::Release);
            stop.stop();
            assert!(matches!(
                tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                Some(Err(DurablePollingError::RequestPermit(_)))
            ));
            assert!(stream.next().await.is_none());
        }
        assert!(seen
            .lock()
            .unwrap()
            .iter()
            .any(|request| request.offset == 11 && request.final_ack));
        tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
        polling
    };
    let mut next = Box::pin(polling.as_stream());
    assert!(matches!(
        tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
        Some(Err(DurablePollingError::RequestPermit(_)))
    ));
    assert!(next.next().await.is_none());
    assert!(tokio::time::timeout(Duration::from_millis(100), observer.accept()).await.is_err());
}

#[tokio::test]
async fn guarded_durable_permit_panic_is_sticky_before_wire() {
    use futures::FutureExt;
    use std::panic::AssertUnwindSafe;
    use telorite::update_listeners::DurablePollingError;
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_guarded_durable(
            0,
            |_| std::future::ready(Ok(())),
            |_| panic!("synthetic permit panic"),
        )
        .unwrap();
    {
        let mut stream = Box::pin(polling.as_stream());
        assert!(tokio::time::timeout(
            Duration::from_secs(5),
            AssertUnwindSafe(stream.next()).catch_unwind()
        )
        .await
        .unwrap()
        .is_err());
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
            Some(Err(DurablePollingError::RequestPermit(_)))
        ));
    }
    let mut next = Box::pin(polling.as_stream());
    assert!(matches!(
        tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
        Some(Err(DurablePollingError::RequestPermit(_)))
    ));
    assert!(next.next().await.is_none());
    assert!(tokio::time::timeout(Duration::from_millis(100), listener.accept()).await.is_err());
}

#[test]
fn guarded_durable_rejects_negative_offset_and_destructive_drop() {
    use telorite::update_listeners::PollingConfigError;
    assert!(matches!(
        durable_builder("127.0.0.1:9".into()).try_build_guarded_durable(
            -1,
            |_| std::future::ready(Ok(())),
            |_| Ok(())
        ),
        Err(PollingConfigError::NegativeDurableOffset)
    ));
    assert!(matches!(
        durable_builder("127.0.0.1:9".into()).drop_pending_updates().try_build_guarded_durable(
            0,
            |_| std::future::ready(Ok(())),
            |_| Ok(())
        ),
        Err(PollingConfigError::DurableDropConflict)
    ));
}

#[tokio::test]
async fn guarded_durable_current_positive_cursor_survives_empty_reply_and_final_ack() {
    use std::sync::atomic::{AtomicU64, Ordering};
    use telorite::update_listeners::RequestPermitUnconfirmed;
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let cursor = Arc::new(AtomicU64::new(71));
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_guarded_durable(
            71,
            {
                let cursor = cursor.clone();
                move |upd| {
                    cursor.store(u64::from(upd.id.0) + 1, Ordering::Release);
                    std::future::ready(Ok(()))
                }
            },
            move |request| {
                if u64::try_from(request.offset).ok() == Some(cursor.load(Ordering::Acquire)) {
                    Ok(())
                } else {
                    Err(RequestPermitUnconfirmed)
                }
            },
        )
        .unwrap();
    let server = tokio::spawn(serve(
        listener,
        vec![Exchange::new(71, &[]), Exchange::new(71, &[71]), Exchange::graceful(72, &[])],
    ));
    let stop = polling.stop_token();
    let mut stream = Box::pin(polling.as_stream());
    assert_eq!(
        tokio::time::timeout(Duration::from_secs(5), stream.next())
            .await
            .unwrap()
            .unwrap()
            .unwrap()
            .id
            .0,
        71
    );
    stop.stop();
    assert!(tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap().is_none());
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

#[tokio::test]
async fn observed_guarded_durable_binds_gapped_batches_to_the_checked_request() {
    use telorite::update_listeners::{DurablePollObservation, DurablePollRequest};
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let observed = Arc::new(Mutex::new(Vec::<DurablePollObservation>::new()));
    let permits = Arc::new(Mutex::new(Vec::<DurablePollRequest>::new()));
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .timeout(Duration::from_secs(7))
        .try_build_guarded_durable_observed(
            10,
            {
                let observed = observed.clone();
                let permits = permits.clone();
                move |observation| {
                    assert_eq!(permits.lock().unwrap().last(), Some(&observation.request()));
                    observed.lock().unwrap().push(observation);
                    std::future::ready(Ok(()))
                }
            },
            {
                let permits = permits.clone();
                move |request| {
                    permits.lock().unwrap().push(request);
                    Ok(())
                }
            },
        )
        .unwrap();
    let server = tokio::spawn(serve(
        listener,
        vec![
            Exchange { expected_timeout: Some(7), ..Exchange::new(10, &[10, 13, 16]) },
            Exchange { expected_timeout: Some(7), ..Exchange::new(17, &[20, 21]) },
            Exchange::graceful(22, &[22]),
        ],
    ));
    let stop = polling.stop_token();
    let mut stream = Box::pin(polling.as_stream());
    for (index, id) in [10, 13, 16, 20, 21].into_iter().enumerate() {
        let update = tokio::time::timeout(Duration::from_secs(5), stream.next())
            .await
            .unwrap()
            .unwrap()
            .unwrap();
        let observations = observed.lock().unwrap();
        assert_eq!(observations.len(), index + 1);
        let observation = observations.last().unwrap();
        let (offset, batch, ordinal): (i64, &[u32], usize) =
            if index < 3 { (10, &[10, 13, 16], index) } else { (17, &[20, 21], index - 3) };
        assert_eq!(update.id.0, id);
        assert_eq!(observation.update(), &update);
        assert_eq!(
            observation.request(),
            DurablePollRequest { offset, final_ack: false, timeout: Some(7) }
        );
        assert_eq!(
            observation.ordered_update_ids().iter().map(|id| id.0).collect::<Vec<_>>(),
            batch
        );
        assert_eq!(observation.ordinal(), ordinal);
        assert_eq!(observation.ordered_update_ids()[ordinal], update.id);
        assert_eq!(permits.lock().unwrap().last().unwrap().offset, offset);
    }
    stop.stop();
    assert!(tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap().is_none());
    assert_eq!(observed.lock().unwrap().len(), 5);
    assert_eq!(
        permits.lock().unwrap().last(),
        Some(&DurablePollRequest { offset: 22, final_ack: true, timeout: Some(0) })
    );
    let last = observed.lock().unwrap().pop().unwrap();
    assert_eq!(last.into_update().id.0, 21);
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

#[tokio::test]
async fn observed_guarded_durable_empty_error_and_lost_reply_do_not_observe() {
    use telorite::update_listeners::{DurablePollObservation, DurablePollingError};
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let observed = Arc::new(Mutex::new(Vec::<DurablePollObservation>::new()));
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_guarded_durable_observed(
            71,
            {
                let observed = observed.clone();
                move |observation| {
                    observed.lock().unwrap().push(observation);
                    std::future::ready(Ok(()))
                }
            },
            |request| {
                assert_eq!(request.offset, if request.final_ack { 72 } else { 71 });
                Ok(())
            },
        )
        .unwrap();
    let server = tokio::spawn(serve(
        listener,
        vec![
            Exchange::new(71, &[]),
            Exchange::api_error(71),
            Exchange::drop_connection(71),
            Exchange::new(71, &[71]),
            Exchange::graceful(72, &[72]),
        ],
    ));
    let stop = polling.stop_token();
    let mut stream = Box::pin(polling.as_stream());
    for _ in 0..2 {
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
            Some(Err(DurablePollingError::Request(_)))
        ));
        assert!(observed.lock().unwrap().is_empty());
    }
    assert_eq!(
        tokio::time::timeout(Duration::from_secs(5), stream.next())
            .await
            .unwrap()
            .unwrap()
            .unwrap()
            .id
            .0,
        71
    );
    stop.stop();
    assert!(tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap().is_none());
    {
        let observations = observed.lock().unwrap();
        assert_eq!(observations.len(), 1);
        assert_eq!(observations[0].ordinal(), 0);
        assert_eq!(observations[0].ordered_update_ids()[0].0, 71);
    }
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

#[tokio::test]
async fn observed_guarded_durable_stop_discards_suffix_and_final_ack_response() {
    use telorite::update_listeners::{
        DurablePollObservation, DurablePollingError, RequestPermitUnconfirmed,
    };
    for refuse_final in [false, true] {
        let socket = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        socket.set_nonblocking(true).unwrap();
        let observer = TcpListener::from_std(socket.try_clone().unwrap()).unwrap();
        let listener = TcpListener::from_std(socket).unwrap();
        let observed = Arc::new(Mutex::new(Vec::<DurablePollObservation>::new()));
        let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
            .try_build_guarded_durable_observed(
                0,
                {
                    let observed = observed.clone();
                    move |observation| {
                        observed.lock().unwrap().push(observation);
                        std::future::ready(Ok(()))
                    }
                },
                move |request| {
                    assert_eq!(request.offset, if request.final_ack { 11 } else { 0 });
                    if refuse_final && request.final_ack {
                        Err(RequestPermitUnconfirmed)
                    } else {
                        Ok(())
                    }
                },
            )
            .unwrap();
        let mut exchanges = vec![Exchange::new(0, &[10, 13, 16])];
        if !refuse_final {
            exchanges.push(Exchange::graceful(11, &[13]));
        }
        let server = tokio::spawn(serve(listener, exchanges));
        let stop = polling.stop_token();
        {
            let mut stream = Box::pin(polling.as_stream());
            assert_eq!(
                tokio::time::timeout(Duration::from_secs(5), stream.next())
                    .await
                    .unwrap()
                    .unwrap()
                    .unwrap()
                    .id
                    .0,
                10
            );
            stop.stop();
            if refuse_final {
                assert!(matches!(
                    tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                    Some(Err(DurablePollingError::RequestPermit(_)))
                ));
            }
            assert!(tokio::time::timeout(Duration::from_secs(5), stream.next())
                .await
                .unwrap()
                .is_none());
        }
        {
            let observations = observed.lock().unwrap();
            assert_eq!(observations.len(), 1);
            assert_eq!(observations[0].ordinal(), 0);
            assert_eq!(
                observations[0].ordered_update_ids().iter().map(|id| id.0).collect::<Vec<_>>(),
                vec![10, 13, 16]
            );
        }
        tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
        assert!(tokio::time::timeout(Duration::from_millis(100), observer.accept()).await.is_err());
    }
}

#[tokio::test]
async fn observed_guarded_durable_invalid_batch_never_observes_any_member() {
    use telorite::update_listeners::DurablePollingError;
    for ids in [&[10, 10][..], &[11, 10][..]] {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
            .try_build_guarded_durable_observed(
                0,
                |_| -> std::future::Ready<
                    Result<(), telorite::update_listeners::AdmissionUnconfirmed>,
                > { panic!("invalid batch must not reach observed hook") },
                |_| Ok(()),
            )
            .unwrap();
        let server = tokio::spawn(serve(listener, vec![Exchange::new(0, ids)]));
        for _ in 0..2 {
            let mut stream = Box::pin(polling.as_stream());
            assert!(matches!(
                tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                Some(Err(DurablePollingError::InvalidBatchOrder))
            ));
            assert!(stream.next().await.is_none());
        }
        tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
    }
}

#[tokio::test]
async fn observed_guarded_durable_pending_admission_stop_or_drop_stays_poisoned() {
    use telorite::update_listeners::DurablePollingError;
    for stop_pending in [false, true] {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let entered = Arc::new(tokio::sync::Notify::new());
        let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
            .try_build_guarded_durable_observed(
                0,
                {
                    let entered = entered.clone();
                    move |observation| {
                        assert_eq!(observation.ordinal(), 0);
                        assert_eq!(observation.update().id.0, 10);
                        assert_eq!(observation.ordered_update_ids().len(), 2);
                        let entered = entered.clone();
                        async move {
                            entered.notify_one();
                            std::future::pending().await
                        }
                    }
                },
                |request| {
                    assert_eq!(request.offset, 0);
                    assert!(!request.final_ack);
                    Ok(())
                },
            )
            .unwrap();
        let server = tokio::spawn(serve(listener, vec![Exchange::new(0, &[10, 13])]));
        let stop = polling.stop_token();
        {
            let mut stream = Box::pin(polling.as_stream());
            tokio::select! {
                item = stream.next() => panic!("unexpected admission completion: {item:?}"),
                result = tokio::time::timeout(Duration::from_secs(5), entered.notified()) => { result.expect("observed hook did not start"); }
            }
            if stop_pending {
                stop.stop();
                assert!(matches!(
                    tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                    Some(Err(DurablePollingError::Admission(_)))
                ));
                assert!(stream.next().await.is_none());
            }
        }
        let mut next = Box::pin(polling.as_stream());
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
            Some(Err(DurablePollingError::Admission(_)))
        ));
        assert!(next.next().await.is_none());
        tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
    }
}

async fn observed_guarded_durable_assert_panic_boundary<F, Fut>(mut hook: F)
where
    F: FnMut(telorite::update_listeners::DurablePollObservation) -> Fut + Send + 'static,
    Fut: std::future::Future<Output = Result<(), telorite::update_listeners::AdmissionUnconfirmed>>
        + Send
        + 'static,
{
    use futures::FutureExt;
    use std::panic::AssertUnwindSafe;
    use telorite::update_listeners::DurablePollingError;
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_guarded_durable_observed(
            0,
            move |observation| {
                assert_eq!(observation.ordinal(), 0);
                assert_eq!(observation.update().id.0, 10);
                assert_eq!(observation.ordered_update_ids().len(), 2);
                hook(observation)
            },
            |request| {
                assert_eq!(request.offset, 0);
                assert!(!request.final_ack);
                Ok(())
            },
        )
        .unwrap();
    let server = tokio::spawn(serve(listener, vec![Exchange::new(0, &[10, 13])]));
    {
        let stop = polling.stop_token();
        let mut stream = Box::pin(polling.as_stream());
        let result = tokio::time::timeout(
            Duration::from_secs(5),
            AssertUnwindSafe(stream.next()).catch_unwind(),
        )
        .await
        .unwrap();
        assert!(result.is_err());
        stop.stop();
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
            Some(Err(DurablePollingError::Admission(_)))
        ));
        assert!(stream.next().await.is_none());
    }
    let mut next = Box::pin(polling.as_stream());
    assert!(matches!(
        tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
        Some(Err(DurablePollingError::Admission(_)))
    ));
    assert!(next.next().await.is_none());
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}

#[tokio::test]
async fn observed_guarded_durable_constructor_poll_and_destructor_panic_stay_poisoned() {
    use std::{
        future::Future,
        pin::Pin,
        task::{Context, Poll},
    };
    use telorite::update_listeners::AdmissionUnconfirmed;
    observed_guarded_durable_assert_panic_boundary(
        |_| -> std::future::Ready<Result<(), AdmissionUnconfirmed>> {
            panic!("synthetic observed constructor panic")
        },
    )
    .await;
    observed_guarded_durable_assert_panic_boundary(|_| async {
        panic!("synthetic observed poll panic")
    })
    .await;
    struct PanicOnDrop;
    impl Future for PanicOnDrop {
        type Output = Result<(), AdmissionUnconfirmed>;
        fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Self::Output> {
            Poll::Ready(Ok(()))
        }
    }
    impl Drop for PanicOnDrop {
        fn drop(&mut self) {
            panic!("synthetic observed destructor panic")
        }
    }
    observed_guarded_durable_assert_panic_boundary(|_| PanicOnDrop).await;
}

#[tokio::test]
async fn observed_guarded_durable_permit_refusal_or_panic_never_observes() {
    use futures::FutureExt;
    use std::panic::AssertUnwindSafe;
    use telorite::update_listeners::{
        AdmissionUnconfirmed, DurablePollingError, RequestPermitUnconfirmed,
    };
    for allow_initial in [false, true] {
        for panic_on_refusal in [false, true] {
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let mut checks = 0;
            let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
                .try_build_guarded_durable_observed(
                    0,
                    |_| -> std::future::Ready<Result<(), AdmissionUnconfirmed>> {
                        panic!("refused request cannot observe a response")
                    },
                    move |request| {
                        assert_eq!(request.offset, 0);
                        checks += 1;
                        if allow_initial && checks == 1 {
                            return Ok(());
                        }
                        if panic_on_refusal {
                            panic!("synthetic permit panic");
                        }
                        Err(RequestPermitUnconfirmed)
                    },
                )
                .unwrap();
            {
                let mut stream = Box::pin(polling.as_stream());
                if panic_on_refusal {
                    let result = tokio::time::timeout(
                        Duration::from_secs(5),
                        AssertUnwindSafe(stream.next()).catch_unwind(),
                    )
                    .await
                    .unwrap();
                    assert!(result.is_err());
                } else {
                    assert!(matches!(
                        tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                        Some(Err(DurablePollingError::RequestPermit(_)))
                    ));
                }
                if panic_on_refusal {
                    assert!(matches!(
                        tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap(),
                        Some(Err(DurablePollingError::RequestPermit(_)))
                    ));
                }
                assert!(stream.next().await.is_none());
            }
            let mut next = Box::pin(polling.as_stream());
            assert!(matches!(
                tokio::time::timeout(Duration::from_secs(5), next.next()).await.unwrap(),
                Some(Err(DurablePollingError::RequestPermit(_)))
            ));
            assert!(next.next().await.is_none());
            assert!(tokio::time::timeout(Duration::from_millis(100), listener.accept())
                .await
                .is_err());
        }
    }
}

#[tokio::test]
async fn observed_guarded_durable_cancelled_in_flight_response_never_observes() {
    use telorite::update_listeners::AdmissionUnconfirmed;
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let mut polling = durable_builder(listener.local_addr().unwrap().to_string())
        .try_build_guarded_durable_observed(
            0,
            |_| -> std::future::Ready<Result<(), AdmissionUnconfirmed>> {
                panic!("cancelled normal response and final ack must not be observed")
            },
            |request| {
                assert_eq!(request.offset, 0);
                Ok(())
            },
        )
        .unwrap();
    let (arrived, received) = oneshot::channel();
    let server = tokio::spawn(serve(
        listener,
        vec![
            Exchange {
                offset: 0,
                graceful: false,
                expected_timeout: None,
                action: Action::HoldResponse(arrived),
            },
            Exchange::graceful(0, &[10]),
        ],
    ));
    let stop = polling.stop_token();
    let mut stream = Box::pin(polling.as_stream());
    tokio::select! {
        item = stream.next() => panic!("unexpected response: {item:?}"),
        result = tokio::time::timeout(Duration::from_secs(5), received) => { result.unwrap().unwrap(); }
    }
    stop.stop();
    assert!(tokio::time::timeout(Duration::from_secs(5), stream.next()).await.unwrap().is_none());
    assert!(stream.next().await.is_none());
    tokio::time::timeout(Duration::from_secs(5), server).await.unwrap().unwrap();
}
