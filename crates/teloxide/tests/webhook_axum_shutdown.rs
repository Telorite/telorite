//! Exercises the public webhook listener and router adapter.
//! No webhook request is delivered, and the Bot API is a local HTTP mock.
#![cfg(feature = "webhooks-axum")]

use std::{
    io::ErrorKind,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
    time::Duration,
};

use futures::{FutureExt, StreamExt};

use axum::{
    extract::State,
    http::{StatusCode, Uri},
    routing::post,
    Json, Router,
};
use telorite::{
    update_listeners::{
        webhooks::{self, Options},
        AsUpdateStream, UpdateListener,
    },
    Bot,
};
use tokio::{
    net::{TcpListener, TcpStream},
    sync::oneshot,
    task::JoinHandle,
    time::timeout,
};

const DEADLINE: Duration = Duration::from_secs(5);

#[derive(Default)]
struct Calls {
    set: AtomicUsize,
    delete: AtomicUsize,
    unexpected: AtomicUsize,
}

async fn bot_api(
    State(calls): State<Arc<Calls>>,
    uri: Uri,
) -> (StatusCode, Json<serde_json::Value>) {
    let path = uri.path().to_ascii_lowercase();
    let status = match path.as_str() {
        "/bot123:offline/setwebhook" => {
            calls.set.fetch_add(1, Ordering::Relaxed);
            StatusCode::OK
        }
        "/bot123:offline/deletewebhook" => {
            calls.delete.fetch_add(1, Ordering::Relaxed);
            StatusCode::OK
        }
        _ => {
            calls.unexpected.fetch_add(1, Ordering::Relaxed);
            StatusCode::NOT_FOUND
        }
    };
    (status, Json(serde_json::json!({"ok": status.is_success(), "result": true})))
}

async fn mock_bot_api() -> (Bot, Arc<Calls>, oneshot::Sender<()>, JoinHandle<std::io::Result<()>>) {
    let api = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let api_url = format!("http://{}", api.local_addr().unwrap()).parse().unwrap();
    let calls = Arc::new(Calls::default());
    let api_router =
        Router::new().route("/{*method}", post(bot_api)).with_state(Arc::clone(&calls));
    let (api_stop, api_stopped) = oneshot::channel::<()>();
    let api_task = tokio::spawn(async move {
        axum::serve(api, api_router)
            .with_graceful_shutdown(async {
                let _ = api_stopped.await;
            })
            .await
    });

    (Bot::new("123:offline").set_api_url(api_url), calls, api_stop, api_task)
}

#[tokio::test]
async fn axum_router_stops_gracefully_without_incoming_requests() {
    let (bot, calls, api_stop, api_task) = mock_bot_api().await;

    // This public adapter returns the same stop future used by webhooks::axum,
    // but lets the test own the already-bound socket and await server exit.
    let socket = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let webhook_addr = socket.local_addr().unwrap();
    let opts = Options::new(webhook_addr, "https://example.org/tg".parse().unwrap());
    let (mut updates, stop_flag, app) = timeout(DEADLINE, webhooks::axum_to_router(bot, opts))
        .await
        .expect("registering the webhook timed out")
        .expect("mock setWebhook must succeed");
    assert_eq!(calls.set.load(Ordering::Relaxed), 1);
    assert_eq!(calls.delete.load(Ordering::Relaxed), 0);

    let server =
        tokio::spawn(
            async move { axum::serve(socket, app).with_graceful_shutdown(stop_flag).await },
        );
    // Confirm the socket accepts TCP, without making an HTTP request.
    let probe = timeout(DEADLINE, TcpStream::connect(webhook_addr)).await.unwrap().unwrap();
    drop(probe);

    updates.stop_token().stop();
    timeout(DEADLINE, server)
        .await
        .expect("webhook server did not stop")
        .expect("webhook server task panicked")
        .expect("webhook server returned an I/O error");
    let refusal = timeout(DEADLINE, TcpStream::connect(webhook_addr))
        .await
        .expect("checking the closed socket timed out")
        .expect_err("webhook socket still accepts connections");
    assert_eq!(refusal.kind(), ErrorKind::ConnectionRefused);

    api_stop.send(()).unwrap();
    timeout(DEADLINE, api_task).await.unwrap().unwrap().unwrap();
    assert_eq!(calls.set.load(Ordering::Relaxed), 1);
    assert_eq!(calls.delete.load(Ordering::Relaxed), 1);
    assert_eq!(calls.unexpected.load(Ordering::Relaxed), 0);
}

#[tokio::test]
async fn axum_stops_gracefully_without_incoming_requests() {
    let (bot, calls, api_stop, api_task) = mock_bot_api().await;
    // The high-level listener binds its own socket. Port zero avoids a
    // reserve/release race and no webhook request is needed to trigger shutdown.
    let opts =
        Options::new("127.0.0.1:0".parse().unwrap(), "https://example.org/tg".parse().unwrap());
    let mut listener = timeout(DEADLINE, webhooks::axum(bot, opts))
        .await
        .expect("registering the webhook timed out")
        .expect("mock setWebhook must succeed");
    assert_eq!(calls.set.load(Ordering::Relaxed), 1);
    let stop = listener.stop_token();
    let mut updates = std::pin::pin!(listener.as_stream());
    assert!(updates.next().now_or_never().is_none(), "webhook stream closed before stop");
    assert_eq!(calls.delete.load(Ordering::Relaxed), 0);

    stop.stop();
    // With no incoming request the router keeps the only sender. EOF observes
    // that the spawned server has released it after running the delete future.
    assert!(timeout(DEADLINE, updates.next())
        .await
        .expect("spawned webhook stream did not release its router")
        .is_none());

    api_stop.send(()).unwrap();
    timeout(DEADLINE, api_task).await.unwrap().unwrap().unwrap();
    assert_eq!(calls.set.load(Ordering::Relaxed), 1);
    assert_eq!(calls.delete.load(Ordering::Relaxed), 1);
    assert_eq!(calls.unexpected.load(Ordering::Relaxed), 0);
}

#[tokio::test]
async fn dropping_axum_listener_runs_delete_webhook() {
    // Hunt H16: dropping the high-level listener without an explicit
    // stop() must still shut the spawned server down (delete_webhook
    // observed) instead of leaking the socket and registration.
    let (bot, calls, api_stop, api_task) = mock_bot_api().await;
    let opts =
        Options::new("127.0.0.1:0".parse().unwrap(), "https://example.org/tg".parse().unwrap());
    let listener = timeout(DEADLINE, webhooks::axum(bot, opts))
        .await
        .expect("registering the webhook timed out")
        .expect("mock setWebhook must succeed");
    assert_eq!(calls.set.load(Ordering::Relaxed), 1);
    assert_eq!(calls.delete.load(Ordering::Relaxed), 0);

    drop(listener);

    let deadline = std::time::Instant::now() + DEADLINE;
    while calls.delete.load(Ordering::Relaxed) == 0 {
        assert!(std::time::Instant::now() < deadline, "deleteWebhook must run after listener drop");
        tokio::time::sleep(Duration::from_millis(10)).await;
    }

    api_stop.send(()).unwrap();
    timeout(DEADLINE, api_task).await.unwrap().unwrap().unwrap();
    assert_eq!(calls.delete.load(Ordering::Relaxed), 1);
    assert_eq!(calls.unexpected.load(Ordering::Relaxed), 0);
}

#[tokio::test]
async fn last_router_drop_finishes_listener_after_drain() {
    use axum::{body::Body, http::Request};
    use tower::ServiceExt;

    let opts =
        Options::new("127.0.0.1:0".parse().unwrap(), "https://example.org/tg".parse().unwrap());
    let (mut listener, _stop, router) = webhooks::axum_no_setup(opts);
    let response = router
        .clone()
        .oneshot(
            Request::post("/tg")
                .body(Body::from(r#"{"update_id":7,"future_update_kind":true}"#))
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(response.status(), StatusCode::OK);

    let mut stream = Box::pin(listener.as_stream());
    assert_eq!(stream.next().await.unwrap().unwrap().id.0, 7);
    let mut next = Box::pin(stream.next());
    assert!(futures::poll!(&mut next).is_pending(), "router is still alive");
    drop(router);
    assert!(timeout(DEADLINE, next)
        .await
        .expect("last router dropped but listener is stuck")
        .is_none());
    assert!(stream.next().await.is_none());
}

#[derive(Default)]
struct RegistrationState {
    active: AtomicUsize,
    sets: AtomicUsize,
    entered: tokio::sync::Notify,
    release: tokio::sync::Notify,
    finished: tokio::sync::Notify,
    reject_delete: bool,
}

async fn registration_probe(
    State(state): State<Arc<RegistrationState>>,
    uri: Uri,
) -> Json<serde_json::Value> {
    match uri.path().to_ascii_lowercase().as_str() {
        "/bot123:offline/setwebhook" => {
            let generation = state.sets.fetch_add(1, Ordering::SeqCst) + 1;
            state.active.store(generation, Ordering::SeqCst);
        }
        "/bot123:offline/deletewebhook" => {
            state.entered.notify_one();
            state.release.notified().await;
            if state.reject_delete {
                state.finished.notify_one();
                return Json(
                    serde_json::json!({"ok":false,"error_code":400,"description":"Bad Request: fixture refused deletion"}),
                );
            }
            state.active.store(0, Ordering::SeqCst);
            state.finished.notify_one();
        }
        _ => panic!("unexpected local method"),
    }
    Json(serde_json::json!({"ok":true,"result":true}))
}

async fn rollout(reject_delete: bool, late_post: bool) {
    let api = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let url = format!("http://{}", api.local_addr().unwrap()).parse().unwrap();
    let state = Arc::new(RegistrationState { reject_delete, ..Default::default() });
    let app = Router::new().route("/{*method}", post(registration_probe)).with_state(state.clone());
    let api_task = tokio::spawn(async move { axum::serve(api, app).await.unwrap() });
    let socket = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let address = socket.local_addr().unwrap();
    drop(socket);
    let client = reqwest::Client::builder().no_proxy().build().unwrap();
    let bot = Bot::with_client("123:offline", client.clone()).set_api_url(url);
    let opts = Options::new(address, "https://example.org/old".parse().unwrap())
        .secret_token("local_fixture".into());
    let mut listener = webhooks::axum(bot.clone(), opts).await.unwrap();
    assert_eq!(state.active.load(Ordering::SeqCst), 1);
    listener.stop_token().stop();
    state.entered.notified().await;
    let mut stream = Box::pin(listener.as_stream());
    let mut end = Box::pin(stream.next());
    assert!(futures::poll!(&mut end).is_pending());
    if late_post {
        let response = client
            .post(format!("http://{address}/old"))
            .header("x-telegram-bot-api-secret-token", "local_fixture")
            .body(r#"{"update_id":8,"future_update_kind":true}"#)
            .send()
            .await
            .unwrap();
        assert_eq!(response.status(), StatusCode::SERVICE_UNAVAILABLE);
    }
    let early = match futures::poll!(&mut end) {
        std::task::Poll::Ready(None) => true,
        std::task::Poll::Pending => false,
        _ => panic!("unexpected update"),
    };
    if !early {
        state.release.notify_one();
        assert!(end.await.is_none());
    }
    if reject_delete {
        assert!(!early);
        state.finished.notified().await;
        assert_eq!(state.active.load(Ordering::SeqCst), 1);
        eprintln!("delete rejected: EOF with original registration still active");
    } else {
        // Create the replacement only after the previous stream returned EOF.
        let opts = Options::new(
            "127.0.0.1:0".parse().unwrap(),
            "https://example.org/new".parse().unwrap(),
        );
        let (_next, _stop, _router) = webhooks::axum_to_router(bot, opts).await.unwrap();
        if early {
            state.release.notify_one();
        }
        state.finished.notified().await;
        let active = state.active.load(Ordering::SeqCst);
        eprintln!("late_post={late_post} early_eof={early} active={active}");
        assert_eq!(active, 2, "old delete removed the replacement after waiting for EOF");
    }
    api_task.abort();
}

#[tokio::test]
async fn sequential_restart_with_late_post() {
    timeout(DEADLINE, rollout(false, true)).await.unwrap()
}

#[tokio::test]
async fn sequential_restart_without_late_post() {
    timeout(DEADLINE, rollout(false, false)).await.unwrap()
}

#[tokio::test]
async fn rejected_deletion_still_yields_eof() {
    timeout(DEADLINE, rollout(true, false)).await.unwrap()
}

#[tokio::test]
async fn router_ownership_and_buffered_prefix_matrix() {
    use axum::{body::Body, http::Request};
    use tower::ServiceExt;

    for drop_before_drain in [false, true] {
        let opts =
            Options::new("127.0.0.1:0".parse().unwrap(), "https://example.org/tg".parse().unwrap());
        let (mut listener, _stop, router) = webhooks::axum_no_setup_with_queue_capacity(opts, 2);
        let survivor = router.clone();
        let other = router.clone();
        for (id, expected) in
            [(7, StatusCode::OK), (8, StatusCode::OK), (9, StatusCode::SERVICE_UNAVAILABLE)]
        {
            let response = router
                .clone()
                .oneshot(
                    Request::post("/tg")
                        .body(Body::from(format!(
                            r#"{{"update_id":{id},"future_update_kind":true}}"#
                        )))
                        .unwrap(),
                )
                .await
                .unwrap();
            assert_eq!(response.status(), expected);
        }
        drop(other);
        drop(router);
        let mut survivor = Some(survivor);
        if drop_before_drain {
            drop(survivor.take());
        }
        let mut stream = Box::pin(listener.as_stream());
        for id in [7, 8] {
            assert_eq!(timeout(DEADLINE, stream.next()).await.unwrap().unwrap().unwrap().id.0, id,);
        }
        let mut next = Box::pin(stream.next());
        if !drop_before_drain {
            assert!(futures::poll!(&mut next).is_pending(), "one router still retains a sender");
            drop(survivor.take());
        }
        assert!(timeout(DEADLINE, next).await.unwrap().is_none());
    }
}

#[tokio::test]
async fn last_request_retains_sender_until_completion_or_cancellation() {
    use axum::{
        body::{Body, Bytes},
        http::Request,
    };
    use tokio::sync::Notify;
    use tower::ServiceExt;

    for cancel in [false, true] {
        let opts =
            Options::new("127.0.0.1:0".parse().unwrap(), "https://example.org/tg".parse().unwrap());
        let (mut listener, _stop, router) = webhooks::axum_no_setup(opts);
        let release = Arc::new(Notify::new());
        let body = Body::from_stream(futures::stream::once({
            let release = release.clone();
            async move {
                release.notified().await;
                Ok::<_, std::convert::Infallible>(Bytes::from_static(
                    br#"{"update_id":7,"future_update_kind":true}"#,
                ))
            }
        }));
        // Consume the last router. Its request future is the remaining
        // producer, suspended while reading the body.
        let mut request = Box::pin(router.oneshot(Request::post("/tg").body(body).unwrap()));
        assert!(futures::poll!(&mut request).is_pending());
        let mut stream = Box::pin(listener.as_stream());
        let mut next = Box::pin(stream.next());
        assert!(futures::poll!(&mut next).is_pending(), "live request must keep the queue open");
        if cancel {
            drop(request);
            assert!(timeout(DEADLINE, next).await.unwrap().is_none());
        } else {
            release.notify_one();
            let response = timeout(DEADLINE, &mut request).await.unwrap().unwrap();
            assert_eq!(response.status(), StatusCode::OK);
            drop(request);
            assert_eq!(timeout(DEADLINE, next).await.unwrap().unwrap().unwrap().id.0, 7);
            assert!(timeout(DEADLINE, stream.next()).await.unwrap().is_none());
        }
    }
}
