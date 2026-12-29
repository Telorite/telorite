//! Independent coordinator model: completion cannot overtake the delete
//! response. Cancelling an EOF await is not completion.
#![cfg(feature = "webhooks-axum")]
use axum::{
    extract::State,
    http::{StatusCode, Uri},
    routing::post,
    Json, Router,
};
use futures::StreamExt;
use serde_json::{json, Value};
use std::{
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
    time::Duration,
};
use telorite::{
    update_listeners::{
        webhooks::{self, Options},
        AsUpdateStream, UpdateListener,
    },
    Bot,
};
use tokio::{net::TcpListener, sync::Notify};

#[derive(Default)]
struct Registration {
    active: AtomicUsize,
    sets: AtomicUsize,
    deletes: AtomicUsize,
    entered: Notify,
    release: Notify,
    reject: bool,
}
async fn oracle(State(s): State<Arc<Registration>>, uri: Uri) -> Json<Value> {
    match uri.path().to_ascii_lowercase().as_str() {
        "/bot123:offline/setwebhook" => {
            let generation = s.sets.fetch_add(1, Ordering::SeqCst) + 1;
            s.active.store(generation, Ordering::SeqCst);
        }
        "/bot123:offline/deletewebhook" => {
            s.deletes.fetch_add(1, Ordering::SeqCst);
            s.entered.notify_one();
            s.release.notified().await;
            if s.reject {
                return Json(
                    json!({"ok":false,"error_code":400,"description":"Bad Request: synthetic rejection"}),
                );
            }
            s.active.store(0, Ordering::SeqCst);
        }
        _ => panic!("non-fixture method"),
    }
    Json(json!({"ok":true,"result":true}))
}

async fn one(
    queued: usize,
    reject: bool,
    cancel_wait: bool,
    late: bool,
    after_delete: usize,
    after_restart: usize,
) {
    let mock = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let url = format!("http://{}", mock.local_addr().unwrap()).parse().unwrap();
    let state = Arc::new(Registration { reject, ..Default::default() });
    let router = Router::new().route("/{*method}", post(oracle)).with_state(state.clone());
    let backend = tokio::spawn(async move { axum::serve(mock, router).await.unwrap() });
    let socket = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let address = socket.local_addr().unwrap();
    drop(socket);
    let client = reqwest::Client::builder().no_proxy().build().unwrap();
    let bot = Bot::with_client("123:offline", client.clone()).set_api_url(url);
    let opts = Options::new(address, "https://example.org/old".parse().unwrap())
        .secret_token("local_fixture".into());
    let mut listener = webhooks::axum(bot.clone(), opts).await.unwrap();
    let update = |id: u32| {
        client
            .post(format!("http://{address}/old"))
            .header("x-telegram-bot-api-secret-token", "local_fixture")
            .body(json!({"update_id":id,"new_future_kind":{}}).to_string())
    };
    assert_eq!(state.active.load(Ordering::SeqCst), 1);
    for id in 1..=queued as u32 {
        assert_eq!(update(id).send().await.unwrap().status(), StatusCode::OK);
    }
    listener.stop_token().stop();
    state.entered.notified().await;
    let mut stream = Box::pin(listener.as_stream());
    for id in 1..=queued as u32 {
        assert_eq!(stream.next().await.unwrap().unwrap().id.0, id, "accepted prefix must drain");
    }
    let mut wait = Box::pin(stream.next());
    assert!(futures::poll!(&mut wait).is_pending(), "delete still pending");
    if cancel_wait {
        drop(wait);
        wait = Box::pin(stream.next());
        assert!(
            futures::poll!(&mut wait).is_pending(),
            "cancelled observer cannot signal completion"
        );
    }
    if late {
        assert_eq!(update(99).send().await.unwrap().status(), StatusCode::SERVICE_UNAVAILABLE);
    }
    assert!(futures::poll!(&mut wait).is_pending(), "no premature completion after late update");
    assert_eq!(state.deletes.load(Ordering::SeqCst), 1);
    state.release.notify_one();
    assert!(wait.await.is_none());
    assert_eq!(state.active.load(Ordering::SeqCst), after_delete);
    let opts =
        Options::new("127.0.0.1:0".parse().unwrap(), "https://example.org/new".parse().unwrap());
    let (_next, _stop, _router) = webhooks::axum_to_router(bot, opts).await.unwrap();
    assert_eq!(state.active.load(Ordering::SeqCst), after_restart);
    assert_eq!(state.deletes.load(Ordering::SeqCst), 1);
    backend.abort();
    let _ = backend.await;
}

#[tokio::test]
async fn independent_webhook_completion_interleavings() {
    let mut cases = 0;
    for row in include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/async-protocol-traces.tsv"
    ))
    .lines()
    .filter(|x| x.starts_with("webhook\t"))
    {
        let cols: Vec<_> = row.split('\t').collect();
        assert_eq!(cols.len(), 7);
        let queued = cols[1].parse().unwrap();
        let flag = |x: &str| match x {
            "0" => false,
            "1" => true,
            _ => panic!("invalid model boolean"),
        };
        let (reject, cancel, late) = (flag(cols[2]), flag(cols[3]), flag(cols[4]));
        tokio::time::timeout(
            Duration::from_secs(8),
            one(queued, reject, cancel, late, cols[5].parse().unwrap(), cols[6].parse().unwrap()),
        )
        .await
        .unwrap_or_else(|_| panic!("webhook trace timeout {row}"));
        println!("TRACE {row}");
        cases += 1;
    }
    assert_eq!(cases, 16);
    println!("independent webhook completion traces: {cases}");
}
