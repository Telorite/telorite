#![cfg(all(feature = "webhooks-axum", feature = "update-queue-limit"))]
//! Source-independent pure-router lifecycle probes.
use std::{convert::Infallible, future::Future, pin::Pin, time::Duration};

use axum::{
    Router,
    body::{Body, Bytes},
    http::{Request, StatusCode},
};
use futures::{FutureExt, StreamExt};
use telorite::update_listeners::{
    AsUpdateStream, UpdateListener,
    webhooks::{Options, try_axum_no_setup_with_queue_capacity},
};
use tokio::sync::oneshot;
use tower::ServiceExt;

const WAIT: Duration = Duration::from_millis(500);
const SECRET: &str = "synthetic-fixture-only";

#[derive(Clone, Copy, Debug)]
enum Action {
    Clone(usize, usize),
    Send(usize, u32),
    Drop(usize),
    Stop,
    Stream,
    Shutdown,
    Begin(usize, u32),
    Release,
    Finish,
}
use Action::*;

const CASES: &[(&str, usize, &[Action])] = &[
    (
        "producer_copy",
        4,
        &[Send(0, 1), Clone(0, 1), Drop(0), Stream, Stream, Send(1, 2), Drop(1), Stream, Stream],
    ),
    (
        "stopped_owned",
        4,
        &[Send(0, 3), Send(0, 4), Shutdown, Stop, Stream, Stream, Stream, Shutdown, Drop(0)],
    ),
    (
        "capacity_2",
        2,
        &[Send(0, 5), Send(0, 6), Stream, Send(0, 7), Drop(0), Stream, Stream, Stream],
    ),
    ("inflight_drop", 4, &[Begin(0, 8), Drop(0), Stream, Release, Finish, Stream, Stream]),
    (
        "capacity_full",
        2,
        &[Send(0, 9), Send(0, 10), Send(0, 11), Drop(0), Stream, Stream, Stream, Stream],
    ),
    ("empty_producer_copy", 4, &[Clone(0, 1), Drop(0), Stream, Drop(1), Stream]),
];

fn payload(id: u32) -> Bytes {
    Bytes::from(format!(
        r#"{{"update_id":{id},"message":{{"message_id":{id},"date":1700000000,"chat":{{"id":1,"type":"private"}},"text":"fixture"}}}}"#
    ))
}

fn request(body: Body) -> Request<Body> {
    Request::builder()
        .method("POST")
        .uri("/fixture")
        .header("content-type", "application/json")
        .header("x-telegram-bot-api-secret-token", SECRET)
        .body(body)
        .unwrap()
}

async fn route(router: Router, body: Body) -> StatusCode {
    let reply = router.oneshot(request(body)).await.unwrap();
    reply.status()
}

fn label(a: Action) -> String {
    let slot = |i| if i == 0 { "A" } else { "B" };
    match a {
        Clone(i, j) => format!("clone({},{})", slot(i), slot(j)),
        Send(i, id) => format!("send({},{id})", slot(i)),
        Drop(i) => format!("drop({})", slot(i)),
        Stop => "stop".into(),
        Stream => "stream".into(),
        Shutdown => "shutdown".into(),
        Begin(i, id) => format!("begin({},{id})", slot(i)),
        Release => "release".into(),
        Finish => "finish".into(),
    }
}

async fn observe(capacity: usize, actions: &[Action]) -> Vec<String> {
    let mut observations = Vec::new();
    let options = Options {
        address: "127.0.0.1:0".parse().unwrap(),
        url: "https://fixture.invalid/fixture".parse().unwrap(),
        path: "/fixture".into(),
        certificate: None,
        max_connections: None,
        drop_pending_updates: false,
        secret_token: Some(SECRET.into()),
    };
    let (mut listener, shutdown, router) =
        try_axum_no_setup_with_queue_capacity(options, capacity).unwrap();
    let token = listener.stop_token();
    let mut stream = std::pin::pin!(listener.as_stream());
    let mut shutdown = std::pin::pin!(shutdown);
    let mut shutdown_done = false;
    let mut stream_done = false;
    let mut slots = [Some(router), None];
    let mut release: Option<(oneshot::Sender<Bytes>, u32)> = None;
    let mut inflight: Option<Pin<Box<dyn Future<Output = StatusCode>>>> = None;
    for &action in actions {
        let observed = match action {
            Clone(i, j) => {
                slots[j] = slots[i].clone();
                "cloned".into()
            }
            Send(i, id) => match tokio::time::timeout(
                WAIT,
                route(slots[i].as_ref().unwrap().clone(), Body::from(payload(id))),
            )
            .await
            {
                Ok(status) => status.as_u16().to_string(),
                Err(_) => "timeout".into(),
            },
            Drop(i) => {
                drop(slots[i].take());
                "dropped".into()
            }
            Stop => {
                token.stop();
                "signaled".into()
            }
            Stream => {
                if stream_done {
                    "already-eof".into()
                } else {
                    match stream.next().now_or_never() {
                        None => "pending".into(),
                        Some(None) => {
                            stream_done = true;
                            "eof".into()
                        }
                        Some(Some(Ok(update))) => format!("update:{}", update.id.0),
                        Some(Some(Err(infallible))) => match infallible {},
                    }
                }
            }
            Shutdown => {
                if shutdown_done {
                    "already-ready".into()
                } else if shutdown.as_mut().now_or_never().is_some() {
                    shutdown_done = true;
                    "ready".into()
                } else {
                    "pending".into()
                }
            }
            Begin(i, id) => {
                let (tx, rx) = oneshot::channel::<Bytes>();
                let body = Body::from_stream(futures::stream::once(async move {
                    Ok::<Bytes, Infallible>(rx.await.unwrap_or_default())
                }));
                let mut pending = Box::pin(route(slots[i].as_ref().unwrap().clone(), body));
                if let Some(status) = pending.as_mut().now_or_never() {
                    format!("early:{}", status.as_u16())
                } else {
                    release = Some((tx, id));
                    inflight = Some(pending);
                    "pending".into()
                }
            }
            Release => match release.take() {
                Some((tx, id)) => {
                    if tx.send(payload(id)).is_ok() {
                        "released".into()
                    } else {
                        "receiver-dropped".into()
                    }
                }
                None => "no-inflight".into(),
            },
            Finish => match inflight.take() {
                Some(fut) => match tokio::time::timeout(WAIT, fut).await {
                    Ok(status) => status.as_u16().to_string(),
                    Err(_) => "timeout".into(),
                },
                None => "no-inflight".into(),
            },
        };
        observations.push(observed);
    }
    observations
}

#[tokio::test(flavor = "current_thread")]
async fn cleanroom_local_webhook_lifecycle_matrix() {
    let mut fixtures = include_str!("fixtures/cleanroom/webhook.tsv").lines().skip(1);
    let mut accepted_count = 0;
    let mut delivered_count = 0;
    let mut rejected_count = 0;
    for &(name, capacity, actions) in CASES {
        let f: Vec<_> = fixtures.next().unwrap().split('\t').collect();
        assert_eq!(f[0], name);
        assert_eq!(f[1].parse::<usize>().unwrap(), capacity);
        assert_eq!(f[2], actions.iter().copied().map(label).collect::<Vec<_>>().join(";"));
        let observations = observe(capacity, actions).await;
        assert_eq!(observations.len(), actions.len());
        let mut owners = [true, false];
        let mut stopped = false;
        let mut inflight = None;
        let mut accepted = Vec::new();
        let mut rejected = Vec::new();
        let mut uncertain = Vec::new();
        let mut delivered = Vec::new();
        let mut eof = false;
        let mut last_stream = None;
        for (&action, obs) in actions.iter().zip(&observations) {
            let response =
                |id, accepted: &mut Vec<u32>, rejected: &mut Vec<u32>, uncertain: &mut Vec<u32>| {
                    if obs == "timeout" {
                        uncertain.push(id);
                    } else if obs.parse::<u16>().is_ok_and(|code| (200..300).contains(&code)) {
                        accepted.push(id);
                    } else {
                        rejected.push(id);
                    }
                };
            match action {
                Clone(_, j) => {
                    owners[j] = true;
                    assert_eq!(obs, "cloned", "{name}");
                }
                Drop(i) => {
                    owners[i] = false;
                    assert_eq!(obs, "dropped", "{name}");
                }
                Send(_, id) => response(id, &mut accepted, &mut rejected, &mut uncertain),
                Begin(_, id) => {
                    inflight = Some(id);
                    assert_eq!(obs, "pending", "{name}");
                }
                Release => assert_eq!(obs, "released", "{name}"),
                Finish => {
                    response(inflight.take().unwrap(), &mut accepted, &mut rejected, &mut uncertain)
                }
                Stop => {
                    stopped = true;
                    assert_eq!(obs, "signaled", "{name}");
                }
                Shutdown => assert!(
                    if stopped {
                        matches!(obs.as_str(), "ready" | "already-ready")
                    } else {
                        obs == "pending"
                    },
                    "{name}: shutdown before/after signal {obs}"
                ),
                Stream => {
                    last_stream = Some(obs.as_str());
                    if let Some(id) = obs.strip_prefix("update:") {
                        let id = id.parse::<u32>().unwrap();
                        assert!(!eof && !delivered.contains(&id), "{name}: duplicate or after EOF");
                        delivered.push(id);
                    }
                    if matches!(obs.as_str(), "eof" | "already-eof") {
                        assert!(
                            stopped || (owners == [false, false] && inflight.is_none()),
                            "{name}: premature EOF"
                        );
                        eof = true;
                    }
                }
            }
        }
        assert!(
            accepted.iter().all(|id| delivered.iter().filter(|n| *n == id).count() == 1),
            "{name}: accepted updates lost"
        );
        assert!(
            !rejected.iter().any(|id| delivered.contains(id)),
            "{name}: rejected update delivered"
        );
        assert!(uncertain.is_empty(), "{name}: unexpected local timeout");
        if owners == [false, false] && !stopped && inflight.is_none() {
            assert!(
                matches!(last_stream, Some("eof" | "already-eof")),
                "{name}: last producer did not close drained stream"
            );
        }
        if name == "capacity_full" {
            assert_eq!(accepted.len(), capacity);
            assert_eq!(rejected.len(), 1);
        } else {
            assert!(rejected.is_empty(), "{name}: valid local admission unexpectedly rejected");
        }
        accepted_count += accepted.len();
        rejected_count += rejected.len();
        delivered_count += delivered.len();
    }
    assert!(fixtures.next().is_none());
    assert!(accepted_count > 0 && rejected_count > 0);
    assert_eq!(accepted_count, delivered_count);
}
