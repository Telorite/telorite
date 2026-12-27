#![cfg(not(target_arch = "wasm32"))]

//! Independent public-API runtime matrix verified against frozen abstract
//! contracts.
use serde_json::{json, Value};
use std::{
    future::Future,
    num::{NonZeroU32, NonZeroUsize},
    pin::Pin,
    task::{Context, Poll, Waker},
    time::{Duration, SystemTime},
};
use telorite::outbound::*;

const EPSILON: Duration = Duration::from_millis(1);

fn metadata(chat: i64, weight: u32) -> OutboundMetadata {
    OutboundMetadata {
        scope: OutboundScope::Chat(OutboundChatKey::id(chat)),
        class: OutboundClass::new(1),
        priority: OutboundPriority::new(128),
        weight: NonZeroU32::new(weight).unwrap(),
    }
}

fn queue(capacity: Option<u32>, global_window: Duration, chat_window: Duration) -> OutboundQueue {
    let mut settings = OutboundSettings::default();
    if let Some(cap) = capacity {
        settings.limits = OutboundLimits {
            global: vec![WindowLimit::new(cap * 2, global_window)],
            chat: vec![WindowLimit::new(cap, chat_window)],
        };
    }
    OutboundQueue::new_spawn(settings).expect("valid adapter settings")
}

enum Held {
    Waiting(OutboundAcquire),
    Granted(OutboundPermit),
    Error(String),
    Removed,
}
impl Held {
    fn new(acquire: OutboundAcquire) -> Self {
        Self::Waiting(acquire)
    }
    fn poll(&mut self) {
        if let Self::Waiting(fut) = self {
            let mut cx = Context::from_waker(Waker::noop());
            if let Poll::Ready(value) = Pin::new(fut).poll(&mut cx) {
                *self = match value {
                    Ok(p) => Self::Granted(p),
                    Err(e) => Self::Error(format!("{e:?}")),
                }
            }
        }
    }
    fn observe(&self) -> Value {
        match self {
            Self::Waiting(_) => json!({"state":"pending"}),
            Self::Granted(_) => json!({"state":"granted"}),
            Self::Error(e) => json!({"state":"error","error":e}),
            Self::Removed => json!({"state":"removed"}),
        }
    }
    fn start(&mut self) -> bool {
        if let Self::Granted(permit) = self {
            permit.start();
            true
        } else {
            false
        }
    }
    fn remove(&mut self) {
        *self = Self::Removed;
    }
    async fn complete(&mut self, outcome: OutboundCompletion) -> bool {
        if let Self::Granted(permit) = std::mem::replace(self, Self::Removed) {
            permit.complete_and_await(outcome).await;
            true
        } else {
            false
        }
    }
}
async fn sample(queue: &OutboundQueue, mut jobs: [&mut Held; 3]) -> Value {
    // Snapshot requests provide a public actor roundtrip. Repetition only drains
    // messages and does not advance virtual time; no grant order is inferred
    // from this loop.
    for _ in 0..16 {
        tokio::task::yield_now().await;
        for job in &mut jobs {
            job.poll();
        }
        let _ = queue.handle().snapshot().await;
    }
    for job in &mut jobs {
        job.poll();
    }
    let snapshot = queue.handle().snapshot().await;
    json!({
        "jobs": jobs.iter().map(|job| job.observe()).collect::<Vec<_>>(),
        "snapshot": snapshot.map(|s| json!({"pending":s.pending,"in_flight":s.in_flight,"blocked":s.blocked,"delayed":s.delayed,"candidates":s.candidates,"reservations":s.reservations}))
    })
}

fn number(input: &Value, key: &str, default: u32) -> Option<u32> {
    input.get(key).map(|v| v.as_u64().and_then(|n| n.try_into().ok())).unwrap_or(Some(default))
}
fn weights(input: &Value) -> Option<[u32; 2]> {
    if input.get("weights").is_none() {
        return Some([1, 1]);
    }
    let v = input["weights"].as_array()?;
    if v.len() != 2 {
        return None;
    }
    Some([v[0].as_u64()?.try_into().ok()?, v[1].as_u64()?.try_into().ok()?])
}
fn unsupported(reason: &str) -> Value {
    json!({"unsupported":reason})
}

async fn scheduler(input: &Value) -> Value {
    let scenario = input["scenario"].as_str().unwrap_or("");
    let Some(cap) = number(input, "capacity", 1) else {
        return unsupported("capacity must be integer");
    };
    let Some(w) = weights(input) else {
        return unsupported("weights must be a pair of positive integers");
    };
    if !(1..=2).contains(&cap) || w.iter().any(|&v| v == 0 || v > cap) {
        return unsupported(
            "scheduler weights must fit the positive chat window (capacity 1 or 2)",
        );
    }
    let Some(global_secs) = number(input, "global_window_secs", 10) else {
        return unsupported("global_window_secs must be an integer");
    };
    let Some(chat_secs) = number(input, "chat_window_secs", 10) else {
        return unsupported("chat_window_secs must be an integer");
    };
    if ![2, 3, 5, 10].contains(&global_secs) || ![2, 3, 5, 10].contains(&chat_secs) {
        return unsupported("window seconds must be one of 2, 3, 5, 10");
    }
    let global_window = Duration::from_secs(global_secs.into());
    let chat_window = Duration::from_secs(chat_secs.into());
    let first_window = global_window.min(chat_window);
    let remaining = global_window.max(chat_window) - first_window;
    let queue = queue((scenario != "lane_exclusive").then_some(cap), global_window, chat_window);
    let handle = queue.handle();
    let mut a;
    let mut b = Held::Removed;
    let mut c = Held::Removed;
    let result = match scenario {
        "scope_progress" => {
            a = Held::new(handle.acquire(metadata(101, cap)));
            let baseline = sample(&queue, [&mut a, &mut b, &mut c]).await;
            let completion = a.complete(OutboundCompletion::Success).await;
            b = Held::new(handle.acquire(metadata(101, w[0])));
            c = Held::new(handle.acquire(metadata(202, w[1])));
            let concurrent = sample(&queue, [&mut a, &mut b, &mut c]).await;
            tokio::time::advance(first_window + EPSILON).await;
            let after_first_window = sample(&queue, [&mut a, &mut b, &mut c]).await;
            if !remaining.is_zero() {
                tokio::time::advance(remaining).await;
            }
            let after_window = sample(&queue, [&mut a, &mut b, &mut c]).await;
            json!({"baseline":baseline,"baseline_completion":completion,"concurrent":concurrent,"after_first_window":after_first_window,"after_window":after_window})
        }
        "cancel_refund" => {
            let cut = input["cut"].as_str().unwrap_or("after_grant_before_start");
            let method = input["completion"].as_str().unwrap_or("drop");
            if !["drop", "no_request", "success"].contains(&method) {
                return unsupported("completion must be drop, no_request, or success");
            }
            if cut == "after_start" && method == "no_request" {
                return unsupported("NoRequest explicitly proves no outbound request started");
            }
            if cut == "before_grant" {
                if method != "drop" {
                    return unsupported("pending acquires only support dropping the future");
                }
                a = Held::new(handle.acquire(metadata(101, cap)));
                let initial = sample(&queue, [&mut a, &mut b, &mut c]).await;
                b = Held::new(handle.acquire(metadata(101, w[0])));
                let pre = sample(&queue, [&mut a, &mut b, &mut c]).await;
                b.remove();
                let completion = a.complete(OutboundCompletion::Success).await;
                c = Held::new(handle.acquire(metadata(101, w[1])));
                let post = sample(&queue, [&mut a, &mut b, &mut c]).await;
                tokio::time::advance(first_window + EPSILON).await;
                let after_first_window = sample(&queue, [&mut a, &mut b, &mut c]).await;
                if !remaining.is_zero() {
                    tokio::time::advance(remaining).await;
                }
                let after_window = sample(&queue, [&mut a, &mut b, &mut c]).await;
                json!({"initial":initial,"before_cut":pre,"blocker_completion":completion,"after_cut":post,"after_first_window":after_first_window,"after_window":after_window})
            } else if ["after_grant_before_start", "after_start"].contains(&cut) {
                // Saturate the same-chat window with the cancelled/released owner so the
                // next grant distinguishes accounting behavior.
                a = Held::new(handle.acquire(metadata(101, cap)));
                let baseline = sample(&queue, [&mut a, &mut b, &mut c]).await;
                let start_invoked = if cut == "after_start" { a.start() } else { false };
                let completion_invoked = match method {
                    "no_request" => a.complete(OutboundCompletion::NoRequest).await,
                    "success" => a.complete(OutboundCompletion::Success).await,
                    _ => {
                        a.remove();
                        true
                    }
                };
                b = Held::new(handle.acquire(metadata(101, w[1])));
                let after_cut = sample(&queue, [&mut a, &mut b, &mut c]).await;
                tokio::time::advance(first_window + EPSILON).await;
                let after_first_window = sample(&queue, [&mut a, &mut b, &mut c]).await;
                if !remaining.is_zero() {
                    tokio::time::advance(remaining).await;
                }
                let after_window = sample(&queue, [&mut a, &mut b, &mut c]).await;
                json!({"baseline":baseline,"start_invoked":start_invoked,"completion_invoked":completion_invoked,"after_cut":after_cut,"after_first_window":after_first_window,"after_window":after_window})
            } else {
                unsupported("unknown cut")
            }
        }
        "lane_exclusive" => {
            let lane = handle.serial_lane();
            a = Held::new(lane.acquire(metadata(101, w[0])));
            let first = sample(&queue, [&mut a, &mut b, &mut c]).await;
            b = Held::new(lane.acquire(metadata(202, w[1])));
            c = Held::new(handle.acquire(metadata(303, 1)));
            let queued = sample(&queue, [&mut a, &mut b, &mut c]).await;
            let start_invoked = a.start();
            let after_start = sample(&queue, [&mut a, &mut b, &mut c]).await;
            let released = a.complete(OutboundCompletion::Success).await;
            let after_release = sample(&queue, [&mut a, &mut b, &mut c]).await;
            json!({"first":first,"queued":queued,"start_invoked":start_invoked,"after_start":after_start,"released":released,"after_release":after_release})
        }
        _ => unsupported("unknown scheduler scenario"),
    };
    handle.shutdown();
    result
}

fn result<T: std::fmt::Debug, E: std::fmt::Debug>(r: Result<T, E>) -> Value {
    match r {
        Ok(v) => json!({"ok":format!("{v:?}")}),
        Err(e) => json!({"error":format!("{e:?}")}),
    }
}
fn store_snapshot(store: &InMemoryOutboxStore, id: OutboxId) -> Value {
    match store.get(id) {
        Ok(Some(s)) => {
            json!({"status":format!("{:?}",s.status),"attempt":s.attempt,"claim_count":s.claim_count,"lease":s.lease.map(|l|json!({"worker":l.worker.get(),"token":l.token})),"last_failure":s.last_failure.map(|f|format!("{f:?}"))})
        }
        Ok(None) => json!({"absent":true}),
        Err(e) => json!({"error":format!("{e:?}")}),
    }
}
fn claims(c: &[ClaimedOutboxRequest]) -> Value {
    json!(c.iter().map(|r|json!({"id":r.id.get(),"attempt":r.attempt,"claim_count":r.claim_count,"worker":r.lease.worker.get(),"token":r.lease.token})).collect::<Vec<_>>())
}

async fn outbox(input: &Value) -> Value {
    let Some(max_attempts) = number(input, "max_attempts", 2).and_then(NonZeroU32::new) else {
        return unsupported("max_attempts must be nonzero");
    };
    let store = InMemoryOutboxStore::new();
    let now = SystemTime::now();
    let old = now - Duration::from_secs(600);
    let mut output = json!({});
    let req = NewOutboxRequest::new("synthetic-key", vec![42], metadata(101, 1))
        .with_available_at(old - Duration::from_secs(1))
        .with_max_attempts(max_attempts);
    let enqueue = store.enqueue(req.clone()).await;
    output["enqueue"] = result(enqueue.as_ref());
    let id = match enqueue {
        Ok(OutboxEnqueueResult::Inserted(id) | OutboxEnqueueResult::Existing(id)) => id,
        Err(_) => return output,
    };
    output["duplicate_enqueue"] = result(store.enqueue(req).await);
    let max = NonZeroUsize::new(1).unwrap();
    let first =
        match store.claim_due(OutboxWorkerId::new(1), old, Duration::from_secs(1), max).await {
            Ok(c) => c,
            Err(e) => {
                output["first_claim"] = json!({"error":format!("{e:?}")});
                return output;
            }
        };
    output["first_claim"] = claims(&first);
    output["first_snapshot"] = store_snapshot(&store, id);
    let Some(stale) = first.first().map(|r| r.lease) else { return output };
    output["expired_begin"] = result(store.begin_attempt(id, stale).await);
    let second =
        match store.claim_due(OutboxWorkerId::new(2), now, Duration::from_secs(120), max).await {
            Ok(c) => c,
            Err(e) => {
                output["second_claim"] = json!({"error":format!("{e:?}")});
                return output;
            }
        };
    output["second_claim"] = claims(&second);
    output["second_snapshot"] = store_snapshot(&store, id);
    let Some(current) = second.first().map(|r| r.lease) else { return output };
    output["stale_begin"] = result(store.begin_attempt(id, stale).await);
    output["stale_complete"] = result(store.complete(id, stale, now).await);
    output["stale_fail"] =
        result(store.fail(id, stale, OutboxFailure::new(OutboxFailureKind::Permanent)).await);
    output["after_stale"] = store_snapshot(&store, id);
    let renewed = store.renew_lease(id, current, now + Duration::from_secs(240)).await;
    output["renewed"] = match renewed {
        Ok(l) => {
            json!({"worker":l.worker.get(),"token":l.token,"until_extended":l.until>current.until})
        }
        Err(e) => json!({"error":format!("{e:?}")}),
    };
    output["begin_using_pre_renew_snapshot"] = result(store.begin_attempt(id, current).await);
    output["after_begin"] = store_snapshot(&store, id);
    output["terminal"] = result(store.complete(id, current, now).await);
    output["terminal_snapshot"] = store_snapshot(&store, id);
    output["post_terminal_claim"] = match store
        .claim_due(
            OutboxWorkerId::new(3),
            now + Duration::from_secs(300),
            Duration::from_secs(120),
            max,
        )
        .await
    {
        Ok(c) => claims(&c),
        Err(e) => json!({"error":format!("{e:?}")}),
    };
    output["terminal_again"] = result(store.complete(id, current, now).await);
    output["final_snapshot"] = store_snapshot(&store, id);
    output
}

#[test]
fn cleanroom_outbound_runtime_matrix() {
    let mut count = 0;
    for line in include_str!("fixtures/cleanroom/outbound.jsonl").lines() {
        let row: Value = serde_json::from_str(line).unwrap();
        let id = row["case_id"].as_str().unwrap();
        let input = &row["input"];
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .start_paused(true)
            .build()
            .unwrap();
        let obs = runtime.block_on(async {
            match input["scenario"].as_str() {
                Some("expiry_fence") => outbox(input).await,
                Some("scope_progress" | "cancel_refund" | "lane_exclusive") => {
                    scheduler(input).await
                }
                _ => panic!("{id}: unknown scenario"),
            }
        });
        assert!(obs.get("unsupported").is_none() && obs.get("error").is_none(), "{id}: {obs}");
        let state =
            |phase: &str, n: usize| obs[phase]["jobs"][n]["state"].as_str().unwrap_or("missing");
        let flag = |name| obs[name].as_bool() == Some(true);
        let c = input["capacity"].as_u64().unwrap_or(1);
        let g = input["global_window_secs"].as_u64().unwrap_or(10);
        let h = input["chat_window_secs"].as_u64().unwrap_or(10);
        match input["scenario"].as_str().unwrap() {
            "scope_progress" => {
                assert_eq!(state("baseline", 0), "granted", "{id}");
                assert!(flag("baseline_completion"), "{id}");
                assert_eq!(state("concurrent", 1), "pending", "{id}: same-chat budget");
                assert_eq!(state("concurrent", 2), "granted", "{id}: independent chat progress");
                let a = input["weights"][0].as_u64().unwrap();
                let b = input["weights"][1].as_u64().unwrap();
                if g < h {
                    assert_eq!(
                        state("after_first_window", 1),
                        "pending",
                        "{id}: chat deadline still applies"
                    );
                } else if h < g && a + b <= c {
                    assert_eq!(
                        state("after_first_window", 1),
                        "granted",
                        "{id}: eligible ahead of global expiry"
                    );
                }
                assert_eq!(state("after_window", 1), "granted", "{id}: progress after windows");
            }
            "cancel_refund" => {
                let cut = input["cut"].as_str().unwrap();
                let method = input["completion"].as_str().unwrap();
                if cut == "before_grant" {
                    assert_eq!(state("before_cut", 1), "pending", "{id}");
                    assert!(flag("blocker_completion"), "{id}");
                    assert_eq!(state("after_cut", 2), "pending", "{id}");
                    if h > g {
                        assert_eq!(state("after_first_window", 2), "pending", "{id}");
                    }
                    assert_eq!(state("after_window", 2), "granted", "{id}: cancelled ghost");
                } else {
                    assert_eq!(state("baseline", 0), "granted", "{id}");
                    assert!(flag("completion_invoked"), "{id}");
                    if cut == "after_start" {
                        assert!(flag("start_invoked"), "{id}");
                    }
                    if method == "no_request" {
                        assert_eq!(
                            state("after_cut", 1),
                            "granted",
                            "{id}: explicit NoRequest refund"
                        );
                    } else {
                        assert_eq!(
                            state("after_cut", 1),
                            "pending",
                            "{id}: conservative accounting"
                        );
                        if h > g {
                            assert_eq!(state("after_first_window", 1), "pending", "{id}");
                        }
                    }
                    assert_eq!(
                        state("after_window", 1),
                        "granted",
                        "{id}: progress after cancellation"
                    );
                }
            }
            "lane_exclusive" => {
                assert_eq!(state("first", 0), "granted", "{id}");
                assert_eq!(state("queued", 1), "pending", "{id}: one serial owner");
                assert_eq!(state("queued", 2), "granted", "{id}: independent lane");
                assert_eq!(
                    state("after_start", 1),
                    "pending",
                    "{id}: serial ownership through start"
                );
                assert!(flag("released"), "{id}");
                assert_eq!(state("after_release", 1), "granted", "{id}");
            }
            "expiry_fence" => {
                let first = obs["first_claim"].as_array().unwrap();
                let second = obs["second_claim"].as_array().unwrap();
                assert_eq!((first.len(), second.len()), (1, 1), "{id}");
                assert_eq!(first[0]["id"], second[0]["id"], "{id}");
                assert_ne!(first[0]["token"], second[0]["token"], "{id}");
                assert_ne!(first[0]["worker"], second[0]["worker"], "{id}");
                assert_eq!(
                    obs["second_snapshot"], obs["after_stale"],
                    "{id}: stale operation changed state"
                );
                // Rejected mutations must report refusal, not just leave the
                // snapshot unchanged. Success is an observable contract.
                for action in [
                    "expired_begin",
                    "stale_begin",
                    "stale_complete",
                    "stale_fail",
                    "terminal_again",
                ] {
                    assert!(
                        obs[action]["error"]
                            .as_str()
                            .is_some_and(|e| e.starts_with("LeaseMismatch")),
                        "{id}: {action} must reject the obsolete token: {}",
                        obs[action]
                    );
                }
                assert_eq!(obs["after_begin"]["attempt"], 1, "{id}");
                assert!(obs["begin_using_pre_renew_snapshot"].get("ok").is_some(), "{id}");
                assert!(obs["terminal"].get("ok").is_some(), "{id}");
                assert_eq!(obs["terminal_snapshot"]["status"], "Completed", "{id}");
                assert_eq!(obs["renewed"]["token"], second[0]["token"], "{id}");
                assert_eq!(obs["renewed"]["worker"], second[0]["worker"], "{id}");
                assert_eq!(obs["renewed"]["until_extended"], true, "{id}");
                assert_eq!(obs["post_terminal_claim"], json!([]), "{id}");
                assert_eq!(obs["terminal_snapshot"], obs["final_snapshot"], "{id}");
            }
            other => panic!("{id}: {other}"),
        }
        count += 1;
    }
    assert_eq!(count, 488);
}
