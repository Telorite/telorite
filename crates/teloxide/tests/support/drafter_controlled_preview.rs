//! Controlled public preview/refresh cuts from the independent DMK corpus.
//! The queue actually grants/completes permits and callback gates are owned
//! futures. Terminal/mixed/specialized IDs are not executed by this adapter.

use super::*;
use futures::FutureExt;
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    future::Future,
    panic::AssertUnwindSafe,
    pin::Pin,
    sync::{
        atomic::{AtomicUsize, Ordering},
        mpsc as wall_mpsc,
    },
};
use telorite::drafter::{
    DraftFlushError, DrafterErrorMetricsSnapshot, DrafterMetricsCollector, DrafterOutboundLimiter,
    DrafterRequestContext, DrafterRequestError, ReplacePreview,
};
use teloxide_core::{
    errors::{ApiError, RequestError},
    outbound::{
        AgingPolicy, OutboundCompletion, OutboundEvent, OutboundEventKind, OutboundLimits,
        OutboundQueue, OutboundSettings,
    },
    types::Seconds,
};
use tokio::sync::{mpsc, oneshot};

#[path = "outbound_completion_journal.rs"]
mod outbound_completion_journal;
use outbound_completion_journal::{completions, CompletionObserver};

const POLLS: usize = 256;
const WALL_WAIT: Duration = Duration::from_secs(2);

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Caps {
    cleanup: bool,
    expires: bool,
    scheduler: bool,
    skip: Skip,
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Skip {
    Never,
    Pre,
    Post,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    coalesce_ms: u64,
    min_interval_ms: u64,
    mode: String,
    refresh_ms: u64,
    request_timeout_ms: u64,
    retry_after_ms: u64,
    retry_budget: u32,
}

#[derive(Debug, Deserialize)]
struct Trace {
    schema: String,
    trace_id: String,
    adapter: String,
    caps: Caps,
    config: Config,
    end_mode: String,
    steps: Vec<Step>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Step {
    cut: String,
    actions: Vec<Action>,
    expected: serde_json::Map<String, Value>,
    notes: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Action {
    Push { payload: String },
    BeginFlush { caller: u64 },
    WaitGrantEntry { op: String },
    WaitFlushAdmission { caller: u64, revision_from_push: String, segment_from: String },
    ReleaseGrant { result: GrantReply, error: Option<String> },
    WaitGrantRefusal { op: String, error: String },
    WaitBackendEntry { op: String, payload: String },
    ReleaseBackend { result: BackendReply },
    WaitPermitCompletion { op: String },
    WaitErrorObserver { op: String, disposition: String },
    PollResult { caller: u64, mode: Option<String> },
    AdvanceMs { ms: u64, purpose: String },
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
enum GrantReply {
    Granted,
    Refused,
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
enum BackendReply {
    Confirmed,
    Rejected,
    Ambiguous,
    RetryAfter,
}

struct GrantGate {
    priority: DrafterPriority,
    reply: oneshot::Sender<GrantReply>,
}

#[derive(Clone)]
struct ControlledLimiter {
    base: DrafterOutboundLimiter,
    entries: mpsc::UnboundedSender<GrantGate>,
    refused: mpsc::UnboundedSender<DrafterAcquireError>,
}

impl DrafterRateLimiter for ControlledLimiter {
    async fn acquire(
        &self,
        key: DrafterRateLimitKey,
        priority: DrafterPriority,
        class: DrafterRequestClass,
    ) -> Result<DrafterPermit, DrafterAcquireError> {
        let (reply, gate) = oneshot::channel();
        if self.entries.send(GrantGate { priority, reply }).is_err() {
            return Err(DrafterAcquireError::Closed);
        }
        match gate.await {
            Ok(GrantReply::Granted) => self.base.acquire(key, priority, class).await,
            Ok(GrantReply::Refused) => {
                let error = DrafterAcquireError::QueueFull;
                self.refused.send(error).expect("live refusal witness receiver");
                Err(error)
            }
            Err(_) => Err(DrafterAcquireError::Closed),
        }
    }

    fn penalize(&self, scope: DrafterRateLimitScope, delay: Duration) {
        self.base.penalize(scope, delay);
    }

    fn uses_request_scheduler(&self) -> bool {
        true
    }

    fn completion_handles_retry_after(&self) -> bool {
        self.base.completion_handles_retry_after()
    }

    fn request_context(
        &self,
        permit: DrafterPermit,
        key: DrafterRateLimitKey,
        priority: DrafterPriority,
    ) -> Result<DrafterRequestContext, DrafterPermit> {
        self.base.request_context(permit, key, priority)
    }
}

struct BackendGate {
    payload: String,
    reply: oneshot::Sender<BackendReply>,
}

struct ControlledBackend {
    inner: JournalBackend,
    caps: Caps,
    entries: mpsc::UnboundedSender<BackendGate>,
    context: Option<DrafterRequestContext>,
    matching_payload: Option<String>,
    matching_checks: Arc<AtomicUsize>,
}

impl DrafterBackend for ControlledBackend {
    type Preview = String;
    type Final = String;
    type SegmentOutput = String;
    type Output = String;
    type Error = DrafterRequestError;

    fn capabilities(&self) -> DrafterCapabilities {
        DrafterCapabilities {
            mode: DrafterMode::EditInPlace,
            expires_without_refresh: self.caps.expires,
            supports_draft_thinking: false,
            supports_rich_preview: false,
        }
    }

    fn supports_request_scheduler(&self) -> bool {
        self.caps.scheduler
    }

    fn cleanup_after_delivery_possible(&self) -> bool {
        // Declared capability retained; terminal routes outside preview adapter.
        self.caps.cleanup
    }

    fn may_skip_preview(&self) -> bool {
        !matches!(self.caps.skip, Skip::Never)
    }

    fn preview_is_noop(&self, payload: &String) -> bool {
        if self.matching_payload.as_ref() != Some(payload) {
            return false;
        }
        let count = self.matching_checks.fetch_add(1, Ordering::SeqCst);
        // Never allow an erroneous local loop to block the single-threaded
        // paused runtime indefinitely. Driver checks the guard separately.
        count < 8
            && match self.caps.skip {
                Skip::Never => false,
                Skip::Pre => true,
                Skip::Post => count % 2 == 1,
            }
    }

    fn preview_message_id(&self) -> Option<MessageId> {
        self.matching_payload.is_some().then_some(MessageId(17))
    }

    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        self.context = context;
    }

    fn first_request_class(&self, _: DrafterOperation) -> DrafterRequestClass {
        DrafterRequestClass::Send
    }

    async fn update(&mut self, payload: String) -> Result<PreviewAck, Self::Error> {
        self.inner.record(JournalKind::PreviewHang, Some(payload.clone()));
        let requests = self.entries.clone();
        let actual_payload = payload.clone();
        let request = move || async move {
            let (reply, gate) = oneshot::channel();
            requests
                .send(BackendGate { payload: actual_payload, reply })
                .unwrap_or_else(|_| panic!("actual backend callback observer closed"));
            match gate.await.expect("controlled backend release") {
                BackendReply::Confirmed => Ok(()),
                BackendReply::Rejected => Err(RequestError::Api(ApiError::ChatNotFound)),
                BackendReply::Ambiguous => {
                    Err(RequestError::Api(ApiError::Unknown("synthetic ambiguous".to_owned())))
                }
                BackendReply::RetryAfter => Err(RequestError::RetryAfter(Seconds::from_seconds(1))),
            }
        };
        let result = if let Some(mut context) = self.context.take() {
            assert!(self.caps.scheduler, "legacy operation unexpectedly got typed context");
            context.execute(DrafterRequestClass::Send, request).await
        } else {
            assert!(
                !self.caps.scheduler,
                "scheduler-aware operation unexpectedly lacks typed context"
            );
            request().await.map_err(DrafterRequestError::Inner)
        };
        result?;
        self.matching_payload = Some(payload);
        Ok(PreviewAck)
    }

    async fn commit_segment(&mut self, _: &String) -> Result<String, Self::Error> {
        panic!("terminal action unsupported by preview controlled adapter")
    }

    async fn finish(&mut self, _: &String) -> Result<String, Self::Error> {
        panic!("terminal action unsupported by preview controlled adapter")
    }

    async fn abort(&mut self) -> Result<(), Self::Error> {
        // Explicit teardown only, outside model observations.
        Ok(())
    }

    fn is_request_timeout(&self, error: &Self::Error) -> bool {
        matches!(error, DrafterRequestError::Timeout)
    }

    fn classify_error(&self, _: DrafterOperation, error: &Self::Error) -> DrafterErrorDisposition {
        match error {
            DrafterRequestError::Inner(RequestError::RetryAfter(_)) => DrafterErrorDisposition {
                class: DrafterErrorClass::RetryAfter {
                    delay: Duration::from_secs(1),
                    scope: DrafterRateLimitScope::Global,
                },
                delivery: DeliveryCertainty::Rejected,
            },
            DrafterRequestError::Inner(RequestError::Api(ApiError::ChatNotFound)) => {
                DrafterErrorDisposition {
                    class: DrafterErrorClass::Permanent,
                    delivery: DeliveryCertainty::Rejected,
                }
            }
            DrafterRequestError::Inner(RequestError::Api(ApiError::Unknown(_))) => {
                DrafterErrorDisposition {
                    class: DrafterErrorClass::Ambiguous,
                    delivery: DeliveryCertainty::Unknown,
                }
            }
            other => panic!("unexpected local backend outcome: {other:?}"),
        }
    }
}

#[derive(Default)]
struct ControlledObserver {
    existing: RecordingObserver,
    metrics: DrafterMetricsCollector,
    flush_admission: Notify,
}

impl DrafterObserver for ControlledObserver {
    fn record(&self, event: DrafterEvent) {
        self.existing.record(event);
        self.metrics.record(event);
        if event.kind == DrafterEventKind::FlushStart {
            self.flush_admission.notify_one();
        }
    }

    fn record_error(&self, error: DrafterErrorEvent) {
        self.existing.record_error(error);
        self.metrics.record_error(error);
    }
}

fn metrics_delta(
    current: DrafterErrorMetricsSnapshot,
    prev: DrafterErrorMetricsSnapshot,
) -> [u64; 8] {
    [
        current.retry_after_errors - prev.retry_after_errors,
        current.transient_errors - prev.transient_errors,
        current.invalid_payload_errors - prev.invalid_payload_errors,
        current.permanent_errors - prev.permanent_errors,
        current.ambiguous_errors - prev.ambiguous_errors,
        current.not_attempted_errors - prev.not_attempted_errors,
        current.rejected_errors - prev.rejected_errors,
        current.unknown_delivery_errors - prev.unknown_delivery_errors,
    ]
}

fn normalize_error(event: &DrafterErrorEvent) -> (&'static str, &'static str) {
    assert!(matches!(
        event.event.operation,
        Some(
            DrafterOperation::Preview
                | DrafterOperation::PreviewFirstSend
                | DrafterOperation::PreviewEdit
                | DrafterOperation::Refresh
        )
    ));
    if event.event.kind == DrafterEventKind::PreviewTimeout {
        assert_eq!(event.disposition.delivery, DeliveryCertainty::Unknown);
        return ("backend_timeout", "uncertain");
    }
    match (event.disposition.class, event.disposition.delivery) {
        (DrafterErrorClass::RetryAfter { .. }, DeliveryCertainty::Rejected) => {
            ("retry_after", "retry_safe")
        }
        (DrafterErrorClass::Permanent, DeliveryCertainty::Rejected) => {
            ("definite_rejection", "rejected")
        }
        (DrafterErrorClass::Ambiguous, DeliveryCertainty::Unknown) => {
            ("backend_ambiguous", "uncertain")
        }
        (_, DeliveryCertainty::NotAttempted) => ("scheduler_refused", "not_attempted"),
        other => panic!("unsupported actual classified preview outcome: {other:?}"),
    }
}

fn project_errors(
    errors: &[DrafterErrorEvent],
    actual_metrics: [u64; 8],
) -> (Vec<Value>, Vec<Value>) {
    let mut counted = [0; 8];
    let mut entries = Vec::new();
    let mut groups: BTreeMap<(&str, &str), u64> = BTreeMap::new();
    for error in errors {
        counted[match error.disposition.class {
            DrafterErrorClass::RetryAfter { .. } => 0,
            DrafterErrorClass::Transient { .. } => 1,
            DrafterErrorClass::InvalidPayload => 2,
            DrafterErrorClass::Permanent => 3,
            DrafterErrorClass::Ambiguous => 4,
        }] += 1;
        counted[match error.disposition.delivery {
            DeliveryCertainty::NotAttempted => 5,
            DeliveryCertainty::Rejected => 6,
            DeliveryCertainty::Unknown => 7,
        }] += 1;
        let (disposition, certainty) = normalize_error(error);
        entries.push(
            json!({"op":"preview","kind":"error","disposition":disposition,"certainty":certainty}),
        );
        *groups.entry((disposition, certainty)).or_default() += 1;
    }
    // Per-op metric projection is only admitted when the actual collector's
    // independent aggregate deltas agree with every classified observation.
    assert_eq!(
        actual_metrics, counted,
        "actual error metrics differ from classified observer deltas"
    );
    let metrics = groups
        .into_iter()
        .map(|((disposition, certainty), count)| {
            json!({
                "op":"preview","disposition":disposition,"certainty":certainty,"count":count
            })
        })
        .collect();
    (entries, metrics)
}

type Owner = Drafter<ReplacePreview<String>, ControlledBackend, ControlledLimiter>;
type FlushFuture = Pin<Box<dyn Future<Output = Result<DraftRevision, DraftFlushError>>>>;

enum FlushState {
    Pending(FlushFuture),
    Ready(Result<DraftRevision, DraftFlushError>),
}

struct Caller {
    target: DraftRevision,
    target_payload: Option<String>,
    begin_event_cursor: usize,
    state: FlushState,
    observed_gate: bool,
}

async fn poll_caller(caller: &mut Caller) {
    if let FlushState::Pending(future) = &mut caller.state {
        if let std::task::Poll::Ready(result) = futures::poll!(future.as_mut()) {
            caller.state = FlushState::Ready(result);
        }
    }
}

/// Wait for real worker admission (FlushStart), not just command enqueue
/// or presence of an unrelated held limiter gate. A wall watchdog bounds
/// a broken observer without advancing the paused Tokio clock. The
/// watchdog is never the successful synchronization signal.
async fn wait_actual_flush_admission(observer: &ControlledObserver, caller: &Caller) {
    let origin = tokio::time::Instant::now();
    let (watchdog, mut expired) = oneshot::channel::<()>();
    let (cancel, done) = wall_mpsc::channel::<()>();
    let guard = std::thread::spawn(move || {
        if matches!(done.recv_timeout(WALL_WAIT), Err(wall_mpsc::RecvTimeoutError::Timeout)) {
            let _ = watchdog.send(());
        }
    });
    let event = loop {
        let notified = observer.flush_admission.notified();
        tokio::pin!(notified);
        let events = clone_events(&observer.existing);
        let spawn =
            events.iter().find(|e| e.kind == DrafterEventKind::Spawn).expect("actual Spawn event");
        let matches = events[caller.begin_event_cursor..]
            .iter()
            .filter(|event| {
                event.kind == DrafterEventKind::FlushStart
                    && event.revision == Some(caller.target)
                    && event.segment == spawn.segment
                    && event.instance_id == spawn.instance_id
            })
            .collect::<Vec<_>>();
        assert!(matches.len() <= 1, "ambiguous worker admission witness");
        if let Some(event) = matches.first() {
            break **event;
        }
        tokio::select! {
            biased;
            _ = &mut notified => {},
            _ = &mut expired => panic!("no actual FlushStart for captured revision before wall watchdog"),
        }
    };
    let _ = cancel.send(());
    guard.join().expect("wall watchdog consumer");
    assert_eq!(event.revision, Some(caller.target));
    assert_eq!(tokio::time::Instant::now(), origin, "admission wait advanced virtual clock");
}

async fn recv_control<T>(rx: &mut mpsc::UnboundedReceiver<T>, label: &str) -> Option<T> {
    for _ in 0..POLLS {
        match rx.try_recv() {
            Ok(value) => return Some(value),
            Err(mpsc::error::TryRecvError::Disconnected) => {
                panic!("actual controlled {label} channel closed")
            }
            Err(mpsc::error::TryRecvError::Empty) => tokio::task::yield_now().await,
        }
    }
    None
}

// Diagnostics only after a trace has already diverged. Do not advance time,
// fabricate a classified error, or emit a success marker on this path.
async fn actual_caller_status(callers: &mut BTreeMap<u64, Caller>) -> Vec<String> {
    let mut statuses = Vec::new();
    for (id, caller) in callers {
        poll_caller(caller).await;
        let result = match &caller.state {
            FlushState::Pending(_) => "Pending".to_owned(),
            FlushState::Ready(result) => format!("{result:?}"),
        };
        statuses.push(format!("{id}: target={:?}, {result}", caller.target));
    }
    statuses
}

fn read_until_granted(events: &wall_mpsc::Receiver<OutboundEvent>) {
    let deadline = std::time::Instant::now() + WALL_WAIT;
    let mut enqueued = false;
    loop {
        let event = events
            .recv_timeout(deadline.saturating_duration_since(std::time::Instant::now()))
            .expect("actual queue grant observer");
        match event.kind {
            OutboundEventKind::Enqueued => {
                assert!(!enqueued, "duplicate actual enqueue");
                enqueued = true;
            }
            OutboundEventKind::Granted => {
                assert!(enqueued, "actual grant without enqueue");
                return;
            }
            other => panic!("unexpected queue event before grant: {other:?}"),
        }
    }
}

async fn read_completion(
    queue: &OutboundQueue,
    events: &wall_mpsc::Receiver<OutboundEvent>,
) -> OutboundCompletion {
    // Let the real worker and queue finish processing a released callback.
    // Once actual in-flight ownership reaches zero, the observer's real
    // thread can drain without any further Tokio progress.
    let mut saw_zero = false;
    for _ in 0..POLLS {
        let state = queue.handle().snapshot().await.expect("actual queue snapshot");
        if state.in_flight == 0 {
            saw_zero = true;
            break;
        }
        tokio::task::yield_now().await;
    }
    assert!(saw_zero, "actual permit remained in flight at completion cut");
    let deadline = std::time::Instant::now() + WALL_WAIT;
    loop {
        let event = events
            .recv_timeout(deadline.saturating_duration_since(std::time::Instant::now()))
            .expect("actual queue completion observer");
        match event.kind {
            OutboundEventKind::Started => {}
            OutboundEventKind::Completed { outcome } => return outcome,
            other => panic!("unexpected queue event before completion: {other:?}"),
        }
    }
}

#[derive(Default)]
struct CutJournal {
    calls: Vec<Value>,
    grant_refusal: Vec<Value>,
    granted: usize,
    completions: Vec<OutboundCompletion>,
    outcome: Option<Value>,
}

fn completion_label(completion: &OutboundCompletion, timeout: bool) -> &'static str {
    match completion {
        OutboundCompletion::Success => "Succeeded",
        OutboundCompletion::RetryAfter { .. } => "ChargedNonRefund",
        OutboundCompletion::Failed if timeout => "ChargedNonRefund",
        OutboundCompletion::CancelledAfterGrant if timeout => "ChargedNonRefund",
        OutboundCompletion::Failed => "Failed",
        OutboundCompletion::CancelledAfterGrant => "CancelledAfterGrant",
        OutboundCompletion::NoRequest => "NoRequest",
        _ => panic!("unsupported completion: {completion:?}"),
    }
}

async fn execute_trace(row: &Trace) -> Vec<Value> {
    assert!(matches!(
        row.schema.as_str(),
        "drafter-controlled-mock-v1"
            | "drafter-controlled-preview-v2"
            | "drafter-controlled-preview-v3"
    ));
    assert_eq!(row.adapter, "generic_controlled");
    assert_eq!(row.config.mode, "edit");
    assert_eq!(row.config.retry_after_ms, 1000);
    assert!(!row.steps.is_empty() && row.steps.len() <= 64);
    assert_eq!(row.end_mode, "bounded_prefix_teardown_outside_observation");
    let queue = OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 32,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap();
    let (observer_sender, queue_events) = wall_mpsc::channel();
    queue.handle().set_observer(Arc::new(CompletionObserver(observer_sender)));
    assert!(queue.handle().snapshot().await.is_some());

    let (grant_tx, mut grants) = mpsc::unbounded_channel();
    let (refused_tx, mut refusals) = mpsc::unbounded_channel();
    let (backend_tx, mut backend_entries) = mpsc::unbounded_channel();
    let journal = Arc::new(Mutex::new(Vec::new()));
    let previews = Arc::new(Mutex::new(Vec::new()));
    let observer = Arc::new(ControlledObserver::default());
    let matching_checks = Arc::new(AtomicUsize::new(0));
    let (owner, sink) = Drafter::snapshots_with_observer(
        ControlledBackend {
            inner: JournalBackend::new(journal.clone(), previews),
            caps: row.caps.clone(),
            entries: backend_tx,
            context: None,
            matching_payload: None,
            matching_checks: matching_checks.clone(),
        },
        ControlledLimiter {
            base: DrafterOutboundLimiter::new(queue.clone()),
            entries: grant_tx,
            refused: refused_tx,
        },
        DraftConfig {
            coalesce_window: Duration::from_millis(row.config.coalesce_ms),
            min_update_interval: Duration::from_millis(row.config.min_interval_ms),
            refresh_interval: Duration::from_millis(row.config.refresh_ms),
            request_timeout: Duration::from_millis(row.config.request_timeout_ms),
            max_consecutive_preview_failures: Some(row.config.retry_budget + 1),
            retry_initial: Duration::from_millis(row.config.retry_after_ms),
            retry_max: Duration::from_millis(row.config.retry_after_ms),
            ..DraftConfig::default()
        },
        observer.clone(),
    )
    .unwrap();
    // Read-only public flush methods may share an Arc; terminal methods
    // requiring mutable/consuming ownership are consciously excluded here.
    let owner: Arc<Owner> = Arc::new(owner);
    let mut callers = BTreeMap::new();
    let mut desired_revision = DraftRevision::default();
    let mut desired_payload = None;
    let mut pending_grant: Option<GrantGate> = None;
    let mut pending_backend: Option<BackendGate> = None;
    let mut actual_in_flight = false;
    let mut journal_cursor = 0;
    let mut errors_cursor = 0;
    let mut metrics_cursor = DrafterErrorMetricsSnapshot::default();
    let mut cut_journal = CutJournal::default();
    let mut collected = Vec::new();
    let mut result_only_barrier = false;

    for (index, step) in row.steps.iter().enumerate() {
        let id = &row.trace_id;
        assert!(!step.actions.is_empty() && step.actions.len() <= 4);
        let mut admission_projection = Vec::new();
        for action in &step.actions {
            match action {
                Action::Push { payload } => {
                    assert!(matches!(payload.as_str(), "A" | "B"), "synthetic payload only");
                    desired_revision = sink.update(payload.clone()).unwrap();
                    desired_payload = Some(payload.clone());
                    matching_checks.store(0, Ordering::SeqCst);
                }
                Action::BeginFlush { caller } => {
                    let owner = owner.clone();
                    let future = Box::pin(async move { owner.flush().await });
                    let mut state = Caller {
                        target: desired_revision,
                        target_payload: desired_payload.clone(),
                        begin_event_cursor: clone_events(&observer.existing).len(),
                        state: FlushState::Pending(future),
                        observed_gate: false,
                    };
                    poll_caller(&mut state).await;
                    assert!(callers.insert(*caller, state).is_none(), "duplicate flush caller");
                }
                Action::WaitGrantEntry { op } => {
                    assert_eq!(op, "preview");
                    assert!(pending_grant.is_none());
                    let Some(gate) = recv_control(&mut grants, "grant").await else {
                        let statuses = actual_caller_status(&mut callers).await;
                        panic!(
                            "{id} cut {index} {}: actual controlled grant entry absent at bounded \
                             cut (no virtual time advanced); callers={statuses:?}",
                            step.cut
                        );
                    };
                    assert!(matches!(
                        gate.priority,
                        DrafterPriority::ChangedPreview | DrafterPriority::RefreshPreview
                    ));
                    for caller in callers.values_mut() {
                        if matches!(caller.state, FlushState::Pending(_)) {
                            caller.observed_gate = true;
                        }
                    }
                    pending_grant = Some(gate);
                }
                Action::WaitFlushAdmission { caller, revision_from_push, segment_from } => {
                    let state = callers.get(caller).expect("actual flush caller");
                    assert!(matches!(state.state, FlushState::Pending(_)));
                    assert!(pending_grant.is_some() && !actual_in_flight);
                    assert_eq!(state.target_payload.as_deref(), Some(revision_from_push.as_str()));
                    assert_eq!(segment_from, "spawn");
                    // Each witness must identify exactly one actual caller's
                    // captured revision in this modeled segment.
                    assert_eq!(
                        callers.values().filter(|other| other.target == state.target).count(),
                        1,
                        "same-revision caller witness would be ambiguous"
                    );
                    wait_actual_flush_admission(&observer, state).await;
                    admission_projection.push(json!({
                        "caller": caller,
                        "revision_from_push": state.target_payload,
                        "segment_from": "spawn"
                    }));
                }
                Action::ReleaseGrant { result, error } => {
                    assert!(matches!(
                        (result, error.as_deref()),
                        (GrantReply::Granted, None) | (GrantReply::Refused, Some("QueueFull"))
                    ));
                    let gate = pending_grant.take().expect("actual pending grant gate");
                    gate.reply.send(*result).expect("live controlled grant future");
                }
                Action::WaitGrantRefusal { op, error: expected_error } => {
                    assert_eq!(op, "preview");
                    assert_eq!(expected_error, "QueueFull");
                    assert!(pending_grant.is_none() && !actual_in_flight);
                    let error = recv_control(&mut refusals, "limiter refusal")
                        .await
                        .expect("actual limiter refusal branch executed");
                    assert_eq!(error, DrafterAcquireError::QueueFull);
                    cut_journal.grant_refusal.push(json!({"op":"preview","error":"QueueFull"}));
                }
                Action::WaitBackendEntry { op, payload } => {
                    assert_eq!(op, "preview");
                    assert!(pending_backend.is_none() && !actual_in_flight);
                    let Some(gate) = recv_control(&mut backend_entries, "backend callback").await
                    else {
                        let statuses = actual_caller_status(&mut callers).await;
                        panic!(
                            "{id} cut {index} {}: actual controlled backend callback absent at \
                             bounded cut (no virtual time advanced); callers={statuses:?}",
                            step.cut
                        );
                    };
                    // Match actual method entry to actual callback payload,
                    // not the fixture's requested/predicted payload.
                    let entries = journal.lock().unwrap();
                    assert_eq!(
                        entries.len(),
                        journal_cursor + 1,
                        "actual method/callback cardinality"
                    );
                    assert_eq!(
                        entries[journal_cursor].payload.as_deref(),
                        Some(gate.payload.as_str())
                    );
                    journal_cursor += 1;
                    drop(entries);
                    read_until_granted(&queue_events);
                    actual_in_flight = true;
                    cut_journal.granted += 1;
                    cut_journal.calls.push(json!({"op":"preview","payload":gate.payload}));
                    // The expected action payload is diagnosed through the
                    // independent checkpoint comparison, never forced into a call.
                    assert!(
                        matches!(payload.as_str(), "A" | "B"),
                        "synthetic expected payload only"
                    );
                    pending_backend = Some(gate);
                }
                Action::ReleaseBackend { result } => {
                    let gate = pending_backend.take().expect("actual started backend gate");
                    gate.reply.send(*result).expect("live controlled backend future");
                }
                Action::WaitPermitCompletion { op } => {
                    assert_eq!(op, "preview");
                    assert!(actual_in_flight, "completion requires actual grant");
                    cut_journal.completions.push(read_completion(&queue, &queue_events).await);
                    actual_in_flight = false;
                }
                Action::WaitErrorObserver { op, disposition } => {
                    assert_eq!(op, "preview");
                    let mut seen = false;
                    for _ in 0..POLLS {
                        if observer.existing.errors.lock().unwrap().len() > errors_cursor {
                            seen = true;
                            break;
                        }
                        tokio::task::yield_now().await;
                    }
                    if !seen {
                        let statuses = actual_caller_status(&mut callers).await;
                        let actual_metrics =
                            metrics_delta(observer.metrics.error_snapshot(), metrics_cursor);
                        panic!(
                            "{id} cut {index}: no actual classified observer for {disposition}; \
                             do not infer one from typed result; callers={statuses:?}, actual \
                             error metric deltas={actual_metrics:?}"
                        );
                    }
                    if actual_in_flight {
                        cut_journal.completions.push(read_completion(&queue, &queue_events).await);
                        actual_in_flight = false;
                        // The timeout can destroy the pending callback reply.
                        pending_backend.take();
                    }
                }
                Action::PollResult { caller, mode } => {
                    let state = callers.get_mut(caller).expect("actual flush caller");
                    let nonblocking = match mode.as_deref() {
                        None => false,
                        Some("nonblocking") => true,
                        Some("rate_limiter" | "confirmed_without_releasing_grant") => false,
                        Some(other) => panic!("unsupported poll mode: {other}"),
                    };
                    for _ in 0..if nonblocking { 1 } else { POLLS } {
                        poll_caller(state).await;
                        if matches!(state.state, FlushState::Ready(_)) {
                            break;
                        }
                        if !nonblocking {
                            tokio::task::yield_now().await;
                        }
                    }
                    let outcome = match &state.state {
                        FlushState::Ready(Err(DraftFlushError::RateLimiter(
                            DrafterAcquireError::QueueFull,
                        ))) if mode.as_deref() == Some("rate_limiter") => {
                            json!({"kind":"flush_rate_limiter"})
                        }
                        FlushState::Ready(Ok(revision)) => {
                            assert!(
                                *revision >= state.target,
                                "flush result precedes actual captured revision"
                            );
                            json!({"kind":"flush_confirmed"})
                        }
                        FlushState::Ready(Err(error)) if nonblocking => {
                            assert!(matches!(
                                error,
                                DraftFlushError::PreviewDisabled
                                    | DraftFlushError::RateLimiter(_)
                                    | DraftFlushError::WorkerStopped
                            ));
                            json!({"kind":"flush_not_confirmed"})
                        }
                        FlushState::Pending(_) if nonblocking => {
                            assert!(
                                state.observed_gate,
                                "pending flush without a prior actual gate witness"
                            );
                            json!({"kind":"flush_not_confirmed"})
                        }
                        FlushState::Ready(Err(error)) => {
                            panic!("unexpected actual flush result: {error:?}")
                        }
                        FlushState::Pending(_) => {
                            panic!("actual flush result absent at bounded cut")
                        }
                    };
                    cut_journal.outcome = Some(outcome);
                }
                Action::AdvanceMs { ms, purpose } => {
                    assert!(*ms <= 10_000, "{purpose}: bounded virtual advance");
                    tokio::time::advance(Duration::from_millis(*ms)).await;
                }
            }
        }
        if step.expected.contains_key("flush_admission") {
            assert_eq!(step.expected.len(), 1);
            assert!(pending_grant.is_some() && !actual_in_flight);
            assert_eq!(
                journal.lock().unwrap().len(),
                journal_cursor,
                "{id} cut {index}: backend entry before held grant release"
            );
            let observed = json!({"flush_admission": admission_projection});
            assert_eq!(
                observed,
                Value::Object(step.expected.clone()),
                "{id} cut {index}: actual flush admission witness"
            );
            collected.push(observed);
            // Do not drain any other journal at an admission-only cut.
            continue;
        }
        assert!(admission_projection.is_empty(), "unprojected admission witness");
        if step.expected.is_empty() {
            collected.push(json!({}));
            continue;
        }
        assert!(matching_checks.load(Ordering::SeqCst) <= 8, "bounded no-op guard exhausted");
        // Public flush is a barrier for the already delivered revision. The
        // new trace explicitly projects only that result at its terminal cut.
        // Do not release an unexpected grant to make that barrier pass.
        if step.cut == "flush_confirmed_barrier" {
            assert_eq!(index + 1, row.steps.len());
            assert_eq!(step.expected.len(), 1);
            assert!(step.expected.contains_key("outcome"));
            assert!(pending_grant.is_none());
            assert!(!actual_in_flight && pending_backend.is_none());
            result_only_barrier = true;
            if let Ok(gate) = grants.try_recv() {
                eprintln!("{id}: optional actual admission at barrier: {:?}", gate.priority);
                pending_grant = Some(gate);
            }
            eprintln!(
                "{id}: barrier-only actual method count={}, prior observed={}, optional \
                 refusal={:?}, classified errors since prior cut={:?}, error metric deltas={:?}; \
                 absolute absence not projected",
                journal.lock().unwrap().len(),
                journal_cursor,
                refusals.try_recv(),
                &clone_errors(&observer.existing)[errors_cursor..],
                metrics_delta(observer.metrics.error_snapshot(), metrics_cursor)
            );
            let observed =
                json!({"outcome":cut_journal.outcome.take().expect("actual flush result")});
            assert_eq!(observed, Value::Object(step.expected.clone()), "{id} barrier outcome");
            collected.push(observed);
            continue;
        }
        assert_eq!(
            journal.lock().unwrap().len(),
            journal_cursor,
            "{id} cut {index}: unexpected backend method without observed callback gate"
        );
        assert!(
            matches!(grants.try_recv(), Err(mpsc::error::TryRecvError::Empty)),
            "{id} cut {index}: unexpected actual admission outside modeled gate"
        );
        assert!(
            matches!(refusals.try_recv(), Err(mpsc::error::TryRecvError::Empty)),
            "{id} cut {index}: unexpected actual limiter refusal outside modeled gate"
        );
        let errors = clone_errors(&observer.existing);
        let metrics_now = observer.metrics.error_snapshot();
        let new_errors = &errors[errors_cursor..];
        let timed_out = new_errors.iter().any(|e| e.event.kind == DrafterEventKind::PreviewTimeout);
        let (error_observer, error_metrics) =
            project_errors(new_errors, metrics_delta(metrics_now, metrics_cursor));
        errors_cursor = errors.len();
        metrics_cursor = metrics_now;
        let mut permit = Vec::new();
        for _ in 0..cut_journal.granted {
            permit.push(json!({"op":"preview","completion":"Granted"}));
        }
        for completion in &cut_journal.completions {
            permit
                .push(json!({"op":"preview","completion":completion_label(completion,timed_out)}));
        }
        let mut observed = json!({
            "backend_calls": cut_journal.calls,
            "permit": permit,
            "error_observer": error_observer,
            "error_metrics": error_metrics,
        });
        // Only the explicit pre-request refusal checkpoint omits backend
        // classification. Never infer a classified error from the typed
        // caller response or test double's refusal. Keep the actual evidence
        // available even if classifier fields are outside this projection.
        if !cut_journal.grant_refusal.is_empty() {
            assert_eq!(cut_journal.grant_refusal.len(), 1);
            observed
                .as_object_mut()
                .unwrap()
                .insert("grant_refusal".to_owned(), json!(cut_journal.grant_refusal));
            if !step.expected.contains_key("error_observer")
                && !step.expected.contains_key("error_metrics")
            {
                eprintln!(
                    "{id} cut {index}: actual optional classified observer={}, metrics={}",
                    observed["error_observer"], observed["error_metrics"]
                );
                observed.as_object_mut().unwrap().remove("error_observer");
                observed.as_object_mut().unwrap().remove("error_metrics");
            }
        }
        if let Some(outcome) = cut_journal.outcome.take() {
            observed.as_object_mut().unwrap().insert("outcome".to_owned(), outcome);
        }
        assert_eq!(
            observed,
            Value::Object(step.expected.clone()),
            "{id} cut {index} {}: actual controlled observation diverged; notes={:?}",
            step.cut,
            step.notes
        );
        collected.push(observed);
        cut_journal = CutJournal::default();
    }

    // Ensure the modeled prefix did not hide an unexpected admission,
    // backend entry, or actual queue completion, then stop observing before
    // teardown (whose cancellation is outside this trace).
    if result_only_barrier {
        if let Ok(gate) = grants.try_recv() {
            assert!(pending_grant.is_none());
            eprintln!("{}: optional actual late admission: {:?}", row.trace_id, gate.priority);
            pending_grant = Some(gate);
        }
        let extra_completions = completions(&queue, queue_events).await;
        eprintln!(
            "{}: final barrier actual pending gate={}, backend method count={}, previous \
             count={}, extra actual completions={extra_completions:?}; no absolute absence claim",
            row.trace_id,
            pending_grant.is_some(),
            journal.lock().unwrap().len(),
            journal_cursor
        );
    } else {
        assert_eq!(
            journal.lock().unwrap().len(),
            journal_cursor,
            "unexpected final backend method"
        );
        assert!(
            matches!(grants.try_recv(), Err(mpsc::error::TryRecvError::Empty)),
            "unexpected final admission"
        );
        assert!(
            matches!(refusals.try_recv(), Err(mpsc::error::TryRecvError::Empty)),
            "unexpected final refusal"
        );
        let extra_completions = completions(&queue, queue_events).await;
        assert!(extra_completions.is_empty(), "unobserved completion: {extra_completions:?}");
    }
    // Prefix teardown is deliberately excluded from the observed trace.
    // Drop actual owned futures, then the owner (which aborts worker),
    // rather than fabricating a terminal receipt or releasing a gate.
    drop(callers);
    drop(owner);
    let mut quiet = false;
    for _ in 0..POLLS {
        let state = queue.handle().snapshot().await.expect("teardown queue snapshot");
        if state.pending == 0 && state.in_flight == 0 {
            quiet = true;
            break;
        }
        tokio::task::yield_now().await;
    }
    assert!(quiet, "prefix teardown retained real permits");
    drop(pending_backend);
    drop(pending_grant);
    collected
}

#[tokio::test(start_paused = true)]
async fn independent_drafter_preview_refresh_controlled_classes_v3() {
    // Entire immutable generic fixture and independent subset inventory.
    // Do not filter by expected pass/fail, payload, outcome or skip profile.
    let fixture = include_str!("../fixtures/cleanroom/drafter-controlled-preview-v3.jsonl");
    let plan: Value = serde_json::from_str(include_str!(
        "../fixtures/cleanroom/drafter-controlled-preview-plan-v3.json"
    ))
    .unwrap();
    assert_eq!(plan["schema"], "drafter-preview-controlled-adapter-plan-v3");
    assert_eq!(plan["selected_count"], 24);
    let supported: BTreeSet<&str> =
        plan["selected_ids"].as_array().unwrap().iter().map(|id| id.as_str().unwrap()).collect();
    assert_eq!(supported.len(), 24);
    let selected = std::env::var("DRACT_CLASS_REPLAY").ok();
    let mut all_ids = BTreeSet::new();
    let mut executed = 0;
    let mut failures = Vec::new();
    for line in fixture.lines() {
        // Unsupported terminal/mixed action schemas are left unopened;
        // strict action parsing is required for every selected preview row.
        let envelope: Value =
            serde_json::from_str(line).expect("independent controlled trace envelope");
        let id = envelope["trace_id"].as_str().expect("trace id").to_owned();
        assert!(id
            .strip_prefix("DMK-")
            .or_else(|| id.strip_prefix("DMK2-"))
            .or_else(|| id.strip_prefix("DMK3-"))
            .is_some_and(|tail| tail.len() == 20
                && tail.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))));
        assert!(all_ids.insert(id.clone()), "duplicate frozen DMK ID");
        if !supported.contains(id.as_str())
            || selected.as_ref().is_some_and(|selected| selected != &id)
        {
            continue;
        }
        let row: Trace =
            serde_json::from_value(envelope).expect("supported controlled trace schema");
        assert_eq!(row.trace_id, id);
        executed += 1;
        // Continue independent rows after a real divergence; final test
        // remains red, and only matching complete traces receive RAW marker.
        match AssertUnwindSafe(execute_trace(&row)).catch_unwind().await {
            Ok(actual) => println!(
                "CLASS_TRACE_RAW\tdrafter_controlled_v3\t{}\t{}",
                row.trace_id,
                serde_json::to_string(&actual).unwrap()
            ),
            Err(_) => failures.push(row.trace_id.clone()),
        }
        tokio::task::yield_now().await;
    }
    assert_eq!(all_ids.len(), 24);
    assert!(supported.iter().all(|id| all_ids.contains(*id)));
    assert_eq!(executed, if selected.is_some() { 1 } else { supported.len() });
    assert!(failures.is_empty(), "controlled preview/refresh divergence IDs: {failures:?}");
}
