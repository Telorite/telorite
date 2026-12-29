//! Adapter for independently generated finite quiescent Drafter traces.
//! Reuses the existing oracle's journal and observer; never computes expected
//! outcomes from production. Unsupported schema/action fails closed.

use super::*;
use serde::Deserialize;
use serde_json::{json, Map, Value};
use std::{
    collections::VecDeque,
    sync::{
        atomic::{AtomicUsize, Ordering},
        mpsc as wall_mpsc,
    },
};
use telorite::drafter::{
    DraftAbortError, DraftCommitError, DraftFinishError, DraftFlushError, DrafterOutboundLimiter,
    DrafterRequestContext, DrafterRequestError,
};
use teloxide_core::{
    errors::{ApiError, RequestError},
    outbound::{
        AgingPolicy, OutboundCompletion, OutboundEvent, OutboundEventKind, OutboundLimits,
        OutboundObserver, OutboundQueue, OutboundSettings,
    },
    types::Seconds,
};

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ClassCaps {
    expires: bool,
    scheduler: bool,
    skip: Skip,
    cleanup: bool,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
enum Skip {
    Never,
    Pre,
    Post,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
enum Op {
    Preview,
    Commit,
    Finish,
    Abort,
    Cleanup,
}

impl Op {
    fn label(self) -> &'static str {
        match self {
            Self::Preview => "preview",
            Self::Commit => "commit",
            Self::Finish => "finish",
            Self::Abort => "abort",
            Self::Cleanup => "cleanup",
        }
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
enum ScriptResult {
    Confirmed,
    Rejected,
    Ambiguous,
    RetryAfter,
    Timeout,
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ScriptCall {
    op: Op,
    result: ScriptResult,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Action {
    Push { payload: String },
    Flush,
    Advance { ms: u64 },
    Commit { payload: String },
    Finish { payload: String },
    Abort,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ClassStep {
    action: Action,
    script: Vec<ScriptCall>,
    expected: Map<String, Value>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ClassTrace {
    schema: String,
    trace_id: String,
    caps: ClassCaps,
    steps: Vec<ClassStep>,
}

const MAX_STEPS: usize = 16;
const MAX_CALLS_PER_STEP: usize = 8;
const REQUEST_TIMEOUT: Duration = Duration::from_secs(1);
const STEP_TIMEOUT: Duration = Duration::from_secs(3);
const REFRESH_INTERVAL: Duration = Duration::from_secs(5);

#[derive(Debug)]
enum ClassError {
    Script(ScriptResult),
    Unexpected(DrafterRequestError),
    InvalidScript,
}

impl fmt::Display for ClassError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for ClassError {}

#[derive(Default)]
struct ClassEvidence {
    script: Mutex<VecDeque<ScriptCall>>,
    logical_calls: Mutex<Vec<Value>>,
    actual_callbacks: Mutex<Vec<Value>>,
    acquire_ops: Mutex<Vec<Op>>,
    problems: Mutex<Vec<String>>,
    matching_checks: AtomicUsize,
    current_action: Mutex<Option<Action>>,
}

impl ClassEvidence {
    fn problem(&self, problem: impl Into<String>) {
        self.problems.lock().unwrap().push(problem.into());
    }
}

struct ClassBackend {
    inner: JournalBackend,
    caps: ClassCaps,
    evidence: Arc<ClassEvidence>,
    context: Option<DrafterRequestContext>,
    matching_payload: Option<String>,
}

impl ClassBackend {
    async fn call(&mut self, op: Op, payload: Option<&str>) -> Result<(), ClassError> {
        let observation = json!({"op": op.label(), "payload": payload});
        let call = {
            let mut calls = self.evidence.logical_calls.lock().unwrap();
            calls.push(observation.clone());
            calls.len()
        };
        if call > MAX_CALLS_PER_STEP {
            self.evidence.problem("backend call bound exceeded");
            return Err(ClassError::InvalidScript);
        }
        let Some(script) = self.evidence.script.lock().unwrap().pop_front() else {
            self.evidence.problem(format!("unexpected backend call: {op:?}"));
            return Err(ClassError::InvalidScript);
        };
        if script.op != op {
            self.evidence
                .problem(format!("backend call mismatch: expected {:?}, actual {op:?}", script.op));
            return Err(ClassError::InvalidScript);
        }
        // Reuse the preexisting actual backend journal as a second view.
        // Classification is script-owned, not inferred from product.
        self.inner.record(
            match (op, script.result) {
                (Op::Preview, ScriptResult::Confirmed) => JournalKind::PreviewOk,
                (Op::Preview, ScriptResult::RetryAfter) => JournalKind::PreviewRetryAfterFail,
                (Op::Preview, ScriptResult::Timeout) => JournalKind::PreviewHang,
                (Op::Preview, _) => JournalKind::PreviewTransientFail,
                (Op::Commit, _) => JournalKind::Commit,
                (Op::Finish, ScriptResult::Ambiguous) => JournalKind::FinishAmbiguousFail,
                (Op::Finish, _) => JournalKind::Finish,
                (Op::Abort, _) => JournalKind::Abort,
                (Op::Cleanup, _) => JournalKind::Cleanup,
            },
            payload.map(str::to_owned),
        );
        let needs_context = self.caps.scheduler && (op != Op::Abort || self.caps.cleanup);
        if needs_context != self.context.is_some() {
            self.evidence.problem(format!("typed request context ownership mismatch for {op:?}"));
            return Err(ClassError::InvalidScript);
        }
        if let Some(mut context) = self.context.take() {
            let evidence = self.evidence.clone();
            let class = if matches!(op, Op::Abort | Op::Cleanup) {
                DrafterRequestClass::Mutation
            } else {
                DrafterRequestClass::Send
            };
            let actual = context
                .execute(class, move || async move {
                    evidence.actual_callbacks.lock().unwrap().push(observation);
                    match script.result {
                        ScriptResult::Confirmed => Ok(()),
                        ScriptResult::Rejected => Err(RequestError::Api(ApiError::Unknown(
                            "synthetic rejection".to_owned(),
                        ))),
                        ScriptResult::Ambiguous => Err(RequestError::Api(ApiError::Unknown(
                            "synthetic ambiguous".to_owned(),
                        ))),
                        ScriptResult::RetryAfter => {
                            Err(RequestError::RetryAfter(Seconds::from_seconds(1)))
                        }
                        ScriptResult::Timeout => std::future::pending().await,
                    }
                })
                .await;
            match (script.result, actual) {
                (ScriptResult::Confirmed, Ok(())) => Ok(()),
                (
                    ScriptResult::Rejected | ScriptResult::Ambiguous,
                    Err(DrafterRequestError::Inner(RequestError::Api(_))),
                ) => Err(ClassError::Script(script.result)),
                (
                    ScriptResult::RetryAfter,
                    Err(DrafterRequestError::Inner(RequestError::RetryAfter(_))),
                ) => Err(ClassError::Script(script.result)),
                (ScriptResult::Timeout, Err(DrafterRequestError::Timeout)) => {
                    Err(ClassError::Script(script.result))
                }
                (_, Err(error)) => Err(ClassError::Unexpected(error)),
                (_, Ok(())) => Err(ClassError::InvalidScript),
            }
        } else {
            // Operation-level limiter (or a local cleanup): record the
            // actual backend effect boundary, even without a request context.
            self.evidence.actual_callbacks.lock().unwrap().push(observation);
            match script.result {
                ScriptResult::Confirmed => Ok(()),
                ScriptResult::Timeout => std::future::pending().await,
                result => Err(ClassError::Script(result)),
            }
        }
    }
}

impl DrafterBackend for ClassBackend {
    type Preview = String;
    type Final = String;
    type SegmentOutput = String;
    type Output = String;
    type Error = ClassError;

    fn capabilities(&self) -> DrafterCapabilities {
        DrafterCapabilities {
            mode: DrafterMode::EditInPlace,
            expires_without_refresh: self.caps.expires,
            supports_draft_thinking: false,
            supports_rich_preview: false,
        }
    }

    fn preview_message_id(&self) -> Option<MessageId> {
        self.matching_payload.is_some().then_some(MessageId(1))
    }

    fn supports_request_scheduler(&self) -> bool {
        self.caps.scheduler
    }

    fn may_skip_preview(&self) -> bool {
        self.caps.skip != Skip::Never
    }

    fn preview_is_noop(&self, preview: &String) -> bool {
        if self.matching_payload.as_ref() != Some(preview) {
            return false;
        }
        let n = self.evidence.matching_checks.fetch_add(1, Ordering::SeqCst);
        // Old refresh/no-op loop remains bounded without relying on a
        // runtime timer that might not progress; guard usage is a failure.
        if n >= MAX_CALLS_PER_STEP {
            self.evidence.problem("matching no-op probe bound exceeded");
            return false;
        }
        match self.caps.skip {
            Skip::Never => false,
            Skip::Pre => true,
            Skip::Post => n % 2 == 1,
        }
    }

    fn first_request_class(&self, operation: DrafterOperation) -> DrafterRequestClass {
        if operation == DrafterOperation::Cleanup {
            DrafterRequestClass::Mutation
        } else {
            DrafterRequestClass::Send
        }
    }

    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        if self.context.is_some() {
            self.evidence.problem("unconsumed typed context replaced");
        }
        self.context = context;
    }

    async fn update(&mut self, payload: String) -> Result<PreviewAck, Self::Error> {
        self.call(Op::Preview, Some(&payload)).await?;
        self.matching_payload = Some(payload);
        Ok(PreviewAck)
    }

    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.call(Op::Commit, Some(payload)).await?;
        self.matching_payload = None;
        Ok(payload.clone())
    }

    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.call(Op::Finish, Some(payload)).await?;
        self.matching_payload = None;
        Ok(payload.clone())
    }

    async fn abort(&mut self) -> Result<(), Self::Error> {
        self.call(Op::Abort, None).await
    }

    fn cleanup_after_delivery_possible(&self) -> bool {
        self.caps.cleanup
    }

    fn abort_request_possible(&self) -> bool {
        self.caps.cleanup
    }

    async fn cleanup_after_delivery(&mut self) -> Result<(), Self::Error> {
        self.call(Op::Cleanup, None).await
    }

    fn is_request_timeout(&self, error: &Self::Error) -> bool {
        matches!(
            error,
            ClassError::Script(ScriptResult::Timeout)
                | ClassError::Unexpected(DrafterRequestError::Timeout)
        )
    }

    fn classify_error(
        &self,
        _op: DrafterOperation,
        error: &Self::Error,
    ) -> DrafterErrorDisposition {
        match error {
            ClassError::Script(ScriptResult::Rejected) => DrafterErrorDisposition {
                class: DrafterErrorClass::Permanent,
                delivery: DeliveryCertainty::Rejected,
            },
            ClassError::Script(ScriptResult::RetryAfter) => DrafterErrorDisposition {
                class: DrafterErrorClass::RetryAfter {
                    delay: REQUEST_TIMEOUT,
                    scope: DrafterRateLimitScope::Global,
                },
                delivery: DeliveryCertainty::Rejected,
            },
            ClassError::Script(ScriptResult::Ambiguous | ScriptResult::Timeout) => {
                DrafterErrorDisposition {
                    class: DrafterErrorClass::Ambiguous,
                    delivery: DeliveryCertainty::Unknown,
                }
            }
            ClassError::Unexpected(error) => {
                self.evidence.problem(format!("unexpected typed context result: {error:?}"));
                DrafterErrorDisposition {
                    class: DrafterErrorClass::Permanent,
                    delivery: DeliveryCertainty::NotAttempted,
                }
            }
            ClassError::InvalidScript | ClassError::Script(ScriptResult::Confirmed) => {
                self.evidence.problem("invalid class backend error");
                DrafterErrorDisposition {
                    class: DrafterErrorClass::Permanent,
                    delivery: DeliveryCertainty::NotAttempted,
                }
            }
        }
    }
}

#[derive(Clone)]
struct ClassLimiter {
    base: DrafterOutboundLimiter,
    evidence: Arc<ClassEvidence>,
}

impl DrafterRateLimiter for ClassLimiter {
    async fn acquire(
        &self,
        key: DrafterRateLimitKey,
        priority: DrafterPriority,
        class: DrafterRequestClass,
    ) -> Result<DrafterPermit, DrafterAcquireError> {
        let op = match priority {
            DrafterPriority::SegmentCommit => Op::Commit,
            DrafterPriority::Final => Op::Finish,
            DrafterPriority::RefreshPreview => Op::Preview,
            DrafterPriority::ChangedPreview => {
                match self.evidence.current_action.lock().unwrap().as_ref() {
                    Some(Action::Commit { .. } | Action::Finish { .. })
                        if class == DrafterRequestClass::Mutation =>
                    {
                        Op::Cleanup
                    }
                    Some(Action::Abort) if class == DrafterRequestClass::Mutation => Op::Abort,
                    _ => Op::Preview,
                }
            }
        };
        let acquired = self.base.acquire(key, priority, class).await;
        if acquired.is_ok() {
            self.evidence.acquire_ops.lock().unwrap().push(op);
        }
        acquired
    }

    fn penalize(&self, scope: DrafterRateLimitScope, retry_after: Duration) {
        self.base.penalize(scope, retry_after);
    }

    fn completion_handles_retry_after(&self) -> bool {
        self.base.completion_handles_retry_after()
    }

    fn uses_request_scheduler(&self) -> bool {
        true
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

// This observer is deliberately drained at every quiescent checkpoint.
// Clearing the actor's sender closes its channel. The dedicated consumer
// drains queued events before dropping this last Arc. The wall-clock
// synchronization advances no virtual time and consumes no rate permit.
struct DrainObserver {
    events: Arc<Mutex<Vec<OutboundEvent>>>,
    drained: wall_mpsc::SyncSender<()>,
}

impl OutboundObserver for DrainObserver {
    fn observe(&self, event: OutboundEvent) {
        self.events.lock().unwrap().push(event);
    }
}

impl Drop for DrainObserver {
    fn drop(&mut self) {
        let _ = self.drained.try_send(());
    }
}

fn completion_label(outcome: &OutboundCompletion) -> &'static str {
    match outcome {
        OutboundCompletion::Success => "Succeeded",
        OutboundCompletion::Failed => "Failed",
        OutboundCompletion::RetryAfter { .. } => "RetryAfter",
        OutboundCompletion::CancelledAfterGrant => "CancelledAfterGrant",
        OutboundCompletion::NoRequest => "NoRequest",
        _ => panic!("unsupported outbound completion"),
    }
}

fn permit_projection(events: &[OutboundEvent], acquired: &[Op]) -> Vec<Value> {
    let enqueued = events.iter().filter(|e| e.kind == OutboundEventKind::Enqueued).count();
    let granted = events.iter().filter(|e| e.kind == OutboundEventKind::Granted).count();
    let completed = events
        .iter()
        .filter_map(|e| {
            if let OutboundEventKind::Completed { ref outcome } = e.kind {
                Some(outcome)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    // This first component is serial and quiescent, so FIFO pairing is
    // valid. A dropped or unexpected lifecycle event is not a valid trace.
    assert_eq!(
        (enqueued, granted, completed.len()),
        (acquired.len(), acquired.len(), acquired.len()),
        "incomplete real permit transcript"
    );
    completed
        .into_iter()
        .zip(acquired)
        .map(|(outcome, op)| {
            json!({
                "op": op.label(), "completion": completion_label(outcome)
            })
        })
        .collect()
}

fn operation_label(op: Option<DrafterOperation>) -> Option<&'static str> {
    match op {
        Some(
            DrafterOperation::Preview
            | DrafterOperation::PreviewFirstSend
            | DrafterOperation::PreviewEdit
            | DrafterOperation::Refresh,
        ) => Some("preview"),
        Some(DrafterOperation::SegmentCommit) => Some("commit"),
        Some(DrafterOperation::Final) => Some("finish"),
        Some(DrafterOperation::Cleanup) => Some("cleanup"),
        None => None,
    }
}

fn disposition_label(disposition: DrafterErrorDisposition) -> &'static str {
    match disposition.delivery {
        DeliveryCertainty::NotAttempted => "not_attempted",
        DeliveryCertainty::Rejected => match disposition.class {
            DrafterErrorClass::RetryAfter { .. } => "retry_after",
            _ => "rejected",
        },
        DeliveryCertainty::Unknown => "ambiguous",
    }
}

fn observer_projection(events: &[DrafterEvent], errors: &[DrafterErrorEvent]) -> Vec<Value> {
    let mut error_iter = errors.iter();
    let mut next_error = error_iter.next();
    let mut projected = Vec::new();
    for event in events {
        let error = if next_error.is_some_and(|e| &e.event == event) {
            let matched = next_error.take();
            next_error = error_iter.next();
            matched
        } else {
            None
        };
        let kind = match event.kind {
            DrafterEventKind::Refresh => "refresh",
            DrafterEventKind::PreviewStart => "preview_start",
            DrafterEventKind::PreviewSuccess => "preview_success",
            DrafterEventKind::PreviewError => "preview_error",
            DrafterEventKind::PreviewTimeout => "preview_timeout",
            DrafterEventKind::SegmentCommit => "segment_commit",
            DrafterEventKind::SegmentCommitError => "segment_commit_error",
            DrafterEventKind::SegmentRotate => "segment_rotate",
            DrafterEventKind::FinalSuccess => "final_success",
            DrafterEventKind::FinalError => "final_error",
            DrafterEventKind::Abort => "abort",
            DrafterEventKind::AbortError => "abort_error",
            DrafterEventKind::CleanupError => "cleanup_error",
            DrafterEventKind::WorkerStop => "worker_stop",
            DrafterEventKind::BackendTimeout => "backend_timeout",
            DrafterEventKind::OperationDeadlineExceeded => "operation_deadline_exceeded",
            _ => continue,
        };
        let op = if event.kind == DrafterEventKind::Abort
            || event.kind == DrafterEventKind::AbortError
        {
            Some("abort")
        } else {
            operation_label(event.operation)
        };
        projected.push(json!({"kind": kind, "op": op, "disposition": error.map(|e| disposition_label(e.disposition))}));
    }
    assert!(next_error.is_none(), "error event was not paired with its actual observer event");
    projected
}

fn result_kind<E: std::fmt::Debug>(error: &E) -> Value {
    // Unexpected typed variants must fail with their discriminant visible;
    // no catch-all success or flattening of unknown/definitely rejected.
    json!({"kind": "unsupported_error", "debug": format!("{error:?}")})
}

fn flush_result(result: Result<DraftRevision, DraftFlushError>) -> Value {
    match result {
        Ok(revision) => json!({"kind": "flush_confirmed", "revision": revision.get()}),
        Err(DraftFlushError::PreviewDisabled) => json!({"kind": "preview_disabled"}),
        Err(error) => result_kind(&error),
    }
}

fn commit_result(result: Result<String, DraftCommitError<ClassError>>) -> Value {
    match result {
        Ok(payload) => json!({"kind": "commit_confirmed", "payload": payload}),
        Err(DraftCommitError::Backend { delivery: DeliveryCertainty::Rejected, .. }) => {
            json!({"kind": "rejected"})
        }
        Err(DraftCommitError::Backend { delivery: DeliveryCertainty::Unknown, .. }) => {
            json!({"kind": "ambiguous"})
        }
        Err(error) => result_kind(&error),
    }
}

fn finish_result(result: Result<String, DraftFinishError<ClassError>>) -> Value {
    match result {
        Ok(payload) => json!({"kind": "finish_confirmed", "payload": payload}),
        Err(DraftFinishError::Backend { delivery: DeliveryCertainty::Rejected, .. }) => {
            json!({"kind": "rejected"})
        }
        Err(DraftFinishError::Backend { delivery: DeliveryCertainty::Unknown, .. }) => {
            json!({"kind": "ambiguous"})
        }
        Err(error) => result_kind(&error),
    }
}

fn abort_result(result: Result<(), DraftAbortError<ClassError>>) -> Value {
    match result {
        Ok(()) => json!({"kind": "abort_confirmed"}),
        Err(error) => result_kind(&error),
    }
}

// Projection fields absent from the source-blind model are explicitly
// unadmitted; never silently accept unknown schema keys. Values actually
// emitted are selected from runtime observations, never copied from expected.
fn compare_projection(
    actual: &Map<String, Value>,
    expected: &Map<String, Value>,
    id: &str,
    step: usize,
) -> Value {
    for required in ["backend_calls", "outcome"] {
        assert!(
            expected.contains_key(required),
            "{id} step {step}: missing required projection {required}"
        );
    }
    let mut emitted = Map::new();
    for (field, expect) in expected {
        let observed = actual
            .get(field)
            .unwrap_or_else(|| panic!("{id} step {step}: unsupported projection {field}"));
        // Model v1 may specify outcome kind alone. The entered fields must
        // exactly match, but unrequested outcome detail is not evidence.
        let observed = if field == "outcome" && expect.is_object() {
            let found = observed.as_object().unwrap_or_else(|| {
                panic!("{id} step {step}: expected typed outcome, observed {observed}")
            });
            Value::Object(
                expect
                    .as_object()
                    .unwrap()
                    .keys()
                    .map(|key| {
                        (
                            key.clone(),
                            found
                                .get(key)
                                .unwrap_or_else(|| {
                                    panic!("{id} step {step}: missing outcome field {key}")
                                })
                                .clone(),
                        )
                    })
                    .collect(),
            )
        } else {
            observed.clone()
        };
        assert_eq!(&observed, expect, "{id} step {step}: {field} diverged");
        emitted.insert(field.clone(), observed);
    }
    Value::Object(emitted)
}

async fn settle_class_step(queue: &OutboundQueue) {
    for _ in 0..64 {
        tokio::task::yield_now().await;
    }
    let snapshot = queue.handle().snapshot().await.expect("queue snapshot");
    assert_eq!(
        (snapshot.pending, snapshot.in_flight),
        (0, 0),
        "unsupported/non-quiescent class checkpoint"
    );
    for _ in 0..64 {
        tokio::task::yield_now().await;
    }
}

async fn run_class_trace(trace: &ClassTrace) -> Vec<Value> {
    assert_eq!(trace.schema, "drafter-public-v2");
    assert!(!trace.steps.is_empty() && trace.steps.len() <= MAX_STEPS);
    let queue = OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 32,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap();
    let evidence = Arc::new(ClassEvidence::default());
    let observer = RecordingObserver::default();
    let journal = Arc::new(Mutex::new(Vec::new()));
    let previews = Arc::new(Mutex::new(Vec::new()));
    let backend = ClassBackend {
        inner: JournalBackend::new(journal.clone(), previews),
        caps: trace.caps.clone(),
        evidence: evidence.clone(),
        context: None,
        matching_payload: None,
    };
    let (drafter, sink) = Drafter::snapshots_with_observer(
        backend,
        ClassLimiter {
            base: DrafterOutboundLimiter::new(queue.clone()),
            evidence: evidence.clone(),
        },
        DraftConfig {
            coalesce_window: Duration::from_millis(100),
            min_update_interval: Duration::from_millis(1),
            refresh_interval: REFRESH_INTERVAL,
            request_timeout: REQUEST_TIMEOUT,
            terminal_timeout: STEP_TIMEOUT,
            retry_initial: REQUEST_TIMEOUT,
            retry_max: REQUEST_TIMEOUT,
            ..DraftConfig::default()
        },
        Arc::new(observer.clone()),
    )
    .unwrap();
    let mut drafter = Some(drafter);
    let mut event_cursor = 0;
    let mut error_cursor = 0;
    let mut observed_steps = Vec::new();
    let mut backend_journal_cursor = 0;
    for (index, step) in trace.steps.iter().enumerate() {
        assert!(step.script.len() <= MAX_CALLS_PER_STEP);
        let id = &trace.trace_id;
        assert!(drafter.is_some(), "{id} step {index}: action after terminal");
        if let Action::Push { payload } = &step.action {
            assert!(
                step.expected.is_empty() && step.script.is_empty(),
                "{id}: push must be a noncheckpoint"
            );
            assert!(matches!(payload.as_str(), "A" | "B"), "{id}: non-synthetic payload");
            sink.update(payload.clone()).unwrap();
            observed_steps.push(json!({}));
            continue;
        }
        if let Action::Commit { payload } | Action::Finish { payload } = &step.action {
            assert_eq!(payload, "F", "{id}: non-synthetic terminal payload");
        }
        *evidence.current_action.lock().unwrap() = Some(step.action.clone());
        assert!(evidence.script.lock().unwrap().is_empty(), "{id}: leftover script");
        evidence.script.lock().unwrap().extend(step.script.iter().copied());
        evidence.matching_checks.store(0, Ordering::SeqCst);
        let queue_events = Arc::new(Mutex::new(Vec::new()));
        let (drained_tx, drained_rx) = wall_mpsc::sync_channel(1);
        queue.handle().set_observer(Arc::new(DrainObserver {
            events: queue_events.clone(),
            drained: drained_tx,
        }));
        assert!(queue.handle().snapshot().await.is_some());
        let outcome = match &step.action {
            Action::Push { .. } => unreachable!("push handled synchronously"),
            Action::Flush => flush_result(
                tokio::time::timeout(STEP_TIMEOUT, drafter.as_ref().unwrap().flush())
                    .await
                    .unwrap(),
            ),
            Action::Advance { ms } => {
                assert!(*ms <= 10_000, "{id}: clock advance bound");
                tokio::time::advance(Duration::from_millis(*ms)).await;
                Value::Null
            }
            Action::Commit { payload } => commit_result(
                tokio::time::timeout(
                    STEP_TIMEOUT,
                    drafter.as_mut().unwrap().commit_segment(payload.clone()),
                )
                .await
                .unwrap(),
            ),
            Action::Finish { payload } => finish_result(
                tokio::time::timeout(STEP_TIMEOUT, drafter.take().unwrap().finish(payload.clone()))
                    .await
                    .unwrap(),
            ),
            Action::Abort => abort_result(
                tokio::time::timeout(STEP_TIMEOUT, drafter.take().unwrap().abort()).await.unwrap(),
            ),
        };
        settle_class_step(&queue).await;
        queue.handle().clear_observer();
        assert!(queue.handle().snapshot().await.is_some());
        drained_rx.recv_timeout(Duration::from_secs(2)).expect("outbound observer drain barrier");
        let calls = std::mem::take(&mut *evidence.logical_calls.lock().unwrap());
        let callbacks = std::mem::take(&mut *evidence.actual_callbacks.lock().unwrap());
        let problems = evidence.problems.lock().unwrap().clone();
        assert!(
            problems.is_empty(),
            "{id} step {index}: unexpected scripted transition: {problems:?}; backend \
             entries={calls:?}; actual request callbacks={callbacks:?}"
        );
        assert_eq!(callbacks, calls, "{id} step {index}: actual backend/request callback mismatch");
        assert_eq!(
            journal.lock().unwrap().len() - backend_journal_cursor,
            calls.len(),
            "{id} step {index}: backend journal mismatch"
        );
        backend_journal_cursor += calls.len();
        assert!(
            evidence.script.lock().unwrap().is_empty(),
            "{id} step {index}: expected backend call was absent"
        );
        let acquired = std::mem::take(&mut *evidence.acquire_ops.lock().unwrap());
        let permits = permit_projection(&queue_events.lock().unwrap(), &acquired);
        let events = clone_events(&observer);
        let errors = clone_errors(&observer);
        let observer_events = observer_projection(&events[event_cursor..], &errors[error_cursor..]);
        event_cursor = events.len();
        error_cursor = errors.len();
        let actual = Map::from_iter([
            ("backend_calls".to_owned(), json!(calls)),
            ("outcome".to_owned(), outcome),
            ("permit".to_owned(), json!(permits)),
            ("observer".to_owned(), json!(observer_events)),
        ]);
        observed_steps.push(compare_projection(&actual, &step.expected, id, index));
    }
    if let Some(live) = drafter {
        assert!(
            matches!(trace.steps.last().unwrap().action, Action::Commit { .. }),
            "nonterminal trace must end at an explicit commit checkpoint"
        );
        // Commit is a prefix observation. Teardown is a separate synthetic
        // operation, not counted or emitted as independent trace evidence.
        evidence
            .script
            .lock()
            .unwrap()
            .push_back(ScriptCall { op: Op::Abort, result: ScriptResult::Confirmed });
        tokio::time::timeout(STEP_TIMEOUT, live.abort()).await.unwrap().unwrap();
        assert!(evidence.script.lock().unwrap().is_empty(), "prefix teardown did not run");
    }
    observed_steps
}

#[tokio::test(start_paused = true)]
async fn independent_composed_drafter_public_traces() {
    // The independently generated fixture is delivered separately. It is
    // never rewritten from runtime output.
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/cleanroom/drafter-public-traces.jsonl");
    let fixture = std::fs::read_to_string(path).expect("frozen independent Drafter traces");
    let selected = std::env::var("DRAFTER_CLASS_REPLAY").ok();
    let mut ids = std::collections::BTreeSet::new();
    let mut executed = 0usize;
    for line in fixture.lines() {
        let trace: ClassTrace = serde_json::from_str(line).expect("strict class trace schema");
        assert_eq!(trace.schema, "drafter-public-v2");
        assert!(
            trace.trace_id.len() == 21
                && trace.trace_id.starts_with("DPU2-")
                && trace.trace_id[5..]
                    .bytes()
                    .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f')),
            "invalid trace id"
        );
        assert!(ids.insert(trace.trace_id.clone()), "duplicate class trace id");
        if selected.as_ref().is_some_and(|id| id != &trace.trace_id) {
            continue;
        }
        let observed = run_class_trace(&trace).await;
        println!(
            "CLASS_TRACE_RAW\tdrafter\t{}\t{}",
            trace.trace_id,
            serde_json::to_string(&observed).unwrap()
        );
        executed += 1;
    }
    assert!(!ids.is_empty(), "empty independent trace corpus");
    if selected.is_some() {
        assert_eq!(executed, 1, "unknown replay id");
    } else {
        assert_eq!(executed, ids.len(), "incomplete class execution");
    }
}
