#![cfg(feature = "drafter")]

use std::{
    future::pending,
    sync::{
        atomic::{AtomicBool, AtomicUsize, Ordering},
        Arc, Mutex,
    },
    time::Duration,
};

use telorite::{
    drafter::{
        CleanupFailure, DeliveryCertainty, DraftAbortError, DraftCommitError, DraftConfig,
        DraftFinishError, Drafter, DrafterAcquireError, DrafterBackend, DrafterCapabilities,
        DrafterErrorClass, DrafterErrorDisposition, DrafterErrorEvent, DrafterEvent,
        DrafterEventKind, DrafterMetricsCollector, DrafterMode, DrafterObserver, DrafterOperation,
        DrafterOutboundLimiter, DrafterPermit, DrafterPermitCompletion, DrafterPriority,
        DrafterRateLimitKey, DrafterRateLimitScope, DrafterRateLimiter, DrafterRequestClass,
        DrafterRequestContext, DrafterRequestError, PreviewAck,
    },
    outbound::{
        class, AgingPolicy, OutboundClass, OutboundClassLimits, OutboundClassWindowLimit,
        OutboundCompletion, OutboundLimits, OutboundQueue, OutboundSettings,
    },
    types::MessageId,
    ApiError, RequestError,
};

#[path = "support/outbound_completion_journal.rs"]
mod outbound_completion_journal;
use outbound_completion_journal::{completions, CompletionObserver};

#[derive(Clone, Copy, Debug)]
enum Cleanup {
    Refused(DrafterAcquireError),
    AdmissionTimeout,
    TransferRefused,
    BackendTimeout,
    BackendRejected,
    Success,
}

#[derive(Default)]
struct Calls {
    primary_started: AtomicBool,
    cleanup_admission: AtomicUsize,
    cleanup_grants: AtomicUsize,
    cleanup_transfer_refusals: AtomicUsize,
    backend_cleanup: AtomicUsize,
    cleanup_requests: AtomicUsize,
}

struct Limiter {
    outbound: DrafterOutboundLimiter,
    calls: Arc<Calls>,
    cleanup: Cleanup,
    scheduler: bool,
}

impl DrafterRateLimiter for Limiter {
    async fn acquire(
        &self,
        key: DrafterRateLimitKey,
        priority: DrafterPriority,
        class: DrafterRequestClass,
    ) -> Result<DrafterPermit, DrafterAcquireError> {
        let cleanup = self.calls.primary_started.load(Ordering::SeqCst)
            && class == DrafterRequestClass::Mutation;
        if cleanup {
            self.calls.cleanup_admission.fetch_add(1, Ordering::SeqCst);
            match self.cleanup {
                Cleanup::Refused(error) => return Err(error),
                Cleanup::AdmissionTimeout => return pending().await,
                Cleanup::TransferRefused
                | Cleanup::BackendTimeout
                | Cleanup::BackendRejected
                | Cleanup::Success => {}
            }
        }
        let permit = self.outbound.acquire(key, priority, class).await?;
        if cleanup {
            self.calls.cleanup_grants.fetch_add(1, Ordering::SeqCst);
        }
        Ok(permit)
    }

    fn penalize(&self, scope: DrafterRateLimitScope, delay: Duration) {
        self.outbound.penalize(scope, delay);
    }

    fn uses_request_scheduler(&self) -> bool {
        self.scheduler
    }

    fn request_context(
        &self,
        permit: DrafterPermit,
        key: DrafterRateLimitKey,
        priority: DrafterPriority,
    ) -> Result<DrafterRequestContext, DrafterPermit> {
        if matches!(self.cleanup, Cleanup::TransferRefused)
            && self.calls.primary_started.load(Ordering::SeqCst)
            && priority == DrafterPriority::ChangedPreview
        {
            self.calls.cleanup_transfer_refusals.fetch_add(1, Ordering::SeqCst);
            Err(permit)
        } else {
            self.outbound.request_context(permit, key, priority)
        }
    }
}

struct Backend {
    calls: Arc<Calls>,
    cleanup: Cleanup,
    rejected: bool,
    preview: bool,
    scheduler: bool,
    expect_context: bool,
    context: Option<DrafterRequestContext>,
}

impl Backend {
    async fn primary(&mut self, payload: &str) -> Result<String, DrafterRequestError> {
        self.calls.primary_started.store(true, Ordering::SeqCst);
        assert_eq!(
            self.context.is_some(),
            self.expect_context,
            "primary request context ownership"
        );
        let rejected = self.rejected;
        let request = || async move {
            if rejected {
                Err(RequestError::Api(ApiError::ChatNotFound))
            } else {
                Ok(payload.to_owned())
            }
        };
        if let Some(mut context) = self.context.take() {
            context.execute(DrafterRequestClass::Send, request).await
        } else {
            request().await.map_err(DrafterRequestError::Inner)
        }
    }

    async fn cleanup(&mut self) -> Result<(), DrafterRequestError> {
        self.calls.backend_cleanup.fetch_add(1, Ordering::SeqCst);
        assert_eq!(
            self.context.is_some(),
            self.expect_context,
            "cleanup request context ownership"
        );
        let calls = self.calls.clone();
        let hang = matches!(self.cleanup, Cleanup::BackendTimeout);
        let rejected = matches!(self.cleanup, Cleanup::BackendRejected);
        let request = || async move {
            // Callback entry is distinct from admission and from backend
            // operation entry in both typed and legacy operation modes.
            calls.cleanup_requests.fetch_add(1, Ordering::SeqCst);
            if hang {
                pending::<Result<(), RequestError>>().await
            } else if rejected {
                Err(RequestError::Api(ApiError::ChatNotFound))
            } else {
                Ok(())
            }
        };
        let result = if let Some(mut context) = self.context.take() {
            context.execute(DrafterRequestClass::Mutation, request).await
        } else {
            request().await.map_err(DrafterRequestError::Inner)
        };
        if hang {
            // Deliberately keep the backend operation pending even if the
            // nested request timer fires first: the worker's outer timeout
            // must observe a started backend operation, not admission wait.
            pending::<()>().await;
        }
        result
    }
}

impl DrafterBackend for Backend {
    type Preview = String;
    type Final = String;
    type SegmentOutput = String;
    type Output = String;
    type Error = DrafterRequestError;

    fn capabilities(&self) -> DrafterCapabilities {
        DrafterCapabilities {
            mode: DrafterMode::EditInPlace,
            expires_without_refresh: false,
            supports_draft_thinking: false,
            supports_rich_preview: false,
        }
    }

    fn preview_message_id(&self) -> Option<MessageId> {
        self.preview.then_some(MessageId(17))
    }

    fn first_request_class(&self, operation: DrafterOperation) -> DrafterRequestClass {
        if matches!(operation, DrafterOperation::Final | DrafterOperation::SegmentCommit) {
            DrafterRequestClass::Send
        } else {
            DrafterRequestClass::Mutation
        }
    }

    fn supports_request_scheduler(&self) -> bool {
        self.scheduler
    }

    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        self.context = context;
    }

    fn abort_request_possible(&self) -> bool {
        self.preview
    }

    fn cleanup_after_delivery_possible(&self) -> bool {
        self.preview
    }

    async fn update(&mut self, _: String) -> Result<PreviewAck, Self::Error> {
        assert_eq!(
            self.context.is_some(),
            self.expect_context,
            "preview request context ownership"
        );
        let request = || async { Ok(()) };
        if let Some(mut context) = self.context.take() {
            context.execute(DrafterRequestClass::Mutation, request).await?;
        } else {
            request().await.map_err(DrafterRequestError::Inner)?;
        }
        self.preview = true;
        Ok(PreviewAck)
    }

    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.primary(payload).await
    }

    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.primary(payload).await
    }

    async fn abort(&mut self) -> Result<(), Self::Error> {
        self.cleanup().await
    }

    async fn cleanup_after_delivery(&mut self) -> Result<(), Self::Error> {
        self.cleanup().await
    }

    fn classify_error(&self, _: DrafterOperation, error: &Self::Error) -> DrafterErrorDisposition {
        assert!(matches!(
            error,
            DrafterRequestError::Inner(RequestError::Api(ApiError::ChatNotFound))
        ));
        DrafterErrorDisposition {
            class: DrafterErrorClass::Permanent,
            delivery: DeliveryCertainty::Rejected,
        }
    }
}

#[derive(Default)]
struct Observer {
    metrics: DrafterMetricsCollector,
    cleanup: Mutex<Vec<(DrafterEventKind, Option<DrafterErrorDisposition>)>>,
}

impl DrafterObserver for Observer {
    fn record(&self, event: DrafterEvent) {
        self.metrics.record(event);
        if event.operation == Some(DrafterOperation::Cleanup) {
            self.cleanup.lock().unwrap().push((event.kind, None));
        }
    }

    fn record_error(&self, error: DrafterErrorEvent) {
        self.metrics.record_error(error);
        if error.event.operation == Some(DrafterOperation::Cleanup) {
            self.cleanup.lock().unwrap().push((error.event.kind, Some(error.disposition)));
        }
    }
}

fn limiter_result(error: DrafterAcquireError) -> &'static str {
    match error {
        DrafterAcquireError::Closed => "RateLimiter:refused_closed",
        DrafterAcquireError::QueueFull => "RateLimiter:refused_full",
        DrafterAcquireError::InvalidConfiguration => "RateLimiter:refused_invalid",
        DrafterAcquireError::Superseded => "RateLimiter:refused_superseded",
        _ => panic!("unsupported limiter outcome: {error:?}"),
    }
}

fn commit_result(result: Result<String, DraftCommitError<DrafterRequestError>>) -> &'static str {
    match result {
        Ok(payload) => {
            assert_eq!(payload, "payload");
            "Ok"
        }
        Err(DraftCommitError::Backend {
            class: DrafterErrorClass::Permanent,
            delivery: DeliveryCertainty::Rejected,
            ..
        }) => "Backend:Permanent:Rejected",
        other => panic!("unexpected primary commit outcome: {other:?}"),
    }
}

fn finish_result(result: Result<String, DraftFinishError<DrafterRequestError>>) -> &'static str {
    match result {
        Ok(payload) => {
            assert_eq!(payload, "payload");
            "Ok"
        }
        Err(DraftFinishError::Backend {
            class: DrafterErrorClass::Permanent,
            delivery: DeliveryCertainty::Rejected,
            ..
        }) => "Backend:Permanent:Rejected",
        other => panic!("unexpected primary finish outcome: {other:?}"),
    }
}

fn abort_result(result: Result<(), DraftAbortError<DrafterRequestError>>) -> &'static str {
    match result {
        Ok(()) => "Ok",
        Err(DraftAbortError::RateLimiter(error)) => limiter_result(error),
        Err(DraftAbortError::RequestTimeout) => "RequestTimeout",
        Err(DraftAbortError::Backend(DrafterRequestError::Inner(RequestError::Api(
            ApiError::ChatNotFound,
        )))) => "Backend",
        other => panic!("unexpected explicit abort outcome: {other:?}"),
    }
}

struct CleanupObservation {
    result: &'static str,
    calls: Arc<Calls>,
    observer: Arc<Observer>,
    completions: Vec<OutboundCompletion>,
    refund_probe: Option<bool>,
}

async fn observe_case(
    commit: bool,
    rejected: bool,
    cleanup: Cleanup,
    explicit_abort: bool,
    backend_scheduler: bool,
    limiter_scheduler: bool,
) -> CleanupObservation {
    let queue = OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 16,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap();
    if matches!(cleanup, Cleanup::TransferRefused) {
        queue
            .handle()
            .set_class_limits(OutboundClassLimits {
                global: vec![OutboundClassWindowLimit::new(
                    OutboundClass::new(class::MESSAGE_MUTATION),
                    2,
                    Duration::from_secs(60),
                )],
                chat: Vec::new(),
            })
            .await
            .unwrap();
    }
    let calls = Arc::new(Calls::default());
    let observer = Arc::new(Observer::default());
    let (owner, sink) = Drafter::snapshots_with_observer(
        Backend {
            calls: calls.clone(),
            cleanup,
            rejected,
            preview: false,
            scheduler: backend_scheduler,
            expect_context: backend_scheduler && limiter_scheduler,
            context: None,
        },
        Limiter {
            outbound: DrafterOutboundLimiter::new(queue.clone()),
            calls: calls.clone(),
            cleanup,
            scheduler: limiter_scheduler,
        },
        DraftConfig {
            min_update_interval: Duration::from_millis(1),
            coalesce_window: Duration::from_millis(1),
            request_timeout: Duration::from_millis(40),
            terminal_timeout: Duration::from_secs(1),
            terminal_retry_budget: 0,
            ..DraftConfig::default()
        },
        observer.clone(),
    )
    .unwrap();
    let mut owner = Some(owner);
    sink.push("confirmed preview".to_owned()).unwrap();
    owner.as_ref().unwrap().flush().await.unwrap();

    let (sender, events) = std::sync::mpsc::channel();
    queue.handle().set_observer(Arc::new(CompletionObserver(sender)));
    assert!(queue.handle().snapshot().await.is_some());

    let result = if explicit_abort {
        // Arm cleanup only after the actual addressable preview exists.
        calls.primary_started.store(true, Ordering::SeqCst);
        abort_result(owner.take().unwrap().abort().await)
    } else if commit {
        commit_result(owner.as_mut().unwrap().commit_segment("payload".to_owned()).await)
    } else {
        finish_result(owner.take().unwrap().finish("payload".to_owned()).await)
    };

    let snapshot = queue.handle().snapshot().await.unwrap();
    assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
    let outcomes = completions(&queue, events).await;
    // Actual queue completions must equal all actual granted operation
    // permits in this bounded serial case. Legacy cleanup has no separate
    // permit, a primary commit/finish has exactly one.
    assert_eq!(
        outcomes.len(),
        usize::from(!explicit_abort) + calls.cleanup_grants.load(Ordering::SeqCst)
    );
    // Actual completion dispositions for definite primary and cleanup
    // results. On a tied enclosing/nested timeout, the precise cleanup
    // completion disposition is outside this witness; the count is observed.
    if !explicit_abort {
        assert_eq!(
            outcomes.first(),
            Some(&if rejected { OutboundCompletion::Failed } else { OutboundCompletion::Success })
        );
    }
    if calls.cleanup_grants.load(Ordering::SeqCst) != 0 {
        match cleanup {
            Cleanup::Success => assert_eq!(outcomes.last(), Some(&OutboundCompletion::Success)),
            Cleanup::BackendRejected => {
                assert_eq!(outcomes.last(), Some(&OutboundCompletion::Failed))
            }
            _ => {}
        }
    }
    let refund_probe = if matches!(cleanup, Cleanup::TransferRefused) {
        let probe_limiter = DrafterOutboundLimiter::new(queue.clone());
        let probe = tokio::time::timeout(
            Duration::from_millis(10),
            probe_limiter.acquire(
                DrafterRateLimitKey { chat_id: telorite::types::ChatId(0) },
                DrafterPriority::ChangedPreview,
                DrafterRequestClass::Mutation,
            ),
        )
        .await;
        let refunded = match probe {
            Ok(Ok(permit)) => {
                permit.complete(DrafterPermitCompletion::NoRequest).await;
                true
            }
            _ => false,
        };
        Some(refunded)
    } else {
        None
    };
    drop(owner);
    CleanupObservation { result, calls, observer, completions: outcomes, refund_probe }
}

async fn check(commit: bool, rejected: bool, cleanup: Cleanup, explicit_abort: bool) {
    let observation = observe_case(commit, rejected, cleanup, explicit_abort, true, true).await;
    let calls = &observation.calls;
    let observer = &observation.observer;
    let expected_result = if explicit_abort {
        match cleanup {
            Cleanup::Refused(error) => limiter_result(error),
            Cleanup::AdmissionTimeout | Cleanup::BackendTimeout => "RequestTimeout",
            Cleanup::TransferRefused => "RateLimiter:refused_invalid",
            Cleanup::BackendRejected => "Backend",
            Cleanup::Success => "Ok",
        }
    } else if rejected {
        "Backend:Permanent:Rejected"
    } else {
        "Ok"
    };
    assert_eq!(observation.result, expected_result);
    let disposition = DrafterErrorDisposition {
        class: DrafterErrorClass::Ambiguous,
        delivery: DeliveryCertainty::Unknown,
    };
    let mut expected = match cleanup {
        Cleanup::Refused(_) | Cleanup::TransferRefused => {
            vec![(DrafterEventKind::CleanupError, None)]
        }
        Cleanup::AdmissionTimeout => vec![
            (DrafterEventKind::OperationDeadlineExceeded, None),
            (DrafterEventKind::CleanupError, None),
        ],
        Cleanup::BackendTimeout => vec![
            (DrafterEventKind::BackendTimeout, Some(disposition)),
            (DrafterEventKind::CleanupError, Some(disposition)),
        ],
        Cleanup::BackendRejected => {
            let rejected = DrafterErrorDisposition {
                class: DrafterErrorClass::Permanent,
                delivery: DeliveryCertainty::Rejected,
            };
            let mut events = vec![(DrafterEventKind::CleanupError, Some(rejected))];
            if explicit_abort {
                events.push((DrafterEventKind::AbortError, Some(rejected)));
            }
            events
        }
        Cleanup::Success => Vec::new(),
    };
    if explicit_abort {
        expected.insert(0, (DrafterEventKind::Abort, None));
    }
    let attempted = usize::from(matches!(
        cleanup,
        Cleanup::BackendTimeout | Cleanup::BackendRejected | Cleanup::Success
    ));
    assert_eq!(calls.cleanup_admission.load(Ordering::SeqCst), 1);
    let transfer_refused = usize::from(matches!(cleanup, Cleanup::TransferRefused));
    assert_eq!(calls.cleanup_grants.load(Ordering::SeqCst), attempted + transfer_refused);
    assert_eq!(calls.cleanup_transfer_refusals.load(Ordering::SeqCst), transfer_refused);
    assert_eq!(calls.backend_cleanup.load(Ordering::SeqCst), attempted);
    assert_eq!(calls.cleanup_requests.load(Ordering::SeqCst), attempted);
    assert_eq!(
        *observer.cleanup.lock().unwrap(),
        expected,
        "F2 cleanup stage determines observer sequence: commit={commit} rejected={rejected} \
         cleanup={cleanup:?}"
    );
    assert_eq!(
        observer.metrics.snapshot().cleanup_failures,
        u64::from(!matches!(cleanup, Cleanup::Success))
    );
    let errors = observer.metrics.error_snapshot();
    // Metrics count actual classified notifications, not unique logical
    // errors: backend timeout has a timeout plus a cleanup failure event.
    let ambiguous = if matches!(cleanup, Cleanup::BackendTimeout) { 2 } else { 0 };
    assert_eq!(errors.ambiguous_errors, ambiguous);
    assert_eq!(errors.unknown_delivery_errors, ambiguous);
    assert_eq!(errors.not_attempted_errors, 0); // no invented backend class for pre-admission

    if matches!(cleanup, Cleanup::TransferRefused) {
        let mut expected = Vec::new();
        if !explicit_abort {
            expected.push(if rejected {
                OutboundCompletion::Failed
            } else {
                OutboundCompletion::Success
            });
        }
        expected.push(OutboundCompletion::NoRequest);
        assert_eq!(
            observation.completions, expected,
            "unused cleanup context permit must complete NoRequest"
        );
        assert_eq!(
            observation.refund_probe,
            Some(true),
            "unused cleanup context permit must refund the mutation window"
        );
    }
}

#[tokio::test(start_paused = true)]
async fn rejected_terminal_cleanup_admission_distinguishes_refusal_and_timeout() {
    for commit in [true, false] {
        for cleanup in [
            Cleanup::Refused(DrafterAcquireError::Closed),
            Cleanup::Refused(DrafterAcquireError::QueueFull),
            Cleanup::Refused(DrafterAcquireError::InvalidConfiguration),
            Cleanup::Refused(DrafterAcquireError::Superseded),
            Cleanup::AdmissionTimeout,
            Cleanup::BackendTimeout,
            Cleanup::Success,
        ] {
            tokio::time::timeout(Duration::from_secs(3), check(commit, true, cleanup, false))
                .await
                .unwrap();
        }
    }
}

#[tokio::test(start_paused = true)]
async fn successful_terminal_cleanup_has_same_stage_observer_contract() {
    for commit in [true, false] {
        for cleanup in [
            Cleanup::Refused(DrafterAcquireError::Closed),
            Cleanup::Refused(DrafterAcquireError::QueueFull),
            Cleanup::Refused(DrafterAcquireError::InvalidConfiguration),
            Cleanup::Refused(DrafterAcquireError::Superseded),
            Cleanup::AdmissionTimeout,
            Cleanup::BackendTimeout,
            Cleanup::Success,
        ] {
            tokio::time::timeout(Duration::from_secs(3), check(commit, false, cleanup, false))
                .await
                .unwrap();
        }
    }
}

#[tokio::test(start_paused = true)]
async fn explicit_abort_cleanup_admission_preserves_typed_result_and_stage() {
    // The pending-admission negative is first: the old implementation
    // reports a classified backend timeout even though no call began.
    for cleanup in [
        Cleanup::AdmissionTimeout,
        Cleanup::Refused(DrafterAcquireError::Closed),
        Cleanup::Refused(DrafterAcquireError::QueueFull),
        Cleanup::Refused(DrafterAcquireError::InvalidConfiguration),
        Cleanup::Refused(DrafterAcquireError::Superseded),
        Cleanup::BackendTimeout,
        Cleanup::Success,
    ] {
        tokio::time::timeout(Duration::from_secs(3), check(false, false, cleanup, true))
            .await
            .unwrap();
    }
}

#[tokio::test(start_paused = true)]
async fn cleanup_context_transfer_refusal_refunds_unused_grant_for_all_paths() {
    for commit in [true, false] {
        for rejected in [true, false] {
            tokio::time::timeout(
                Duration::from_secs(3),
                check(commit, rejected, Cleanup::TransferRefused, false),
            )
            .await
            .unwrap();
        }
    }
    tokio::time::timeout(
        Duration::from_secs(3),
        check(false, false, Cleanup::TransferRefused, true),
    )
    .await
    .unwrap();
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct StageInputs {
    backend_scheduler: bool,
    limiter_scheduler: bool,
    cleanup_outcome: String,
    primary_receipt: String,
    route: String,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct StageWitness {
    domain: String,
    id: String,
    inputs: StageInputs,
    expected: Vec<serde_json::Value>,
    transitions: Vec<[String; 3]>,
}

impl CleanupObservation {
    fn raw(&self) -> Vec<serde_json::Value> {
        use serde_json::json;
        let calls = &self.calls;
        let backend_calls = calls.backend_cleanup.load(Ordering::SeqCst);
        let mut raw = vec![
            json!([
                "decision",
                if backend_calls == 0 { "not_attempted" } else { "backend_entered" }
            ]),
            json!(["count", "cleanup_admission", calls.cleanup_admission.load(Ordering::SeqCst)]),
            json!(["count", "cleanup_grant", calls.cleanup_grants.load(Ordering::SeqCst)]),
            json!(["count", "backend_call", backend_calls]),
            json!([
                "count",
                "synthetic_request_start",
                calls.cleanup_requests.load(Ordering::SeqCst)
            ]),
        ];
        for (kind, disposition) in self.observer.cleanup.lock().unwrap().iter() {
            raw.push(json!([
                "event",
                format!("{kind:?}"),
                disposition.map(|d| format!("{:?}", d.class)),
                disposition.map(|d| format!("{:?}", d.delivery))
            ]));
        }
        raw.push(json!(["result", self.result]));
        raw.push(json!([
            "count",
            "cleanup_failures",
            self.observer.metrics.snapshot().cleanup_failures
        ]));
        raw
    }
}

#[tokio::test(start_paused = true)]
async fn independent_terminal_cleanup_stage_classes() {
    use std::collections::BTreeSet;

    let fixture = include_str!("fixtures/cleanroom/terminal-cleanup-stage.witnesses.jsonl");
    let selected = std::env::var("TERMINAL_CLEANUP_CLASS_REPLAY").ok();
    let mut ids = BTreeSet::new();
    let mut executed = 0;
    for line in fixture.lines() {
        let row: StageWitness = serde_json::from_str(line).expect("strict cleanup witness");
        assert_eq!(row.domain, "terminal_cleanup_stage");
        assert!(row.id.strip_prefix("terminal_cleanup_stage-").is_some_and(|id| id.len() == 64
            && id.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))));
        assert!(ids.insert(row.id.clone()), "duplicate cleanup witness");
        assert!(!row.transitions.is_empty());
        if selected.as_ref().is_some_and(|id| id != &row.id) {
            continue;
        }
        let input = &row.inputs;
        let (commit, explicit_abort) = match input.route.as_str() {
            "commit" => (true, false),
            "finish" => (false, false),
            "abort" => (false, true),
            other => panic!("unsupported cleanup route {other}"),
        };
        let rejected = match input.primary_receipt.as_str() {
            "accepted" if !explicit_abort => false,
            "rejected" if !explicit_abort => true,
            "none" if explicit_abort => false,
            other => panic!("unsupported primary receipt {other}"),
        };
        let cleanup = match input.cleanup_outcome.as_str() {
            "refused_closed" => Cleanup::Refused(DrafterAcquireError::Closed),
            "refused_full" => Cleanup::Refused(DrafterAcquireError::QueueFull),
            "refused_invalid" => Cleanup::Refused(DrafterAcquireError::InvalidConfiguration),
            "refused_superseded" => Cleanup::Refused(DrafterAcquireError::Superseded),
            "admission_timeout" => Cleanup::AdmissionTimeout,
            "backend_timeout" => Cleanup::BackendTimeout,
            "backend_rejected" => Cleanup::BackendRejected,
            "success" => Cleanup::Success,
            other => panic!("unsupported cleanup outcome {other}"),
        };
        if matches!(cleanup, Cleanup::Refused(_) | Cleanup::AdmissionTimeout) {
            assert!(
                input.backend_scheduler && input.limiter_scheduler,
                "unreachable independent admission fixture"
            );
        }
        let observation = tokio::time::timeout(
            Duration::from_secs(3),
            observe_case(
                commit,
                rejected,
                cleanup,
                explicit_abort,
                input.backend_scheduler,
                input.limiter_scheduler,
            ),
        )
        .await
        .unwrap_or_else(|_| panic!("cleanup witness timed out: {}", row.id));
        let actual = observation.raw();
        assert_eq!(actual, row.expected, "cleanup stage witness {}", row.id);
        println!(
            "CLASS_TRACE_RAW\tterminal_cleanup_stage\t{}\t{}",
            row.id,
            serde_json::to_string(&actual).unwrap()
        );
        executed += 1;
    }
    assert_eq!(ids.len(), 85, "frozen cleanup witness count");
    assert_eq!(executed, if selected.is_some() { 1 } else { ids.len() });
}

// A synthetic two-request cleanup operation. Both requests go through the
// real outbound context. The first is acknowledged, the second either waits
// for admission or enters a pending callback. No external API or credentials.
#[derive(Default)]
struct TwoRequestCleanupJournal {
    started: AtomicUsize,
    confirmed: AtomicUsize,
}

struct TwoRequestCleanupBackend {
    context: Option<DrafterRequestContext>,
    journal: Arc<TwoRequestCleanupJournal>,
}

impl TwoRequestCleanupBackend {
    async fn two_cleanup_requests(&mut self) -> Result<(), DrafterRequestError> {
        let mut context = self.context.take().expect("actual cleanup context");
        let journal = self.journal.clone();
        context
            .execute(DrafterRequestClass::Mutation, || async {
                journal.started.fetch_add(1, Ordering::SeqCst);
                journal.confirmed.fetch_add(1, Ordering::SeqCst);
                Ok(())
            })
            .await?;
        let journal = self.journal.clone();
        let _result = context
            .execute(DrafterRequestClass::Mutation, || async {
                journal.started.fetch_add(1, Ordering::SeqCst);
                pending::<Result<(), RequestError>>().await
            })
            .await;
        // Pin the enclosing operation's timeout branch, independent of
        // equal inner/outer deadline poll order. The real callback/permit
        // journal still distinguishes the unresolved second request.
        pending().await
    }

    async fn send(&mut self) -> Result<(), DrafterRequestError> {
        self.context
            .take()
            .expect("actual primary context")
            .execute(DrafterRequestClass::Send, || async { Ok(()) })
            .await
    }
}

impl DrafterBackend for TwoRequestCleanupBackend {
    type Preview = String;
    type Final = String;
    type SegmentOutput = String;
    type Output = String;
    type Error = DrafterRequestError;

    fn capabilities(&self) -> DrafterCapabilities {
        DrafterCapabilities {
            mode: DrafterMode::EditInPlace,
            expires_without_refresh: false,
            supports_draft_thinking: false,
            supports_rich_preview: false,
        }
    }
    fn supports_request_scheduler(&self) -> bool {
        true
    }
    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        self.context = context;
    }
    fn first_request_class(&self, operation: DrafterOperation) -> DrafterRequestClass {
        if operation == DrafterOperation::Cleanup {
            DrafterRequestClass::Mutation
        } else {
            DrafterRequestClass::Send
        }
    }
    fn abort_request_possible(&self) -> bool {
        true
    }
    fn cleanup_after_delivery_possible(&self) -> bool {
        true
    }
    async fn update(&mut self, _: String) -> Result<PreviewAck, Self::Error> {
        self.send().await?;
        Ok(PreviewAck)
    }
    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.send().await?;
        Ok(payload.clone())
    }
    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.send().await?;
        Ok(payload.clone())
    }
    async fn abort(&mut self) -> Result<(), Self::Error> {
        self.two_cleanup_requests().await
    }
    async fn cleanup_after_delivery(&mut self) -> Result<(), Self::Error> {
        self.two_cleanup_requests().await
    }
    fn classify_error(&self, _: DrafterOperation, _: &Self::Error) -> DrafterErrorDisposition {
        panic!("synthetic second request cannot return a backend error to the worker")
    }
}

async fn check_two_cleanup_timeout(explicit_abort: bool, second_started: bool) {
    let queue = OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 16,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap();
    queue
        .handle()
        .set_class_limits(OutboundClassLimits {
            global: vec![OutboundClassWindowLimit::new(
                OutboundClass::new(class::MESSAGE_MUTATION),
                if second_started { 2 } else { 1 },
                Duration::from_secs(60),
            )],
            chat: Vec::new(),
        })
        .await
        .unwrap();
    let journal = Arc::new(TwoRequestCleanupJournal::default());
    let observer = Arc::new(Observer::default());
    let (owner, sink) = Drafter::snapshots_with_observer(
        TwoRequestCleanupBackend { context: None, journal: journal.clone() },
        DrafterOutboundLimiter::new(queue.clone()),
        DraftConfig {
            request_timeout: Duration::from_millis(40),
            terminal_timeout: Duration::from_secs(1),
            ..DraftConfig::default()
        },
        observer.clone(),
    )
    .unwrap();
    sink.push("preview".to_owned()).unwrap();
    owner.flush().await.unwrap();
    let (sender, events) = std::sync::mpsc::channel();
    queue.handle().set_observer(Arc::new(CompletionObserver(sender)));
    assert!(queue.handle().snapshot().await.is_some());
    let mut terminal = Box::pin(async move {
        if explicit_abort {
            assert!(matches!(owner.abort().await, Err(DraftAbortError::RequestTimeout)));
        } else {
            assert_eq!(owner.finish("primary".to_owned()).await.unwrap(), "primary");
        }
    });
    assert!(futures::poll!(&mut terminal).is_pending());
    let mut reached = false;
    let expected_counts = if second_started { (0, 1) } else { (1, 0) };
    for _ in 0..256 {
        let snapshot = queue.handle().snapshot().await.unwrap();
        if journal.confirmed.load(Ordering::SeqCst) == 1
            && journal.started.load(Ordering::SeqCst) == if second_started { 2 } else { 1 }
            && (snapshot.pending, snapshot.in_flight) == expected_counts
        {
            reached = true;
            break;
        }
        tokio::task::yield_now().await;
    }
    assert!(reached, "second request did not reach actual pending/started queue cut");
    tokio::time::advance(Duration::from_millis(41)).await;
    terminal.await;
    assert_eq!(journal.confirmed.load(Ordering::SeqCst), 1);
    assert_eq!(journal.started.load(Ordering::SeqCst), if second_started { 2 } else { 1 });
    let snapshot = queue.handle().snapshot().await.unwrap();
    assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
    let outcomes = completions(&queue, events).await;
    let successes = 1 + usize::from(!explicit_abort);
    assert_eq!(outcomes.len(), successes + usize::from(second_started));
    assert!(outcomes[..successes].iter().all(|v| *v == OutboundCompletion::Success));
    let actual = observer.cleanup.lock().unwrap().clone();
    assert_eq!(observer.metrics.snapshot().cleanup_failures, 1);
    let mut expected = Vec::new();
    if explicit_abort {
        // Abort is the existing lifecycle prefix, before cleanup admission.
        expected.push((DrafterEventKind::Abort, None));
    }
    if second_started {
        assert!(matches!(
            outcomes.last(),
            Some(OutboundCompletion::Failed | OutboundCompletion::CancelledAfterGrant)
        ));
        let disposition = DrafterErrorDisposition {
            class: DrafterErrorClass::Ambiguous,
            delivery: DeliveryCertainty::Unknown,
        };
        expected.extend([
            (DrafterEventKind::BackendTimeout, Some(disposition)),
            (DrafterEventKind::CleanupError, Some(disposition)),
        ]);
    } else {
        // The only started callback was acknowledged. No uncertain effect
        // can be inferred from the queued second permit acquisition.
        assert!(
            !actual.iter().any(|(kind, disposition)| *kind == DrafterEventKind::BackendTimeout
                || disposition.is_some_and(|d| d.delivery == DeliveryCertainty::Unknown)),
            "never-started followup cleanup reported an unknown remote effect: {actual:?}"
        );
        expected.extend([
            (DrafterEventKind::OperationDeadlineExceeded, None),
            (DrafterEventKind::CleanupError, None),
        ]);
    }
    assert_eq!(actual, expected);
}

#[tokio::test(start_paused = true)]
async fn multi_request_abort_timeout_distinguishes_followup_admission_from_started() {
    for second_started in [false, true] {
        check_two_cleanup_timeout(true, second_started).await;
    }
}

#[tokio::test(start_paused = true)]
async fn multi_request_success_cleanup_timeout_distinguishes_followup_admission_from_started() {
    for second_started in [false, true] {
        check_two_cleanup_timeout(false, second_started).await;
    }
}

// Deadline/ready-permit coordinate: the public worker is held either at
// initial cleanup admission (real granted permit) or before repolling an
// already enqueued followup context.execute. Both are ordinary cooperative
// local callbacks. Only the test controls virtual clock and readiness;
// no external API or credentials are involved.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DeadlineTieStage {
    Initial,
    Followup,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DeadlineTieRoute {
    CommitAccepted,
    CommitRejected,
    FinishAccepted,
    FinishRejected,
    Abort,
}

#[derive(Default)]
struct DeadlineTieJournal {
    cleanup_origin: Mutex<Option<tokio::time::Instant>>,
    held: tokio::sync::Notify,
    release: tokio::sync::Notify,
    backend_cleanup: AtomicUsize,
    callbacks: AtomicUsize,
    confirmed: AtomicUsize,
}

struct DeadlineTieLimiter {
    base: DrafterOutboundLimiter,
    journal: Arc<DeadlineTieJournal>,
    stage: DeadlineTieStage,
}

impl DrafterRateLimiter for DeadlineTieLimiter {
    async fn acquire(
        &self,
        key: DrafterRateLimitKey,
        priority: DrafterPriority,
        class: DrafterRequestClass,
    ) -> Result<DrafterPermit, DrafterAcquireError> {
        let cleanup =
            priority == DrafterPriority::ChangedPreview && class == DrafterRequestClass::Mutation;
        if cleanup {
            let previous =
                self.journal.cleanup_origin.lock().unwrap().replace(tokio::time::Instant::now());
            assert!(previous.is_none(), "one initial cleanup acquisition");
        }
        let permit = self.base.acquire(key, priority, class).await?;
        if cleanup && self.stage == DeadlineTieStage::Initial {
            // Real granted permit is held, not a mock of a grant result.
            self.journal.held.notify_one();
            self.journal.release.notified().await;
        }
        Ok(permit)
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

struct DeadlineTieBackend {
    context: Option<DrafterRequestContext>,
    journal: Arc<DeadlineTieJournal>,
    stage: DeadlineTieStage,
    rejected: bool,
}

impl DeadlineTieBackend {
    async fn primary(&mut self, payload: &str) -> Result<String, DrafterRequestError> {
        let rejected = self.rejected;
        self.context
            .take()
            .expect("actual primary context")
            .execute(DrafterRequestClass::Send, || async move {
                if rejected {
                    Err(RequestError::Api(ApiError::ChatNotFound))
                } else {
                    Ok(payload.to_owned())
                }
            })
            .await
    }

    async fn cleanup(&mut self) -> Result<(), DrafterRequestError> {
        self.journal.backend_cleanup.fetch_add(1, Ordering::SeqCst);
        let mut context = self.context.take().expect("actual cleanup context");
        let journal = self.journal.clone();
        context
            .execute(DrafterRequestClass::Mutation, || {
                // Count at callback invocation, not merely when async body is
                // polled. This is the boundary at which external effects become
                // possible in a real backend.
                journal.callbacks.fetch_add(1, Ordering::SeqCst);
                async {
                    journal.confirmed.fetch_add(1, Ordering::SeqCst);
                    Ok(())
                }
            })
            .await?;
        if self.stage == DeadlineTieStage::Followup {
            let journal = self.journal.clone();
            let mut second = Box::pin(context.execute(DrafterRequestClass::Mutation, || {
                journal.callbacks.fetch_add(1, Ordering::SeqCst);
                async {
                    journal.confirmed.fetch_add(1, Ordering::SeqCst);
                    Ok(())
                }
            }));
            // Actual queue actor receives this later request. Hold its
            // future after its first Pending poll; the queue can now grant
            // without the worker repolling and starting the callback.
            assert!(futures::poll!(second.as_mut()).is_pending());
            self.journal.held.notify_one();
            self.journal.release.notified().await;
            second.await?;
        }
        Ok(())
    }
}

impl DrafterBackend for DeadlineTieBackend {
    type Preview = String;
    type Final = String;
    type SegmentOutput = String;
    type Output = String;
    type Error = DrafterRequestError;

    fn capabilities(&self) -> DrafterCapabilities {
        DrafterCapabilities {
            mode: DrafterMode::EditInPlace,
            expires_without_refresh: false,
            supports_draft_thinking: false,
            supports_rich_preview: false,
        }
    }

    fn supports_request_scheduler(&self) -> bool {
        true
    }
    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        self.context = context;
    }
    fn first_request_class(&self, operation: DrafterOperation) -> DrafterRequestClass {
        if operation == DrafterOperation::Cleanup {
            DrafterRequestClass::Mutation
        } else {
            DrafterRequestClass::Send
        }
    }
    fn abort_request_possible(&self) -> bool {
        true
    }
    fn cleanup_after_delivery_possible(&self) -> bool {
        true
    }

    async fn update(&mut self, _: String) -> Result<PreviewAck, Self::Error> {
        panic!("no preview expected in terminal-only deadline tie test")
    }
    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.primary(payload).await
    }
    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.primary(payload).await
    }
    async fn abort(&mut self) -> Result<(), Self::Error> {
        self.cleanup().await
    }
    async fn cleanup_after_delivery(&mut self) -> Result<(), Self::Error> {
        self.cleanup().await
    }
    fn is_request_timeout(&self, error: &Self::Error) -> bool {
        matches!(error, DrafterRequestError::Timeout)
    }
    fn classify_error(&self, _: DrafterOperation, error: &Self::Error) -> DrafterErrorDisposition {
        match error {
            DrafterRequestError::Inner(RequestError::Api(ApiError::ChatNotFound)) => {
                DrafterErrorDisposition {
                    class: DrafterErrorClass::Permanent,
                    delivery: DeliveryCertainty::Rejected,
                }
            }
            DrafterRequestError::Timeout => DrafterErrorDisposition {
                class: DrafterErrorClass::Ambiguous,
                delivery: DeliveryCertainty::Unknown,
            },
            other => panic!("unexpected local synthetic error: {other:?}"),
        }
    }
}

async fn check_cleanup_ready_deadline_tie(
    stage: DeadlineTieStage,
    route: DeadlineTieRoute,
    release_at_ms: u64,
) {
    const DEADLINE: Duration = Duration::from_millis(40);
    let initial_time = tokio::time::Instant::now();
    let queue = OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 16,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap();
    let (sender, events) = std::sync::mpsc::channel();
    queue.handle().set_observer(Arc::new(CompletionObserver(sender)));
    assert!(queue.handle().snapshot().await.is_some());
    let journal = Arc::new(DeadlineTieJournal::default());
    let observer = Arc::new(Observer::default());
    let rejected =
        matches!(route, DeadlineTieRoute::CommitRejected | DeadlineTieRoute::FinishRejected);
    let backend = DeadlineTieBackend { context: None, journal: journal.clone(), stage, rejected };
    let limiter = DeadlineTieLimiter {
        base: DrafterOutboundLimiter::new(queue.clone()),
        journal: journal.clone(),
        stage,
    };
    let (mut owner, _sink) = Drafter::snapshots_with_observer(
        backend,
        limiter,
        DraftConfig {
            request_timeout: DEADLINE,
            terminal_timeout: Duration::from_secs(1),
            terminal_retry_budget: 0,
            ..DraftConfig::default()
        },
        observer.clone(),
    )
    .unwrap();
    let mut terminal = Box::pin(async move {
        match route {
            DeadlineTieRoute::CommitAccepted | DeadlineTieRoute::CommitRejected => {
                commit_result(owner.commit_segment("payload".to_owned()).await)
            }
            DeadlineTieRoute::FinishAccepted | DeadlineTieRoute::FinishRejected => {
                finish_result(owner.finish("payload".to_owned()).await)
            }
            DeadlineTieRoute::Abort => abort_result(owner.abort().await),
        }
    });
    assert!(futures::poll!(terminal.as_mut()).is_pending());
    // Actual gate signal is emitted by the granted custom limiter or the
    // manually held followup future. Wall-only failure watchdog does not
    // advance the paused clock; successful synchronization is real Notify.
    let (watchdog, mut expired) = tokio::sync::oneshot::channel::<()>();
    let (cancel, done) = std::sync::mpsc::channel::<()>();
    let watchdog_thread = std::thread::spawn(move || {
        if matches!(
            done.recv_timeout(Duration::from_secs(3)),
            Err(std::sync::mpsc::RecvTimeoutError::Timeout)
        ) {
            let _ = watchdog.send(());
        }
    });
    tokio::select! {
        biased;
        _ = journal.held.notified() => {},
        _ = &mut expired => panic!("actual cleanup readiness gate absent"),
    }
    let _ = cancel.send(());
    watchdog_thread.join().unwrap();
    // Require the real scheduler grant, not just future enqueue. The
    // actor snapshot itself is the asynchronous barrier; no arbitrary
    // sleeps/clock increments to make this predicate hold.
    let snapshot = queue.handle().snapshot().await.unwrap();
    assert_eq!(
        (snapshot.pending, snapshot.in_flight),
        (0, 1),
        "both cases must hold a real unconsumed granted permit"
    );
    let prior = usize::from(stage == DeadlineTieStage::Followup);
    assert_eq!(journal.callbacks.load(Ordering::SeqCst), prior);
    assert_eq!(journal.confirmed.load(Ordering::SeqCst), prior);
    assert_eq!(journal.backend_cleanup.load(Ordering::SeqCst), prior);
    let origin = journal.cleanup_origin.lock().unwrap().expect("actual initial acquire time");
    assert_eq!(origin, initial_time, "no hidden advance before readiness cut");
    let release_at = Duration::from_millis(release_at_ms);
    // Current-thread runtime: first poll of explicit advance sets the
    // clock before yielding. Release the real held gate in this same
    // synchronous poll, before the worker can run. At the exact/late
    // boundary the permit and deadline are ready together.
    let mut advance = Box::pin(tokio::time::advance(release_at));
    assert!(futures::poll!(advance.as_mut()).is_pending());
    assert_eq!(tokio::time::Instant::now(), origin + release_at);
    journal.release.notify_one();
    advance.await;
    let outcome = terminal.await;
    let expired = release_at >= DEADLINE;
    let allowed = !expired;
    let actual_callbacks = journal.callbacks.load(Ordering::SeqCst);
    assert_eq!(
        actual_callbacks,
        prior + usize::from(allowed),
        "cleanup callback must not begin at or after enclosing deadline: {stage:?} {route:?} \
         release={release_at_ms}ms"
    );
    assert_eq!(journal.confirmed.load(Ordering::SeqCst), actual_callbacks);
    assert_eq!(
        journal.backend_cleanup.load(Ordering::SeqCst),
        usize::from(stage == DeadlineTieStage::Followup || allowed)
    );
    let expected_outcome = match route {
        DeadlineTieRoute::CommitAccepted | DeadlineTieRoute::FinishAccepted => "Ok",
        DeadlineTieRoute::CommitRejected | DeadlineTieRoute::FinishRejected => {
            "Backend:Permanent:Rejected"
        }
        DeadlineTieRoute::Abort if expired => "RequestTimeout",
        DeadlineTieRoute::Abort => "Ok",
    };
    assert_eq!(outcome, expected_outcome, "primary/abort public result");
    let mut expected = Vec::new();
    if route != DeadlineTieRoute::Abort {
        expected.push(if rejected {
            OutboundCompletion::Failed
        } else {
            OutboundCompletion::Success
        });
    }
    if stage == DeadlineTieStage::Followup {
        expected.push(OutboundCompletion::Success);
    }
    expected.push(if expired {
        OutboundCompletion::NoRequest
    } else {
        OutboundCompletion::Success
    });
    let snapshot = queue.handle().snapshot().await.unwrap();
    assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
    assert_eq!(
        completions(&queue, events).await,
        expected,
        "unused granted permit must refund exactly once"
    );
    let mut expected_events = Vec::new();
    if route == DeadlineTieRoute::Abort {
        expected_events.push((DrafterEventKind::Abort, None));
    }
    if expired {
        expected_events.extend([
            (DrafterEventKind::OperationDeadlineExceeded, None),
            (DrafterEventKind::CleanupError, None),
        ]);
    }
    assert_eq!(
        *observer.cleanup.lock().unwrap(),
        expected_events,
        "pre-request deadline must not invent uncertain backend delivery"
    );
    assert_eq!(observer.metrics.snapshot().cleanup_failures, u64::from(expired));
}

async fn deadline_tie_routes(stage: DeadlineTieStage, release_at: u64) {
    for route in [
        DeadlineTieRoute::CommitAccepted,
        DeadlineTieRoute::CommitRejected,
        DeadlineTieRoute::FinishAccepted,
        DeadlineTieRoute::FinishRejected,
        DeadlineTieRoute::Abort,
    ] {
        check_cleanup_ready_deadline_tie(stage, route, release_at).await;
    }
}

#[tokio::test(start_paused = true)]
async fn cleanup_initial_ready_permit_at_deadline_never_invokes_backend() {
    deadline_tie_routes(DeadlineTieStage::Initial, 40).await;
}

#[tokio::test(start_paused = true)]
async fn cleanup_followup_ready_permit_at_deadline_never_invokes_callback() {
    deadline_tie_routes(DeadlineTieStage::Followup, 40).await;
}

#[tokio::test(start_paused = true)]
async fn cleanup_ready_permits_just_before_deadline_can_execute() {
    for stage in [DeadlineTieStage::Initial, DeadlineTieStage::Followup] {
        deadline_tie_routes(stage, 39).await;
    }
}

#[tokio::test(start_paused = true)]
async fn cleanup_ready_permits_after_deadline_never_invoke_callbacks() {
    for stage in [DeadlineTieStage::Initial, DeadlineTieStage::Followup] {
        deadline_tie_routes(stage, 41).await;
    }
}

// Standard best-effort cleanup backends can store a typed timeout and
// return Ok. This control gates before a later acquire (no permit yet),
// so the expired start must return the local Timeout immediately instead
// of inventing an unknown remote effect through the stored failure path.
struct StoredDeadlineBackend {
    inner: DeadlineTieBackend,
    prior_unknown: bool,
    stored: Arc<AtomicUsize>,
    taken: Arc<AtomicUsize>,
    failure: Option<CleanupFailure<DrafterRequestError>>,
}

impl StoredDeadlineBackend {
    async fn stored_cleanup(&mut self) -> Result<(), DrafterRequestError> {
        let journal = self.inner.journal.clone();
        let mut context = self.inner.context.take().expect("actual cleanup context");
        journal.backend_cleanup.fetch_add(1, Ordering::SeqCst);
        let prior_unknown = self.prior_unknown;
        let first = context
            .execute(DrafterRequestClass::Mutation, || {
                journal.callbacks.fetch_add(1, Ordering::SeqCst);
                async {
                    if prior_unknown {
                        Err(RequestError::Api(ApiError::ServerFailure(500)))
                    } else {
                        journal.confirmed.fetch_add(1, Ordering::SeqCst);
                        Ok(())
                    }
                }
            })
            .await;
        if prior_unknown {
            assert!(matches!(
                first,
                Err(DrafterRequestError::Inner(RequestError::Api(ApiError::ServerFailure(500))))
            ));
        } else {
            first.unwrap();
        }
        // This cut intentionally contains no later queued/granted permit.
        // On expiry the backend must receive a typed local refusal without
        // ever starting or acquiring the followup.
        journal.held.notify_one();
        journal.release.notified().await;
        let second = context
            .execute(DrafterRequestClass::Mutation, || {
                journal.callbacks.fetch_add(1, Ordering::SeqCst);
                async {
                    journal.confirmed.fetch_add(1, Ordering::SeqCst);
                    Ok(())
                }
            })
            .await;
        if let Err(error) = second {
            self.stored.fetch_add(1, Ordering::SeqCst);
            self.failure = Some(CleanupFailure { message_id: MessageId(17), error });
        }
        // Real best-effort semantics: the primary result is unchanged.
        Ok(())
    }
}

impl DrafterBackend for StoredDeadlineBackend {
    type Preview = String;
    type Final = String;
    type SegmentOutput = String;
    type Output = String;
    type Error = DrafterRequestError;

    fn capabilities(&self) -> DrafterCapabilities {
        self.inner.capabilities()
    }
    fn supports_request_scheduler(&self) -> bool {
        true
    }
    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        self.inner.context = context;
    }
    fn first_request_class(&self, operation: DrafterOperation) -> DrafterRequestClass {
        self.inner.first_request_class(operation)
    }
    fn abort_request_possible(&self) -> bool {
        true
    }
    fn cleanup_after_delivery_possible(&self) -> bool {
        true
    }
    async fn update(&mut self, _: String) -> Result<PreviewAck, Self::Error> {
        panic!("no preview expected in stored-deadline test")
    }
    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.inner.primary(payload).await
    }
    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.inner.primary(payload).await
    }
    async fn abort(&mut self) -> Result<(), Self::Error> {
        self.stored_cleanup().await
    }
    async fn cleanup_after_delivery(&mut self) -> Result<(), Self::Error> {
        self.stored_cleanup().await
    }
    fn is_request_timeout(&self, error: &Self::Error) -> bool {
        matches!(error, DrafterRequestError::Timeout)
    }
    fn classify_error(
        &self,
        operation: DrafterOperation,
        error: &Self::Error,
    ) -> DrafterErrorDisposition {
        self.inner.classify_error(operation, error)
    }
    fn take_cleanup_failure(&mut self) -> Option<CleanupFailure<Self::Error>> {
        let failure = self.failure.take();
        if failure.is_some() {
            self.taken.fetch_add(1, Ordering::SeqCst);
        }
        failure
    }
}

async fn check_stored_deadline_before_followup_acquire(
    route: DeadlineTieRoute,
    prior_unknown: bool,
) {
    const DEADLINE: Duration = Duration::from_millis(40);
    let initial_time = tokio::time::Instant::now();
    let queue = OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 16,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap();
    let (sender, events) = std::sync::mpsc::channel();
    queue.handle().set_observer(Arc::new(CompletionObserver(sender)));
    assert!(queue.handle().snapshot().await.is_some());
    let journal = Arc::new(DeadlineTieJournal::default());
    let observer = Arc::new(Observer::default());
    let stored = Arc::new(AtomicUsize::new(0));
    let taken = Arc::new(AtomicUsize::new(0));
    let rejected =
        matches!(route, DeadlineTieRoute::CommitRejected | DeadlineTieRoute::FinishRejected);
    let backend = StoredDeadlineBackend {
        inner: DeadlineTieBackend {
            context: None,
            journal: journal.clone(),
            stage: DeadlineTieStage::Followup,
            rejected,
        },
        prior_unknown,
        stored: stored.clone(),
        taken: taken.clone(),
        failure: None,
    };
    let limiter = DeadlineTieLimiter {
        base: DrafterOutboundLimiter::new(queue.clone()),
        journal: journal.clone(),
        stage: DeadlineTieStage::Followup,
    };
    let (mut owner, _sink) = Drafter::snapshots_with_observer(
        backend,
        limiter,
        DraftConfig {
            request_timeout: DEADLINE,
            terminal_timeout: Duration::from_secs(1),
            terminal_retry_budget: 0,
            ..DraftConfig::default()
        },
        observer.clone(),
    )
    .unwrap();
    let mut terminal = Box::pin(async move {
        match route {
            DeadlineTieRoute::CommitAccepted | DeadlineTieRoute::CommitRejected => {
                commit_result(owner.commit_segment("payload".to_owned()).await)
            }
            DeadlineTieRoute::FinishAccepted | DeadlineTieRoute::FinishRejected => {
                finish_result(owner.finish("payload".to_owned()).await)
            }
            DeadlineTieRoute::Abort => abort_result(owner.abort().await),
        }
    });
    assert!(futures::poll!(terminal.as_mut()).is_pending());
    let (watchdog, mut expired) = tokio::sync::oneshot::channel::<()>();
    let (cancel, done) = std::sync::mpsc::channel::<()>();
    let watchdog_thread = std::thread::spawn(move || {
        if matches!(
            done.recv_timeout(Duration::from_secs(3)),
            Err(std::sync::mpsc::RecvTimeoutError::Timeout)
        ) {
            let _ = watchdog.send(());
        }
    });
    tokio::select! {
        biased;
        _ = journal.held.notified() => {},
        _ = &mut expired => panic!("actual pre-followup readiness gate absent"),
    }
    let _ = cancel.send(());
    watchdog_thread.join().unwrap();
    let snapshot = queue.handle().snapshot().await.unwrap();
    assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0), "no second permit exists");
    assert_eq!(journal.callbacks.load(Ordering::SeqCst), 1);
    assert_eq!(journal.confirmed.load(Ordering::SeqCst), usize::from(!prior_unknown));
    let origin = journal.cleanup_origin.lock().unwrap().expect("actual cleanup entry");
    assert_eq!(origin, initial_time);
    let mut advance = Box::pin(tokio::time::advance(DEADLINE));
    assert!(futures::poll!(advance.as_mut()).is_pending());
    assert_eq!(tokio::time::Instant::now(), origin + DEADLINE);
    journal.release.notify_one();
    advance.await;
    let outcome = terminal.await;
    assert_eq!(
        stored.load(Ordering::SeqCst),
        1,
        "expired pre-acquire callback must return stored typed timeout without queueing"
    );
    assert_eq!(taken.load(Ordering::SeqCst), 1, "actual worker consumed stored timeout once");
    assert_eq!(journal.callbacks.load(Ordering::SeqCst), 1);
    assert_eq!(journal.confirmed.load(Ordering::SeqCst), usize::from(!prior_unknown));
    assert_eq!(journal.backend_cleanup.load(Ordering::SeqCst), 1);
    let expected_outcome = if rejected { "Backend:Permanent:Rejected" } else { "Ok" };
    assert_eq!(outcome, expected_outcome, "best-effort/stored failure preserves public result");
    let mut expected = Vec::new();
    if route != DeadlineTieRoute::Abort {
        expected.push(if rejected {
            OutboundCompletion::Failed
        } else {
            OutboundCompletion::Success
        });
    }
    expected.push(if prior_unknown {
        OutboundCompletion::Failed
    } else {
        OutboundCompletion::Success
    });
    let snapshot = queue.handle().snapshot().await.unwrap();
    assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
    assert_eq!(
        completions(&queue, events).await,
        expected,
        "no owned followup permit, no invented refund"
    );
    let mut expected_events = Vec::new();
    if route == DeadlineTieRoute::Abort {
        expected_events.push((DrafterEventKind::Abort, None));
    }
    if prior_unknown {
        let disposition = DrafterErrorDisposition {
            class: DrafterErrorClass::Ambiguous,
            delivery: DeliveryCertainty::Unknown,
        };
        expected_events.extend([
            (DrafterEventKind::BackendTimeout, Some(disposition)),
            (DrafterEventKind::CleanupError, Some(disposition)),
        ]);
    } else {
        expected_events.extend([
            (DrafterEventKind::OperationDeadlineExceeded, None),
            (DrafterEventKind::CleanupError, None),
        ]);
    }
    assert_eq!(
        *observer.cleanup.lock().unwrap(),
        expected_events,
        "stored local deadline must preserve earlier uncertainty and not invent new uncertainty"
    );
    assert_eq!(observer.metrics.snapshot().cleanup_failures, 1, "stored timeout counted once");
}

#[tokio::test(start_paused = true)]
async fn stored_pre_request_deadline_is_local_after_resolved_cleanup() {
    for route in [
        DeadlineTieRoute::CommitRejected,
        DeadlineTieRoute::FinishAccepted,
        DeadlineTieRoute::Abort,
    ] {
        check_stored_deadline_before_followup_acquire(route, false).await;
    }
}

#[tokio::test(start_paused = true)]
async fn stored_pre_request_deadline_retains_prior_unresolved_cleanup() {
    for route in [
        DeadlineTieRoute::CommitRejected,
        DeadlineTieRoute::FinishAccepted,
        DeadlineTieRoute::Abort,
    ] {
        check_stored_deadline_before_followup_acquire(route, true).await;
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum PrimaryDeadlinePrior {
    None,
    Rejected,
    Uncertain,
    Acknowledged,
    RetryRejected,
}

#[derive(Default)]
struct PrimaryDeadlineObserver {
    events: Mutex<Vec<(DrafterEventKind, Option<DrafterErrorDisposition>)>>,
}

impl DrafterObserver for PrimaryDeadlineObserver {
    fn record(&self, event: DrafterEvent) {
        if matches!(
            event.operation,
            Some(DrafterOperation::SegmentCommit | DrafterOperation::Final)
        ) {
            self.events.lock().unwrap().push((event.kind, None));
        }
    }

    fn record_error(&self, error: DrafterErrorEvent) {
        if matches!(
            error.event.operation,
            Some(DrafterOperation::SegmentCommit | DrafterOperation::Final)
        ) {
            self.events.lock().unwrap().push((error.event.kind, Some(error.disposition)));
        }
    }
}

struct PrimaryDeadlineBackend {
    inner: DeadlineTieBackend,
    prior: PrimaryDeadlinePrior,
    callbacks: Arc<AtomicUsize>,
    attempts: usize,
}

impl PrimaryDeadlineBackend {
    async fn terminal(&mut self, payload: &str) -> Result<String, DrafterRequestError> {
        self.attempts += 1;
        let mut context = self.inner.context.take().expect("actual terminal context");
        let callbacks = self.callbacks.clone();
        let prior = self.prior;
        if prior == PrimaryDeadlinePrior::RetryRejected && self.attempts == 1 {
            return context
                .execute(DrafterRequestClass::Send, || {
                    callbacks.fetch_add(1, Ordering::SeqCst);
                    async {
                        Err(RequestError::RetryAfter(telorite::types::Seconds::from_seconds(0)))
                    }
                })
                .await;
        }
        let followup = matches!(
            prior,
            PrimaryDeadlinePrior::Rejected
                | PrimaryDeadlinePrior::Uncertain
                | PrimaryDeadlinePrior::Acknowledged
        );
        if followup {
            let first = context
                .execute(DrafterRequestClass::Send, || {
                    callbacks.fetch_add(1, Ordering::SeqCst);
                    async {
                        match prior {
                            PrimaryDeadlinePrior::Rejected => {
                                Err(RequestError::Api(ApiError::ChatNotFound))
                            }
                            PrimaryDeadlinePrior::Uncertain => {
                                Err(RequestError::Api(ApiError::ServerFailure(500)))
                            }
                            PrimaryDeadlinePrior::Acknowledged => Ok(()),
                            _ => unreachable!(),
                        }
                    }
                })
                .await;
            assert_eq!(first.is_ok(), prior == PrimaryDeadlinePrior::Acknowledged);
        }
        let journal = self.inner.journal.clone();
        let mut second = Box::pin(context.execute(DrafterRequestClass::Send, || {
            callbacks.fetch_add(1, Ordering::SeqCst);
            async { Ok(payload.to_owned()) }
        }));
        if followup {
            // Let the real actor grant the followup, but hold the actual future
            // after its first Pending poll until the synchronized cutoff.
            assert!(futures::poll!(second.as_mut()).is_pending());
        }
        journal.held.notify_one();
        journal.release.notified().await;
        second.await
    }
}

impl DrafterBackend for PrimaryDeadlineBackend {
    type Preview = String;
    type Final = String;
    type SegmentOutput = String;
    type Output = String;
    type Error = DrafterRequestError;

    fn capabilities(&self) -> DrafterCapabilities {
        self.inner.capabilities()
    }
    fn supports_request_scheduler(&self) -> bool {
        true
    }
    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        self.inner.set_request_context(context);
    }
    fn first_request_class(&self, operation: DrafterOperation) -> DrafterRequestClass {
        self.inner.first_request_class(operation)
    }
    fn abort_request_possible(&self) -> bool {
        true
    }
    fn cleanup_after_delivery_possible(&self) -> bool {
        true
    }
    async fn update(&mut self, _: String) -> Result<PreviewAck, Self::Error> {
        panic!("no preview expected in primary deadline test")
    }
    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.terminal(payload).await
    }
    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.terminal(payload).await
    }
    async fn abort(&mut self) -> Result<(), Self::Error> {
        self.inner.cleanup().await
    }
    async fn cleanup_after_delivery(&mut self) -> Result<(), Self::Error> {
        self.inner.cleanup().await
    }
    fn is_request_timeout(&self, error: &Self::Error) -> bool {
        self.inner.is_request_timeout(error)
    }
    fn classify_error(
        &self,
        operation: DrafterOperation,
        error: &Self::Error,
    ) -> DrafterErrorDisposition {
        match error {
            DrafterRequestError::Inner(RequestError::RetryAfter(_)) => DrafterErrorDisposition {
                class: DrafterErrorClass::RetryAfter {
                    delay: Duration::ZERO,
                    scope: DrafterRateLimitScope::Global,
                },
                delivery: DeliveryCertainty::Rejected,
            },
            _ => self.inner.classify_error(operation, error),
        }
    }
}

async fn primary_deadline_cut(commit: bool, prior: PrimaryDeadlinePrior, release_at: u64) {
    const DEADLINE: Duration = Duration::from_millis(40);
    let initial = tokio::time::Instant::now();
    let queue = OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 16,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap();
    let (sender, events) = std::sync::mpsc::channel();
    queue.handle().set_observer(Arc::new(CompletionObserver(sender)));
    assert!(queue.handle().snapshot().await.is_some());
    let journal = Arc::new(DeadlineTieJournal::default());
    let callbacks = Arc::new(AtomicUsize::new(0));
    let observer = Arc::new(PrimaryDeadlineObserver::default());
    let backend = PrimaryDeadlineBackend {
        inner: DeadlineTieBackend {
            context: None,
            journal: journal.clone(),
            stage: DeadlineTieStage::Initial,
            rejected: false,
        },
        prior,
        callbacks: callbacks.clone(),
        attempts: 0,
    };
    let (mut owner, _sink) = Drafter::snapshots_with_observer(
        backend,
        DrafterOutboundLimiter::new(queue.clone()),
        DraftConfig {
            request_timeout: Duration::from_secs(1),
            terminal_timeout: DEADLINE,
            terminal_retry_budget: 1,
            ..DraftConfig::default()
        },
        observer.clone(),
    )
    .unwrap();
    let mut result = Box::pin(async move {
        if commit {
            match owner.commit_segment("payload".to_owned()).await {
                Ok(value) => {
                    assert_eq!(value, "payload");
                    None
                }
                Err(DraftCommitError::DeadlineExceeded { delivery }) => {
                    Some(("deadline", delivery))
                }
                Err(DraftCommitError::RequestTimeout { delivery }) => Some(("request", delivery)),
                other => panic!("unexpected commit result: {other:?}"),
            }
        } else {
            match owner.finish("payload".to_owned()).await {
                Ok(value) => {
                    assert_eq!(value, "payload");
                    None
                }
                Err(DraftFinishError::DeadlineExceeded { delivery }) => {
                    Some(("deadline", delivery))
                }
                Err(DraftFinishError::RequestTimeout { delivery }) => Some(("request", delivery)),
                other => panic!("unexpected finish result: {other:?}"),
            }
        }
    });
    assert!(futures::poll!(result.as_mut()).is_pending());
    let (watchdog, mut expired) = tokio::sync::oneshot::channel::<()>();
    let (cancel, done) = std::sync::mpsc::channel::<()>();
    let watchdog_thread = std::thread::spawn(move || {
        if matches!(
            done.recv_timeout(Duration::from_secs(3)),
            Err(std::sync::mpsc::RecvTimeoutError::Timeout)
        ) {
            let _ = watchdog.send(());
        }
    });
    tokio::select! {
        biased;
        _ = journal.held.notified() => {},
        _ = &mut expired => panic!("actual primary callback readiness gate absent"),
    }
    let _ = cancel.send(());
    watchdog_thread.join().unwrap();
    let snapshot = queue.handle().snapshot().await.unwrap();
    assert_eq!((snapshot.pending, snapshot.in_flight), (0, 1));
    let earlier = usize::from(prior != PrimaryDeadlinePrior::None);
    assert_eq!(callbacks.load(Ordering::SeqCst), earlier);
    assert_eq!(tokio::time::Instant::now(), initial, "no hidden advance");
    let mut advance = Box::pin(tokio::time::advance(Duration::from_millis(release_at)));
    assert!(futures::poll!(advance.as_mut()).is_pending());
    assert_eq!(tokio::time::Instant::now(), initial + Duration::from_millis(release_at));
    journal.release.notify_one();
    advance.await;
    let actual = result.await;
    let expired = Duration::from_millis(release_at) >= DEADLINE;
    assert_eq!(
        callbacks.load(Ordering::SeqCst),
        earlier + usize::from(!expired),
        "primary callback cannot start at/after enclosing cutoff"
    );
    let expected_delivery = match prior {
        PrimaryDeadlinePrior::None => DeliveryCertainty::NotAttempted,
        PrimaryDeadlinePrior::Rejected | PrimaryDeadlinePrior::RetryRejected => {
            DeliveryCertainty::Rejected
        }
        PrimaryDeadlinePrior::Uncertain | PrimaryDeadlinePrior::Acknowledged => {
            DeliveryCertainty::Unknown
        }
    };
    let cleanup = !expired || expected_delivery != DeliveryCertainty::Unknown;
    assert_eq!(
        actual.map(|(_, delivery)| delivery),
        expired.then_some(expected_delivery),
        "primary cutoff must report observed delivery history"
    );
    // A denied callback is an enclosing deadline, not a per-request timeout.
    assert_eq!(
        actual.map(|(kind, _)| kind),
        expired.then_some("deadline"),
        "observed cutoff remains operation deadline rather than request timeout"
    );
    assert_eq!(
        journal.callbacks.load(Ordering::SeqCst),
        usize::from(cleanup),
        "cleanup depends on actual primary delivery certainty"
    );
    {
        let raw = observer.events.lock().unwrap();
        let timeouts = raw
            .iter()
            .filter(|(kind, _)| {
                matches!(
                    kind,
                    DrafterEventKind::OperationDeadlineExceeded | DrafterEventKind::BackendTimeout
                )
            })
            .copied()
            .collect::<Vec<_>>();
        assert_eq!(
            timeouts,
            if expired {
                vec![(
                    DrafterEventKind::OperationDeadlineExceeded,
                    Some(DrafterErrorDisposition {
                        class: DrafterErrorClass::Ambiguous,
                        delivery: expected_delivery,
                    }),
                )]
            } else {
                Vec::new()
            },
            "actual observer primary deadline disposition"
        );
    }
    let mut expected = Vec::new();
    match prior {
        PrimaryDeadlinePrior::None => {}
        PrimaryDeadlinePrior::Rejected | PrimaryDeadlinePrior::Uncertain => {
            expected.push(OutboundCompletion::Failed)
        }
        PrimaryDeadlinePrior::Acknowledged => expected.push(OutboundCompletion::Success),
        PrimaryDeadlinePrior::RetryRejected => expected.push(OutboundCompletion::RetryAfter {
            scope: telorite::outbound::OutboundScope::Global,
            duration: Duration::ZERO,
        }),
    }
    expected.push(if expired {
        OutboundCompletion::NoRequest
    } else {
        OutboundCompletion::Success
    });
    if cleanup {
        expected.push(OutboundCompletion::Success);
    }
    let snapshot = queue.handle().snapshot().await.unwrap();
    assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
    assert_eq!(
        completions(&queue, events).await,
        expected,
        "primary unused grant refunded exactly once"
    );
}

#[tokio::test(start_paused = true)]
async fn primary_deadline_first_callback_denial_is_not_attempted() {
    for commit in [true, false] {
        for release in [40, 41] {
            primary_deadline_cut(commit, PrimaryDeadlinePrior::None, release).await;
        }
    }
}

#[tokio::test(start_paused = true)]
async fn primary_deadline_rejected_history_survives_local_denial() {
    for commit in [true, false] {
        for prior in [PrimaryDeadlinePrior::Rejected, PrimaryDeadlinePrior::RetryRejected] {
            primary_deadline_cut(commit, prior, 40).await;
        }
    }
}

#[tokio::test(start_paused = true)]
async fn primary_deadline_prior_possible_effect_is_not_reclassified() {
    for commit in [true, false] {
        for prior in [PrimaryDeadlinePrior::Uncertain, PrimaryDeadlinePrior::Acknowledged] {
            primary_deadline_cut(commit, prior, 40).await;
        }
    }
}

#[tokio::test(start_paused = true)]
async fn primary_deadline_callback_just_before_cutoff_can_complete() {
    for commit in [true, false] {
        primary_deadline_cut(commit, PrimaryDeadlinePrior::None, 39).await;
    }
}

// Reuse the already qualified callback/permit/observer assertion helper.
// A successful backend acknowledgement before the cutoff is the public
// operation result; the worker does not infer a duplicate or rollback from
// internal subrequest history after the backend has returned success.
#[tokio::test(start_paused = true)]
async fn independent_primary_deadline_cartesian_terminal_history_boundary() {
    for commit in [true, false] {
        for prior in [
            PrimaryDeadlinePrior::None,
            PrimaryDeadlinePrior::Rejected,
            PrimaryDeadlinePrior::RetryRejected,
            PrimaryDeadlinePrior::Uncertain,
            PrimaryDeadlinePrior::Acknowledged,
        ] {
            for release_at in [39, 40, 41] {
                primary_deadline_cut(commit, prior, release_at).await;
                // This marker is emitted only after all actual runtime
                // assertions for this coordinate pass.
                let operation = if commit { "commit" } else { "finish" };
                println!("F11_TERMINAL_CUTOFF_CLASS\t{operation}/{prior:?}/{release_at}\ttrue");
            }
        }
    }
}
