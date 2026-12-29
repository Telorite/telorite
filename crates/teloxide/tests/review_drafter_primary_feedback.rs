#![cfg(feature = "drafter")]

use std::{
    num::NonZeroU32,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc, Mutex,
    },
    time::Duration,
};
use telorite::{
    drafter::{
        DeliveryCertainty, DraftCommitError, DraftConfig, DraftFinishError, DraftFlushError,
        Drafter, DrafterAcquireError, DrafterBackend, DrafterCapabilities, DrafterErrorClass,
        DrafterErrorDisposition, DrafterMetricsCollector, DrafterMode, DrafterOperation,
        DrafterOutboundLimiter, DrafterPermit, DrafterPriority, DrafterRateLimitKey,
        DrafterRateLimitScope, DrafterRateLimiter, DrafterRequestClass, DrafterRequestContext,
        DrafterRequestError, InProcessRateLimiter, PreviewAck,
    },
    outbound::{
        class, AgingPolicy, OutboundChatKey, OutboundClass, OutboundCompletion, OutboundEvent,
        OutboundEventKind, OutboundLimits, OutboundMetadata, OutboundObserver, OutboundPriority,
        OutboundQueue, OutboundScope, OutboundSettings,
    },
    types::Seconds,
    RequestError,
};
use tokio::time::{timeout, Instant};

const DELAY: Duration = Duration::from_secs(1);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Path {
    Preview,
    Refresh,
    Commit,
    Finish,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BackendProfile {
    Legacy,
    ContextExecuted,
    ContextUnused,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LimiterProfile {
    Local,
    QueueOwned,
    QueueOwnedHintFalse,
    QueueNonOwning,
}

struct SyntheticBackend {
    path: Path,
    profile: BackendProfile,
    context: Option<DrafterRequestContext>,
    primary_calls: Arc<AtomicUsize>,
    actual_requests: Arc<AtomicUsize>,
}

impl SyntheticBackend {
    async fn operation(&mut self, class: DrafterRequestClass) -> Result<(), DrafterRequestError> {
        let attempt = self.primary_calls.fetch_add(1, Ordering::Relaxed);
        let refused = self.path != Path::Refresh || attempt != 0;
        let result =
            if refused { Err(RequestError::RetryAfter(Seconds::from_seconds(1))) } else { Ok(()) };
        if self.profile == BackendProfile::ContextUnused {
            if let Some(context) = self.context.take() {
                context.cancel_unused().await;
            }
            return result.map_err(DrafterRequestError::Inner);
        }
        let requests = self.actual_requests.clone();
        if let Some(mut context) = self.context.take() {
            context
                .execute(class, || async move {
                    requests.fetch_add(1, Ordering::Relaxed);
                    result
                })
                .await
        } else {
            requests.fetch_add(1, Ordering::Relaxed);
            result.map_err(DrafterRequestError::Inner)
        }
    }
}

impl DrafterBackend for SyntheticBackend {
    type Preview = String;
    type Final = String;
    type SegmentOutput = String;
    type Output = String;
    type Error = DrafterRequestError;

    fn capabilities(&self) -> DrafterCapabilities {
        DrafterCapabilities {
            mode: DrafterMode::NativeDraft,
            expires_without_refresh: self.path == Path::Refresh,
            supports_draft_thinking: false,
            supports_rich_preview: false,
        }
    }

    fn first_request_class(&self, operation: DrafterOperation) -> DrafterRequestClass {
        if matches!(operation, DrafterOperation::Final | DrafterOperation::SegmentCommit) {
            DrafterRequestClass::Send
        } else {
            DrafterRequestClass::Mutation
        }
    }

    fn supports_request_scheduler(&self) -> bool {
        self.profile != BackendProfile::Legacy
    }

    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        self.context = context;
    }

    async fn update(&mut self, _: String) -> Result<PreviewAck, Self::Error> {
        self.operation(DrafterRequestClass::Mutation).await.map(|_| PreviewAck)
    }

    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.operation(DrafterRequestClass::Send).await.map(|_| payload.clone())
    }

    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.operation(DrafterRequestClass::Send).await.map(|_| payload.clone())
    }

    async fn abort(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }

    fn classify_error(&self, _: DrafterOperation, error: &Self::Error) -> DrafterErrorDisposition {
        assert!(matches!(error, DrafterRequestError::Inner(RequestError::RetryAfter(_))));
        DrafterErrorDisposition {
            class: DrafterErrorClass::RetryAfter {
                delay: DELAY,
                scope: DrafterRateLimitScope::Global,
            },
            delivery: DeliveryCertainty::Rejected,
        }
    }
}

struct SyntheticLimiter {
    profile: LimiterProfile,
    local: InProcessRateLimiter,
    outbound: DrafterOutboundLimiter,
    direct_feedback: Arc<Mutex<Vec<(DrafterRateLimitScope, Duration)>>>,
}

impl DrafterRateLimiter for SyntheticLimiter {
    async fn acquire(
        &self,
        key: DrafterRateLimitKey,
        priority: DrafterPriority,
        class: DrafterRequestClass,
    ) -> Result<DrafterPermit, DrafterAcquireError> {
        match self.profile {
            LimiterProfile::Local => self.local.acquire(key, priority, class).await,
            LimiterProfile::QueueOwned | LimiterProfile::QueueOwnedHintFalse => {
                self.outbound.acquire(key, priority, class).await
            }
            LimiterProfile::QueueNonOwning => Ok(DrafterPermit::new()),
        }
    }

    fn penalize(&self, scope: DrafterRateLimitScope, delay: Duration) {
        self.direct_feedback.lock().unwrap().push((scope, delay));
        match self.profile {
            LimiterProfile::Local => self.local.penalize(scope, delay),
            _ => self.outbound.penalize(scope, delay),
        }
    }

    fn completion_handles_retry_after(&self) -> bool {
        matches!(self.profile, LimiterProfile::QueueOwned | LimiterProfile::QueueNonOwning)
    }

    fn uses_request_scheduler(&self) -> bool {
        self.profile != LimiterProfile::Local
    }

    fn request_context(
        &self,
        permit: DrafterPermit,
        key: DrafterRateLimitKey,
        priority: DrafterPriority,
    ) -> Result<DrafterRequestContext, DrafterPermit> {
        self.outbound.request_context(permit, key, priority)
    }
}

struct CompletionObserver(tokio::sync::mpsc::UnboundedSender<OutboundEvent>);

impl OutboundObserver for CompletionObserver {
    fn observe(&self, event: OutboundEvent) {
        let _ = self.0.send(event);
    }
}

fn queue() -> OutboundQueue {
    OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 16,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap()
}

// Actor acknowledgement is not observer callback delivery. Close the observer
// channel through the actor, confirm liveness, drain through EOF.
async fn completions(
    queue: &OutboundQueue,
    mut events: tokio::sync::mpsc::UnboundedReceiver<OutboundEvent>,
) -> Vec<OutboundCompletion> {
    timeout(Duration::from_secs(3), async {
        queue.handle().clear_observer();
        assert!(queue.handle().snapshot().await.is_some());
        let mut outcomes = Vec::new();
        while let Some(event) = events.recv().await {
            if let OutboundEventKind::Completed { outcome } = event.kind {
                outcomes.push(outcome);
            }
        }
        outcomes
    })
    .await
    .expect("observer drain")
}

async fn primary_case(
    queue: &OutboundQueue,
    path: Path,
    backend_profile: BackendProfile,
    limiter_profile: LimiterProfile,
    budget: u32,
) -> (usize, usize, usize) {
    let calls = Arc::new(AtomicUsize::new(0));
    let requests = Arc::new(AtomicUsize::new(0));
    let direct = Arc::new(Mutex::new(Vec::new()));
    let metrics = Arc::new(DrafterMetricsCollector::default());
    let backend = SyntheticBackend {
        path,
        profile: backend_profile,
        context: None,
        primary_calls: calls.clone(),
        actual_requests: requests.clone(),
    };
    let limiter = SyntheticLimiter {
        profile: limiter_profile,
        local: InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO),
        outbound: DrafterOutboundLimiter::new(queue.clone()),
        direct_feedback: direct.clone(),
    };
    let config = DraftConfig {
        min_update_interval: Duration::from_millis(1),
        coalesce_window: Duration::from_millis(1),
        refresh_interval: Duration::from_millis(80),
        request_timeout: Duration::from_millis(40),
        terminal_retry_budget: budget,
        max_consecutive_preview_failures: Some(budget + 1),
        ..DraftConfig::default()
    };
    let (mut owner, sink) =
        Drafter::snapshots_with_observer(backend, limiter, config, metrics.clone()).unwrap();
    match path {
        Path::Preview => {
            sink.push("preview".to_owned()).unwrap();
            assert!(matches!(owner.flush().await, Err(DraftFlushError::PreviewDisabled)));
        }
        Path::Refresh => {
            sink.push("preview".to_owned()).unwrap();
            owner.flush().await.unwrap();
            timeout(Duration::from_secs(3), async {
                while metrics.snapshot().rate_limit_count < u64::from(budget + 1) {
                    tokio::time::sleep(Duration::from_millis(1)).await;
                }
            })
            .await
            .unwrap();
        }
        Path::Commit => {
            assert!(matches!(
                owner.commit_segment("commit".to_owned()).await,
                Err(DraftCommitError::Backend {
                    class: DrafterErrorClass::RetryAfter { .. },
                    delivery: DeliveryCertainty::Rejected,
                    ..
                })
            ));
        }
        Path::Finish => {
            assert!(matches!(
                owner.finish("finish".to_owned()).await,
                Err(DraftFinishError::Backend {
                    class: DrafterErrorClass::RetryAfter { .. },
                    delivery: DeliveryCertainty::Rejected,
                    ..
                })
            ));
        }
    }
    let metric = metrics.snapshot();
    assert_eq!(metric.rate_limit_count, u64::from(budget + 1));
    assert_eq!(metric.cleanup_failures, 0);
    let feedback = direct.lock().unwrap();
    assert!(feedback.iter().all(|entry| *entry == (DrafterRateLimitScope::Global, DELAY)));
    (feedback.len(), calls.load(Ordering::Relaxed), requests.load(Ordering::Relaxed))
}

#[tokio::test]
async fn primary_retry_feedback_ownership_matrix() {
    // Each expected row is independent of the worker implementation and
    // freezes exact owner counts and actual request/operation counts.
    let mut expected = include_str!("fixtures/cleanroom/primary-feedback-ownership.tsv")
        .lines()
        .filter(|line| !line.starts_with('#'));
    for path in [Path::Preview, Path::Refresh, Path::Commit, Path::Finish] {
        for backend in
            [BackendProfile::Legacy, BackendProfile::ContextExecuted, BackendProfile::ContextUnused]
        {
            for limiter in [
                LimiterProfile::Local,
                LimiterProfile::QueueOwned,
                LimiterProfile::QueueOwnedHintFalse,
                LimiterProfile::QueueNonOwning,
            ] {
                let (sender, events) = tokio::sync::mpsc::unbounded_channel();
                let queue = queue().with_observer(Arc::new(CompletionObserver(sender)));
                let _ = queue.handle().snapshot().await.unwrap();
                let (direct, calls, requests) = timeout(
                    Duration::from_secs(3),
                    primary_case(&queue, path, backend, limiter, 0),
                )
                .await
                .unwrap();
                let snapshot = queue.handle().snapshot().await.unwrap();
                assert_eq!(snapshot.pending, 0);
                assert_eq!(snapshot.in_flight, 0);
                let outcomes = completions(&queue, events).await;
                let mut expected_outcomes = Vec::new();
                if matches!(
                    limiter,
                    LimiterProfile::QueueOwned | LimiterProfile::QueueOwnedHintFalse
                ) {
                    if path == Path::Refresh {
                        expected_outcomes.push(if backend == BackendProfile::ContextUnused {
                            OutboundCompletion::NoRequest
                        } else {
                            OutboundCompletion::Success
                        });
                    }
                    expected_outcomes.push(if backend == BackendProfile::ContextUnused {
                        OutboundCompletion::NoRequest
                    } else {
                        OutboundCompletion::RetryAfter {
                            scope: OutboundScope::Global,
                            duration: DELAY,
                        }
                    });
                }
                assert_eq!(outcomes, expected_outcomes, "{path:?} {backend:?} {limiter:?}");
                let completed = outcomes
                    .iter()
                    .filter(|outcome| matches!(outcome, OutboundCompletion::RetryAfter { .. }))
                    .count();
                assert_eq!(direct + completed, 1, "{path:?} {backend:?} {limiter:?}");
                assert_eq!(
                    expected.next(),
                    Some(
                        format!(
                            "{:?}\t{:?}\t{:?}\t{}\t{}\t{}\t{}",
                            path, backend, limiter, direct, completed, calls, requests
                        )
                        .as_str()
                    )
                );
            }
        }
    }
    assert_eq!(expected.next(), None);
}

// Retry-budget exhaustion still requires fresh feedback for each attempt.
// Use synthetic closures and drain the real callback consumer through EOF.
#[tokio::test]
async fn primary_retry_budget_keeps_attempt_feedback_distinct() {
    for path in [Path::Preview, Path::Commit, Path::Finish] {
        for limiter in [LimiterProfile::QueueOwned, LimiterProfile::QueueNonOwning] {
            let (sender, events) = tokio::sync::mpsc::unbounded_channel();
            let queue = queue().with_observer(Arc::new(CompletionObserver(sender)));
            let _ = queue.handle().snapshot().await.unwrap();
            let (direct, calls, requests) = timeout(
                Duration::from_secs(3),
                primary_case(&queue, path, BackendProfile::ContextExecuted, limiter, 1),
            )
            .await
            .unwrap();
            assert_eq!(calls, 2);
            assert_eq!(requests, 2);
            let outcomes = completions(&queue, events).await;
            if limiter == LimiterProfile::QueueNonOwning {
                assert_eq!(direct, 2);
                assert!(outcomes.is_empty());
            } else {
                assert_eq!(direct, 0);
                assert_eq!(
                    outcomes,
                    vec![
                        OutboundCompletion::RetryAfter {
                            scope: OutboundScope::Global,
                            duration: DELAY,
                        };
                        2
                    ]
                );
            }
        }
    }
}

// Positive admission contract on an isolated scheduler with no real request:
// a shared mock permit cannot become available before authoritative guidance
// expires, even when the primary operation's initial context was non-owning.
#[tokio::test(start_paused = true)]
async fn primary_feedback_preserves_mock_shared_admission_deadline() {
    for path in [Path::Preview, Path::Commit, Path::Finish] {
        for limiter in [LimiterProfile::QueueOwned, LimiterProfile::QueueNonOwning] {
            let queue = queue();
            let (direct, calls, requests) =
                primary_case(&queue, path, BackendProfile::ContextExecuted, limiter, 0).await;
            assert_eq!((calls, requests), (1, 1));
            assert_eq!(direct, usize::from(limiter == LimiterProfile::QueueNonOwning));
            let handle = queue.handle();
            let snapshot = handle.snapshot().await.unwrap();
            assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
            let observed = Instant::now();
            let grant = handle.acquire(OutboundMetadata {
                scope: OutboundScope::Chat(OutboundChatKey::id(99)),
                class: OutboundClass::new(class::MESSAGE_SEND),
                priority: OutboundPriority::NORMAL,
                weight: NonZeroU32::new(1).unwrap(),
            });
            tokio::pin!(grant);
            assert!(futures::poll!(grant.as_mut()).is_pending());
            // The enqueue mailbox and snapshot lifecycle mailbox are separate.
            // Wait for actual pending admission without advancing mock time.
            let mut observed_pending = false;
            for _ in 0..64 {
                let snapshot = handle.snapshot().await.unwrap();
                assert_eq!(snapshot.in_flight, 0);
                if snapshot.pending == 1 {
                    observed_pending = true;
                    break;
                }
                tokio::task::yield_now().await;
            }
            assert!(observed_pending, "mock admission was not registered");
            tokio::time::advance(DELAY - Duration::from_millis(1)).await;
            assert!(futures::poll!(grant.as_mut()).is_pending());
            tokio::time::advance(Duration::from_millis(1)).await;
            let permit = timeout(Duration::from_millis(5), grant)
                .await
                .expect("mock admission deadline")
                .unwrap();
            assert_eq!(Instant::now().duration_since(observed), DELAY);
            permit.complete_and_await(OutboundCompletion::NoRequest).await;
        }
    }
}

// Scripted primary tests use real private permit/context mechanics and
// synthetic typed request futures only. The direct-feedback transcript is
// sampled at each attempt entry, before the next request can run.
type Guidance = (DrafterRateLimitScope, Duration);
type DirectObservation = (Guidance, Instant);
type RequestObservation = (usize, usize, bool, Instant);

#[derive(Clone, Copy)]
struct AttemptPlan {
    requests: &'static [bool],
    classification: Guidance,
}

fn accepted() -> AttemptPlan {
    AttemptPlan { requests: &[true], classification: (DrafterRateLimitScope::Global, DELAY) }
}

fn rejected() -> AttemptPlan {
    AttemptPlan { requests: &[false], classification: (DrafterRateLimitScope::Global, DELAY) }
}

struct ScriptedBackend {
    path: Path,
    plans: std::collections::VecDeque<AttemptPlan>,
    context: Option<DrafterRequestContext>,
    classification: Guidance,
    direct: Arc<Mutex<Vec<DirectObservation>>>,
    attempt_entries: Arc<Mutex<Vec<usize>>>,
    requests: Arc<Mutex<Vec<RequestObservation>>>,
}

impl ScriptedBackend {
    async fn operation(&mut self, class: DrafterRequestClass) -> Result<(), DrafterRequestError> {
        let plan = self.plans.pop_front().expect("unexpected primary attempt");
        let attempt = {
            let mut entries = self.attempt_entries.lock().unwrap();
            let index = entries.len();
            entries.push(self.direct.lock().unwrap().len());
            index
        };
        let mut context = self.context.take().expect("primary request context");
        self.classification = plan.classification;
        for (index, accepted) in plan.requests.iter().copied().enumerate() {
            let requests = self.requests.clone();
            let result = context
                .execute(class, || async move {
                    requests.lock().unwrap().push((attempt, index, accepted, Instant::now()));
                    if accepted {
                        Ok(())
                    } else {
                        Err(RequestError::RetryAfter(Seconds::from_seconds(1)))
                    }
                })
                .await;
            if result.is_err() {
                // All failures are observable terminal results of this
                // backend operation; never suppress a non-owning failure.
                assert_eq!(index + 1, plan.requests.len());
                return result;
            }
        }
        Ok(())
    }
}

impl DrafterBackend for ScriptedBackend {
    type Preview = String;
    type Final = String;
    type SegmentOutput = String;
    type Output = String;
    type Error = DrafterRequestError;

    fn capabilities(&self) -> DrafterCapabilities {
        DrafterCapabilities {
            mode: DrafterMode::NativeDraft,
            expires_without_refresh: self.path == Path::Refresh,
            supports_draft_thinking: false,
            supports_rich_preview: false,
        }
    }

    fn first_request_class(&self, operation: DrafterOperation) -> DrafterRequestClass {
        if matches!(operation, DrafterOperation::Final | DrafterOperation::SegmentCommit) {
            DrafterRequestClass::Send
        } else {
            DrafterRequestClass::Mutation
        }
    }

    fn supports_request_scheduler(&self) -> bool {
        true
    }

    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        self.context = context;
    }

    async fn update(&mut self, _: String) -> Result<PreviewAck, Self::Error> {
        self.operation(DrafterRequestClass::Mutation).await.map(|_| PreviewAck)
    }

    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.operation(DrafterRequestClass::Send).await.map(|_| payload.clone())
    }

    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.operation(DrafterRequestClass::Send).await.map(|_| payload.clone())
    }

    async fn abort(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }

    fn classify_error(&self, _: DrafterOperation, error: &Self::Error) -> DrafterErrorDisposition {
        assert!(matches!(error, DrafterRequestError::Inner(RequestError::RetryAfter(_))));
        let (scope, delay) = self.classification;
        DrafterErrorDisposition {
            class: DrafterErrorClass::RetryAfter { scope, delay },
            delivery: DeliveryCertainty::Rejected,
        }
    }
}

struct ScriptedLimiter {
    outbound: DrafterOutboundLimiter,
    owners: Arc<Mutex<std::collections::VecDeque<bool>>>,
    acquired: Arc<Mutex<Vec<bool>>>,
    direct: Arc<Mutex<Vec<DirectObservation>>>,
}

impl DrafterRateLimiter for ScriptedLimiter {
    async fn acquire(
        &self,
        key: DrafterRateLimitKey,
        priority: DrafterPriority,
        class: DrafterRequestClass,
    ) -> Result<DrafterPermit, DrafterAcquireError> {
        let owns = self.owners.lock().unwrap().pop_front().expect("unexpected primary permit");
        self.acquired.lock().unwrap().push(owns);
        if owns {
            self.outbound.acquire(key, priority, class).await
        } else {
            Ok(DrafterPermit::new())
        }
    }

    fn penalize(&self, scope: DrafterRateLimitScope, delay: Duration) {
        self.direct.lock().unwrap().push(((scope, delay), Instant::now()));
        self.outbound.penalize(scope, delay);
    }

    fn completion_handles_retry_after(&self) -> bool {
        true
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
        self.outbound.request_context(permit, key, priority)
    }
}

struct ScriptedObservation {
    direct: Vec<DirectObservation>,
    attempt_entries: Vec<usize>,
    requests: Vec<RequestObservation>,
}

async fn scripted_case(
    queue: &OutboundQueue,
    path: Path,
    plans: Vec<AttemptPlan>,
    owned: Vec<bool>,
    failures: u32,
) -> ScriptedObservation {
    assert_eq!(plans.len(), owned.len());
    let expected_requests: Vec<_> = plans
        .iter()
        .enumerate()
        .flat_map(|(attempt, plan)| {
            plan.requests
                .iter()
                .copied()
                .enumerate()
                .map(move |(index, accepted)| (attempt, index, accepted))
        })
        .collect();
    let final_class = plans.last().unwrap().classification;
    let direct = Arc::new(Mutex::new(Vec::new()));
    let attempt_entries = Arc::new(Mutex::new(Vec::new()));
    let requests = Arc::new(Mutex::new(Vec::new()));
    let acquired = Arc::new(Mutex::new(Vec::new()));
    let owners = Arc::new(Mutex::new(owned.clone().into()));
    let metrics = Arc::new(DrafterMetricsCollector::default());
    let backend = ScriptedBackend {
        path,
        plans: plans.into(),
        context: None,
        classification: (DrafterRateLimitScope::Global, DELAY),
        direct: direct.clone(),
        attempt_entries: attempt_entries.clone(),
        requests: requests.clone(),
    };
    let limiter = ScriptedLimiter {
        outbound: DrafterOutboundLimiter::new(queue.clone()),
        owners: owners.clone(),
        acquired: acquired.clone(),
        direct: direct.clone(),
    };
    let config = DraftConfig {
        min_update_interval: Duration::from_millis(1),
        coalesce_window: Duration::from_millis(1),
        refresh_interval: Duration::from_millis(80),
        request_timeout: Duration::from_millis(40),
        terminal_retry_budget: failures - 1,
        max_consecutive_preview_failures: Some(failures),
        ..DraftConfig::default()
    };
    let (mut owner, sink) =
        Drafter::snapshots_with_observer(backend, limiter, config, metrics.clone()).unwrap();
    match path {
        Path::Preview => {
            sink.push("preview".to_owned()).unwrap();
            assert!(matches!(owner.flush().await, Err(DraftFlushError::PreviewDisabled)));
        }
        Path::Refresh => {
            sink.push("preview".to_owned()).unwrap();
            owner.flush().await.unwrap();
            timeout(Duration::from_secs(3), async {
                while metrics.snapshot().rate_limit_count < u64::from(failures) {
                    tokio::time::sleep(Duration::from_millis(1)).await;
                }
            })
            .await
            .expect("scripted refresh attempts");
        }
        Path::Commit => {
            let result = owner.commit_segment("commit".to_owned()).await;
            assert!(matches!(result, Err(DraftCommitError::Backend {
                class: DrafterErrorClass::RetryAfter { scope, delay },
                delivery: DeliveryCertainty::Rejected,
                ..
            }) if (scope, delay) == final_class));
        }
        Path::Finish => {
            let result = owner.finish("finish".to_owned()).await;
            assert!(matches!(result, Err(DraftFinishError::Backend {
                class: DrafterErrorClass::RetryAfter { scope, delay },
                delivery: DeliveryCertainty::Rejected,
                ..
            }) if (scope, delay) == final_class));
        }
    }
    assert_eq!(metrics.snapshot().rate_limit_count, u64::from(failures));
    assert_eq!(metrics.snapshot().cleanup_failures, 0);
    assert!(owners.lock().unwrap().is_empty());
    assert_eq!(*acquired.lock().unwrap(), owned);
    let entries = attempt_entries.lock().unwrap().clone();
    assert_eq!(entries.len(), owned.len());
    let requests = requests.lock().unwrap().clone();
    assert_eq!(
        requests
            .iter()
            .map(|&(attempt, index, accepted, _)| (attempt, index, accepted))
            .collect::<Vec<_>>(),
        expected_requests,
    );
    let feedback = direct.lock().unwrap().clone();
    ScriptedObservation { direct: feedback, attempt_entries: entries, requests }
}

fn retry_completion() -> OutboundCompletion {
    OutboundCompletion::RetryAfter { scope: OutboundScope::Global, duration: DELAY }
}

fn refresh_prefix(path: Path) -> (Vec<AttemptPlan>, Vec<bool>, Vec<OutboundCompletion>) {
    if path == Path::Refresh {
        (vec![accepted()], vec![true], vec![OutboundCompletion::Success])
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    }
}

#[tokio::test]
async fn primary_feedback_mixed_permit_context_owns_second_request() {
    for path in [Path::Preview, Path::Refresh, Path::Commit, Path::Finish] {
        for first_owned in [false, true] {
            let (sender, events) = tokio::sync::mpsc::unbounded_channel();
            let queue = queue().with_observer(Arc::new(CompletionObserver(sender)));
            let _ = queue.handle().snapshot().await.unwrap();
            let (mut plans, mut owned, mut expected) = refresh_prefix(path);
            plans.push(AttemptPlan { requests: &[true, false], ..rejected() });
            owned.push(first_owned);
            if first_owned {
                expected.push(OutboundCompletion::Success);
            }
            // The context's second request acquires an actual owning permit.
            expected.push(retry_completion());
            let observations =
                timeout(Duration::from_secs(3), scripted_case(&queue, path, plans, owned, 1))
                    .await
                    .unwrap();
            assert!(observations.direct.is_empty());
            assert!(observations.attempt_entries.iter().all(|count| *count == 0));
            assert_eq!(completions(&queue, events).await, expected);
        }
    }
}

#[tokio::test]
async fn primary_feedback_heterogeneous_attempts_isolate_receipts() {
    for path in [Path::Preview, Path::Refresh, Path::Commit, Path::Finish] {
        for first_owned in [false, true] {
            let (sender, events) = tokio::sync::mpsc::unbounded_channel();
            let queue = queue().with_observer(Arc::new(CompletionObserver(sender)));
            let _ = queue.handle().snapshot().await.unwrap();
            let (mut plans, mut owned, mut expected) = refresh_prefix(path);
            let mut expected_entries = vec![0; plans.len()];
            plans.extend([rejected(), rejected()]);
            owned.extend([first_owned, !first_owned]);
            expected.push(retry_completion());
            expected_entries.extend([0, usize::from(!first_owned)]);
            let observations =
                timeout(Duration::from_secs(3), scripted_case(&queue, path, plans, owned, 2))
                    .await
                    .unwrap();
            assert_eq!(observations.attempt_entries, expected_entries);
            assert_eq!(observations.direct.len(), 1);
            let (guidance, at) = observations.direct[0];
            assert_eq!(guidance, (DrafterRateLimitScope::Global, DELAY));
            let rejected_requests: Vec<_> = observations.requests.iter().filter(|r| !r.2).collect();
            // The single direct observation belongs to the non-owning attempt.
            let unowned = usize::from(first_owned);
            assert!(at >= rejected_requests[unowned].3);
            if !first_owned {
                assert!(at < rejected_requests[1].3);
            }
            assert_eq!(completions(&queue, events).await, expected);
        }
    }
}

#[tokio::test]
async fn primary_feedback_mismatched_classification_is_not_consumed() {
    for path in [Path::Preview, Path::Refresh, Path::Commit, Path::Finish] {
        for classification in [
            (DrafterRateLimitScope::Chat(telorite::types::ChatId(7)), DELAY),
            (DrafterRateLimitScope::Global, Duration::from_secs(2)),
        ] {
            let (sender, events) = tokio::sync::mpsc::unbounded_channel();
            let queue = queue().with_observer(Arc::new(CompletionObserver(sender)));
            let _ = queue.handle().snapshot().await.unwrap();
            let (mut plans, mut owned, mut expected) = refresh_prefix(path);
            plans.push(AttemptPlan { classification, ..rejected() });
            owned.push(true);
            expected.push(retry_completion());
            let observations =
                timeout(Duration::from_secs(3), scripted_case(&queue, path, plans, owned, 1))
                    .await
                    .unwrap();
            assert_eq!(observations.direct.len(), 1);
            assert_eq!(observations.direct[0].0, classification);
            assert_eq!(completions(&queue, events).await, expected);
        }
    }
}

#[tokio::test(start_paused = true)]
async fn refresh_feedback_preserves_observed_mock_deadline() {
    for refresh_owned in [false, true] {
        let queue = queue();
        let observations = scripted_case(
            &queue,
            Path::Refresh,
            vec![accepted(), rejected()],
            vec![true, refresh_owned],
            1,
        )
        .await;
        assert_eq!(observations.direct.len(), usize::from(!refresh_owned));
        let observed = observations.requests.last().unwrap().3;
        let deadline = observed + DELAY;
        let handle = queue.handle();
        let snapshot = handle.snapshot().await.unwrap();
        assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
        let grant = handle.acquire(OutboundMetadata {
            scope: OutboundScope::Chat(OutboundChatKey::id(99)),
            class: OutboundClass::new(class::MESSAGE_SEND),
            priority: OutboundPriority::NORMAL,
            weight: NonZeroU32::new(1).unwrap(),
        });
        tokio::pin!(grant);
        assert!(futures::poll!(grant.as_mut()).is_pending());
        let mut observed_pending = false;
        for _ in 0..64 {
            let snapshot = handle.snapshot().await.unwrap();
            assert_eq!(snapshot.in_flight, 0);
            if snapshot.pending == 1 {
                observed_pending = true;
                break;
            }
            tokio::task::yield_now().await;
        }
        assert!(observed_pending);
        // Anchor to the synthetic refusal timestamp, not the later metric
        // polling observation after a refresh.
        let before = deadline - Duration::from_millis(1);
        assert!(Instant::now() <= before);
        tokio::time::advance(before - Instant::now()).await;
        assert!(futures::poll!(grant.as_mut()).is_pending());
        tokio::time::advance(Duration::from_millis(1)).await;
        let permit = timeout(Duration::from_millis(5), grant).await.unwrap().unwrap();
        assert_eq!(Instant::now(), deadline);
        permit.complete_and_await(OutboundCompletion::NoRequest).await;
    }
}
