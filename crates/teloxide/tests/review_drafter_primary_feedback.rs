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
        DrafterOutboundLimiter, DrafterPermit, DrafterPermitCompletion, DrafterPriority,
        DrafterRateLimitKey, DrafterRateLimitScope, DrafterRateLimiter, DrafterRequestClass,
        DrafterRequestContext, DrafterRequestError, InProcessRateLimiter, PreviewAck,
    },
    outbound::{
        class, AgingPolicy, OutboundChatKey, OutboundClass, OutboundClassLimits,
        OutboundClassWindowLimit, OutboundCompletion, OutboundLimits, OutboundMetadata,
        OutboundPriority, OutboundQueue, OutboundScope, OutboundSettings,
    },
    types::Seconds,
    RequestError,
};
use tokio::time::{timeout, Instant};

#[path = "support/outbound_completion_journal.rs"]
mod outbound_completion_journal;
use outbound_completion_journal::{completions, CompletionObserver};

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
    delivery: DeliveryCertainty,
    succeed_after_rate_limit: bool,
    cleanup_calls: Arc<AtomicUsize>,
}

impl SyntheticBackend {
    async fn operation(&mut self, class: DrafterRequestClass) -> Result<(), DrafterRequestError> {
        let attempt = self.primary_calls.fetch_add(1, Ordering::Relaxed);
        let refused = (self.path != Path::Refresh || attempt != 0)
            && !(self.succeed_after_rate_limit && attempt > 0);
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
        self.cleanup_calls.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }

    fn classify_error(&self, _: DrafterOperation, error: &Self::Error) -> DrafterErrorDisposition {
        assert!(matches!(error, DrafterRequestError::Inner(RequestError::RetryAfter(_))));
        DrafterErrorDisposition {
            class: DrafterErrorClass::RetryAfter {
                delay: DELAY,
                scope: DrafterRateLimitScope::Global,
            },
            delivery: self.delivery,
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

fn queue() -> OutboundQueue {
    OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 16,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap()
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
        delivery: DeliveryCertainty::Rejected,
        succeed_after_rate_limit: false,
        cleanup_calls: Arc::new(AtomicUsize::new(0)),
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
                let (sender, events) = std::sync::mpsc::channel();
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
            let (sender, events) = std::sync::mpsc::channel();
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
            let (sender, events) = std::sync::mpsc::channel();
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
            let (sender, events) = std::sync::mpsc::channel();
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
            let (sender, events) = std::sync::mpsc::channel();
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

// Share the real outbound permit machinery and existing completion observer.
// A scheduler-capable wrapper can decline this particular context transfer.
#[derive(Clone)]
struct TransferProbeLimiter {
    base: DrafterOutboundLimiter,
    refuse_transfer: bool,
    transfers: Arc<Mutex<Vec<bool>>>,
    acquisitions: Arc<Mutex<Vec<DrafterRequestClass>>>,
    feedback: Arc<AtomicUsize>,
}

impl TransferProbeLimiter {
    fn new(queue: OutboundQueue, refuse_transfer: bool) -> Self {
        Self {
            base: DrafterOutboundLimiter::new(queue),
            refuse_transfer,
            transfers: Arc::new(Mutex::new(Vec::new())),
            acquisitions: Arc::new(Mutex::new(Vec::new())),
            feedback: Arc::new(AtomicUsize::new(0)),
        }
    }
}

impl DrafterRateLimiter for TransferProbeLimiter {
    async fn acquire(
        &self,
        key: DrafterRateLimitKey,
        priority: DrafterPriority,
        class: DrafterRequestClass,
    ) -> Result<DrafterPermit, DrafterAcquireError> {
        self.acquisitions.lock().unwrap().push(class);
        self.base.acquire(key, priority, class).await
    }

    fn penalize(&self, scope: DrafterRateLimitScope, delay: Duration) {
        self.feedback.fetch_add(1, Ordering::SeqCst);
        self.base.penalize(scope, delay);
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
        self.transfers.lock().unwrap().push(!self.refuse_transfer);
        if self.refuse_transfer {
            Err(permit)
        } else {
            self.base.request_context(permit, key, priority)
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TransferMode {
    Legacy,
    GrantedContext,
    ReturnedPermit,
}

struct PendingRequestDrop {
    at: Arc<Mutex<Vec<Instant>>>,
}

impl Drop for PendingRequestDrop {
    fn drop(&mut self) {
        self.at.lock().unwrap().push(Instant::now());
    }
}

struct DeadlineBackend {
    mode: TransferMode,
    context: Option<DrafterRequestContext>,
    entered: Arc<Mutex<Vec<(Instant, bool)>>>,
    request_started: Arc<Mutex<Vec<Instant>>>,
    dropped: Arc<Mutex<Vec<Instant>>>,
}

impl DeadlineBackend {
    async fn operation(&mut self) -> Result<(), DrafterRequestError> {
        self.entered.lock().unwrap().push((Instant::now(), self.context.is_some()));
        let requests = self.request_started.clone();
        let dropped = self.dropped.clone();
        let pending_request = move || async move {
            requests.lock().unwrap().push(Instant::now());
            let _guard = PendingRequestDrop { at: dropped };
            std::future::pending::<Result<(), RequestError>>().await
        };
        if let Some(mut context) = self.context.take() {
            context.execute(DrafterRequestClass::Send, pending_request).await
        } else {
            pending_request().await.map_err(DrafterRequestError::Inner)
        }
    }
}

impl DrafterBackend for DeadlineBackend {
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
        self.mode != TransferMode::Legacy
    }

    fn first_request_class(&self, _: DrafterOperation) -> DrafterRequestClass {
        DrafterRequestClass::Send
    }

    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        self.context = context;
    }

    async fn update(&mut self, _: String) -> Result<PreviewAck, Self::Error> {
        self.operation().await.map(|_| PreviewAck)
    }

    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.operation().await.map(|_| payload.clone())
    }

    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.operation().await.map(|_| payload.clone())
    }

    async fn abort(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }

    fn is_request_timeout(&self, error: &Self::Error) -> bool {
        matches!(error, DrafterRequestError::Timeout)
    }

    fn classify_error(&self, _: DrafterOperation, _: &Self::Error) -> DrafterErrorDisposition {
        panic!("request timeout must not be reclassified as a backend rejection")
    }
}

async fn deadline_case(path: Path, mode: TransferMode) {
    let (sender, events) = std::sync::mpsc::channel();
    let queue = queue().with_observer(Arc::new(CompletionObserver(sender)));
    assert!(queue.handle().snapshot().await.is_some());
    let limiter = TransferProbeLimiter::new(queue.clone(), mode == TransferMode::ReturnedPermit);
    let entered = Arc::new(Mutex::new(Vec::new()));
    let request_started = Arc::new(Mutex::new(Vec::new()));
    let dropped = Arc::new(Mutex::new(Vec::new()));
    let metrics = Arc::new(DrafterMetricsCollector::default());
    let (owner, sink) = Drafter::snapshots_with_observer(
        DeadlineBackend {
            mode,
            context: None,
            entered: entered.clone(),
            request_started: request_started.clone(),
            dropped: dropped.clone(),
        },
        limiter.clone(),
        DraftConfig {
            coalesce_window: Duration::from_millis(1),
            min_update_interval: Duration::from_millis(1),
            request_timeout: Duration::from_millis(40),
            terminal_timeout: Duration::from_millis(500),
            terminal_retry_budget: 0,
            max_consecutive_preview_failures: Some(1),
            ..DraftConfig::default()
        },
        metrics.clone(),
    )
    .unwrap();
    let mut owner = Some(owner);
    match path {
        Path::Preview => {
            sink.update("synthetic".to_owned()).unwrap();
            let result = timeout(Duration::from_millis(100), owner.as_ref().unwrap().flush())
                .await
                .expect("fallback preview must finish within per-request deadline");
            assert!(matches!(result, Err(DraftFlushError::PreviewDisabled)));
        }
        Path::Commit => {
            let result = timeout(
                Duration::from_millis(700),
                owner.as_mut().unwrap().commit_segment("synthetic".to_owned()),
            )
            .await
            .unwrap();
            assert!(
                matches!(
                    result,
                    Err(DraftCommitError::RequestTimeout { delivery: DeliveryCertainty::Unknown })
                ),
                "returned or transferred commit must preserve per-request timeout, not enclosing \
                 deadline"
            );
        }
        Path::Finish => {
            let result = timeout(
                Duration::from_millis(700),
                owner.take().unwrap().finish("synthetic".to_owned()),
            )
            .await
            .unwrap();
            assert!(
                matches!(
                    result,
                    Err(DraftFinishError::RequestTimeout { delivery: DeliveryCertainty::Unknown })
                ),
                "returned or transferred finish must preserve per-request timeout, not enclosing \
                 deadline"
            );
        }
        Path::Refresh => unreachable!("separate refresh contract"),
    }
    let entries = entered.lock().unwrap().clone();
    let starts = request_started.lock().unwrap().clone();
    let drops = dropped.lock().unwrap().clone();
    assert_eq!(
        (entries.len(), starts.len(), drops.len()),
        (1, 1, 1),
        "one actual request and one cancellation"
    );
    assert_eq!(entries[0].1, mode == TransferMode::GrantedContext);
    assert!(entries[0].0 <= starts[0]);
    assert!(
        (Duration::from_millis(40)..=Duration::from_millis(41))
            .contains(&drops[0].duration_since(starts[0])),
        "actual request cancellation must match per-request timeout"
    );
    assert_eq!(
        *limiter.transfers.lock().unwrap(),
        match mode {
            TransferMode::Legacy => vec![],
            TransferMode::GrantedContext => vec![true],
            TransferMode::ReturnedPermit => vec![false],
        }
    );
    assert_eq!(limiter.acquisitions.lock().unwrap().as_slice(), &[DrafterRequestClass::Send]);
    let observed = metrics.error_snapshot();
    // Metrics count actual classified notifications: one PreviewTimeout,
    // or BackendTimeout followed by the terminal error notification.
    assert_eq!(observed.unknown_delivery_errors, if path == Path::Preview { 1 } else { 2 });
    assert_eq!(observed.not_attempted_errors, 0);
    if let Some(owner) = owner {
        drop(owner);
    }
    assert_eq!(completions(&queue, events).await, vec![OutboundCompletion::Failed]);
    let snapshot = queue.handle().snapshot().await.unwrap();
    assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
}

#[tokio::test(start_paused = true)]
async fn primary_context_transfer_outcome_preserves_preview_request_deadline() {
    // ReturnedPermit first makes the real old-red path clear.
    for mode in [TransferMode::ReturnedPermit, TransferMode::GrantedContext, TransferMode::Legacy] {
        deadline_case(Path::Preview, mode).await;
    }
}

#[tokio::test(start_paused = true)]
async fn primary_context_transfer_outcome_preserves_commit_request_deadline() {
    for mode in [TransferMode::ReturnedPermit, TransferMode::GrantedContext, TransferMode::Legacy] {
        deadline_case(Path::Commit, mode).await;
    }
}

#[tokio::test(start_paused = true)]
async fn primary_context_transfer_outcome_preserves_finish_request_deadline() {
    for mode in [TransferMode::ReturnedPermit, TransferMode::GrantedContext, TransferMode::Legacy] {
        deadline_case(Path::Finish, mode).await;
    }
}

// First request class is a stateful public backend property. A rejected
// attempt may change the next attempt's first operation; no network calls.
struct RetryClassBackend {
    classes: [DrafterRequestClass; 2],
    attempt: usize,
    context: Option<DrafterRequestContext>,
    requested: Arc<Mutex<Vec<(DrafterRequestClass, Instant)>>>,
}

impl RetryClassBackend {
    async fn operation(&mut self) -> Result<(), DrafterRequestError> {
        let attempt = self.attempt;
        let class = self.classes[attempt];
        self.attempt += 1;
        let mut context = self.context.take().expect("typed terminal context");
        let requested = self.requested.clone();
        context
            .execute(class, move || async move {
                requested.lock().unwrap().push((class, Instant::now()));
                if attempt == 0 {
                    Err(RequestError::RetryAfter(Seconds::from_seconds(1)))
                } else {
                    Ok(())
                }
            })
            .await
    }
}

impl DrafterBackend for RetryClassBackend {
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

    fn first_request_class(&self, _: DrafterOperation) -> DrafterRequestClass {
        self.classes[self.attempt.min(1)]
    }

    fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
        self.context = context;
    }

    async fn update(&mut self, _: String) -> Result<PreviewAck, Self::Error> {
        panic!("terminal-only retry test must not start a preview")
    }

    async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.operation().await.map(|_| payload.clone())
    }

    async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
        self.operation().await.map(|_| payload.clone())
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

async fn retry_class_case(path: Path, classes: [DrafterRequestClass; 2]) {
    let (sender, events) = std::sync::mpsc::channel();
    let queue = queue().with_observer(Arc::new(CompletionObserver(sender)));
    let class_capacity = |candidate| {
        if classes[0] == classes[1] && classes[0] == candidate {
            2
        } else {
            1
        }
    };
    queue
        .handle()
        .set_class_limits(OutboundClassLimits {
            global: vec![
                OutboundClassWindowLimit::new(
                    OutboundClass::new(class::MESSAGE_SEND),
                    class_capacity(DrafterRequestClass::Send),
                    Duration::from_secs(60),
                ),
                OutboundClassWindowLimit::new(
                    OutboundClass::new(class::MESSAGE_MUTATION),
                    class_capacity(DrafterRequestClass::Mutation),
                    Duration::from_secs(60),
                ),
            ],
            chat: Vec::new(),
        })
        .await
        .unwrap();
    let limiter = TransferProbeLimiter::new(queue.clone(), false);
    let requested = Arc::new(Mutex::new(Vec::new()));
    let (owner, _sink) = Drafter::snapshots(
        RetryClassBackend { classes, attempt: 0, context: None, requested: requested.clone() },
        limiter.clone(),
        DraftConfig {
            request_timeout: Duration::from_millis(40),
            terminal_timeout: Duration::from_secs(5),
            terminal_retry_budget: 1,
            ..DraftConfig::default()
        },
    )
    .unwrap();
    let result = match path {
        Path::Commit => {
            let mut owner = owner;
            let result =
                timeout(Duration::from_secs(6), owner.commit_segment("synthetic".to_owned()))
                    .await
                    .unwrap();
            let ok = matches!(result, Ok(ref payload) if payload == "synthetic");
            drop(owner);
            ok
        }
        Path::Finish => {
            let result = timeout(Duration::from_secs(6), owner.finish("synthetic".to_owned()))
                .await
                .unwrap();
            matches!(result, Ok(ref payload) if payload == "synthetic")
        }
        _ => unreachable!("terminal-only"),
    };
    // Observe actual classifications on each acquisition, not inferred
    // from backend success. This remains diagnostic on old deadline failure.
    assert_eq!(
        limiter.acquisitions.lock().unwrap().as_slice(),
        &classes,
        "terminal retry admission class must match current backend first request"
    );
    assert!(result, "terminal retry must succeed within correct class windows");
    let requests = requested.lock().unwrap().clone();
    assert_eq!(requests.iter().map(|(class, _)| *class).collect::<Vec<_>>(), classes);
    let gap = requests[1].1.duration_since(requests[0].1);
    assert!((DELAY..=DELAY + Duration::from_millis(2)).contains(&gap));
    assert_eq!(*limiter.transfers.lock().unwrap(), vec![true, true]);
    assert_eq!(limiter.feedback.load(Ordering::SeqCst), 0);
    assert_eq!(
        completions(&queue, events).await,
        vec![retry_completion(), OutboundCompletion::Success]
    );
    // Budget is a separate observable: each used class is exhausted
    // in the actual 60s window, untouched alternative remains available.
    for class in [DrafterRequestClass::Send, DrafterRequestClass::Mutation] {
        let result = timeout(
            Duration::from_millis(10),
            limiter.base.acquire(
                DrafterRateLimitKey { chat_id: telorite::types::ChatId(0) },
                DrafterPriority::ChangedPreview,
                class,
            ),
        )
        .await;
        if classes.contains(&class) {
            assert!(result.is_err(), "spent class unexpectedly remained available");
        } else {
            let permit = result.expect("unspent class must stay available").unwrap();
            permit.complete(DrafterPermitCompletion::NoRequest).await;
        }
    }
}

#[tokio::test(start_paused = true)]
async fn commit_retry_reclassifies_first_request_and_uses_matching_class_windows() {
    use DrafterRequestClass::{Mutation, Send};
    for classes in [[Mutation, Send], [Send, Mutation], [Mutation, Mutation], [Send, Send]] {
        retry_class_case(Path::Commit, classes).await;
    }
}

#[tokio::test(start_paused = true)]
async fn finish_retry_reclassifies_first_request_and_uses_matching_class_windows() {
    use DrafterRequestClass::{Mutation, Send};
    for classes in [[Mutation, Send], [Send, Mutation], [Mutation, Mutation], [Send, Send]] {
        retry_class_case(Path::Finish, classes).await;
    }
}

// Retry classification and external delivery certainty are independent axes.
// The fake callbacks below are local operation boundaries, not remote
// requests: a NotAttempted row may run local validation in that callback.
// An Unknown result must never authorize another terminal operation merely
// because its accompanying class supplies rate-limit feedback.
async fn terminal_rate_limit_certainty_matrix(path: Path) {
    for (backend_profile, limiter_profile) in [
        (BackendProfile::Legacy, LimiterProfile::Local),
        (BackendProfile::Legacy, LimiterProfile::QueueOwned),
        (BackendProfile::ContextExecuted, LimiterProfile::QueueOwned),
    ] {
        for delivery in [
            DeliveryCertainty::NotAttempted,
            DeliveryCertainty::Rejected,
            DeliveryCertainty::Unknown,
        ] {
            for (budget, succeed_after_rate_limit) in [(0, false), (1, false), (1, true)] {
                let (sender, events) = std::sync::mpsc::channel();
                let queue = queue().with_observer(Arc::new(CompletionObserver(sender)));
                let _ = queue.handle().snapshot().await.unwrap();
                let calls = Arc::new(AtomicUsize::new(0));
                let requests = Arc::new(AtomicUsize::new(0));
                let cleanup_calls = Arc::new(AtomicUsize::new(0));
                let direct = Arc::new(Mutex::new(Vec::new()));
                let metrics = Arc::new(DrafterMetricsCollector::default());
                let backend = SyntheticBackend {
                    path,
                    profile: backend_profile,
                    context: None,
                    primary_calls: calls.clone(),
                    actual_requests: requests.clone(),
                    delivery,
                    succeed_after_rate_limit,
                    cleanup_calls: cleanup_calls.clone(),
                };
                let limiter = SyntheticLimiter {
                    profile: limiter_profile,
                    local: InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO),
                    outbound: DrafterOutboundLimiter::new(queue.clone()),
                    direct_feedback: direct.clone(),
                };
                let (mut owner, _sink) = Drafter::snapshots_with_observer(
                    backend,
                    limiter,
                    DraftConfig {
                        terminal_retry_budget: budget,
                        terminal_timeout: Duration::from_secs(5),
                        request_timeout: Duration::from_millis(40),
                        ..DraftConfig::default()
                    },
                    metrics.clone(),
                )
                .unwrap();
                // Literal independent expected table: safe explicit refusal
                // permits retry when budget>0; unknown delivery never does.
                let can_retry = match delivery {
                    DeliveryCertainty::NotAttempted | DeliveryCertainty::Rejected => budget > 0,
                    DeliveryCertainty::Unknown => false,
                };
                let success = can_retry && succeed_after_rate_limit;
                let expected_attempts = if can_retry { 2 } else { 1 };
                let expected_feedback = if success { 1 } else { expected_attempts };
                let result = match path {
                    Path::Commit => {
                        let outcome = timeout(
                            Duration::from_secs(6),
                            owner.commit_segment("synthetic".to_owned()),
                        )
                        .await
                        .expect("bounded synthetic commit result");
                        match outcome {
                            Ok(output) if output == "synthetic" => true,
                            Err(DraftCommitError::Backend {
                                class: DrafterErrorClass::RetryAfter { delay, scope },
                                delivery: actual,
                                ..
                            }) => {
                                assert_eq!(
                                    (actual, delay, scope),
                                    (delivery, DELAY, DrafterRateLimitScope::Global)
                                );
                                false
                            }
                            other => panic!("unexpected typed commit outcome: {other:?}"),
                        }
                    }
                    Path::Finish => {
                        let outcome =
                            timeout(Duration::from_secs(6), owner.finish("synthetic".to_owned()))
                                .await
                                .expect("bounded synthetic finish result");
                        match outcome {
                            Ok(output) if output == "synthetic" => true,
                            Err(DraftFinishError::Backend {
                                class: DrafterErrorClass::RetryAfter { delay, scope },
                                delivery: actual,
                                ..
                            }) => {
                                assert_eq!(
                                    (actual, delay, scope),
                                    (delivery, DELAY, DrafterRateLimitScope::Global)
                                );
                                false
                            }
                            other => panic!("unexpected typed finish outcome: {other:?}"),
                        }
                    }
                    _ => unreachable!("terminal-only matrix"),
                };
                assert_eq!(
                    calls.load(Ordering::SeqCst),
                    expected_attempts,
                    "terminal RetryAfter certainty must gate repeated operation; {path:?} \
                     {delivery:?} {backend_profile:?} {limiter_profile:?} budget={budget}"
                );
                assert_eq!(requests.load(Ordering::SeqCst), expected_attempts);
                assert_eq!(result, success, "terminal delivery result certainty");
                // Keep established failed-terminal cleanup behavior. Never
                // clean up a potentially applied ambiguous terminal delivery.
                assert_eq!(
                    cleanup_calls.load(Ordering::SeqCst),
                    usize::from(!success && delivery != DeliveryCertainty::Unknown),
                    "terminal cleanup requires confirmed no effect"
                );
                assert_eq!(metrics.snapshot().rate_limit_count, expected_feedback as u64);
                let direct = direct.lock().unwrap().clone();
                let snapshot = queue.handle().snapshot().await.unwrap();
                assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
                let completions = completions(&queue, events).await;
                if limiter_profile == LimiterProfile::Local {
                    assert_eq!(
                        direct,
                        vec![(DrafterRateLimitScope::Global, DELAY); expected_feedback]
                    );
                    assert!(completions.is_empty());
                } else {
                    assert!(direct.is_empty(), "owned receipt must not double-apply feedback");
                    let mut expected = vec![retry_completion(); expected_feedback];
                    if success {
                        expected.push(OutboundCompletion::Success);
                    }
                    assert_eq!(completions, expected, "one actual queue completion per callback");
                }
            }
        }
    }
}

#[tokio::test(start_paused = true)]
async fn commit_retry_after_requires_known_delivery_certainty() {
    terminal_rate_limit_certainty_matrix(Path::Commit).await;
}

#[tokio::test(start_paused = true)]
async fn finish_retry_after_requires_known_delivery_certainty() {
    terminal_rate_limit_certainty_matrix(Path::Finish).await;
}

// The same independent rate-limit/certainty distinction applies to both
// changed-preview and watchdog-refresh retries. This is a separate proposed
// behavioral extension; do not broaden explicitly retry-safe transient edits.
#[tokio::test(start_paused = true)]
async fn preview_and_refresh_retry_after_require_known_delivery_certainty() {
    for path in [Path::Preview, Path::Refresh] {
        for (backend_profile, limiter_profile) in [
            (BackendProfile::Legacy, LimiterProfile::Local),
            (BackendProfile::Legacy, LimiterProfile::QueueOwned),
            (BackendProfile::ContextExecuted, LimiterProfile::QueueOwned),
        ] {
            for delivery in [
                DeliveryCertainty::NotAttempted,
                DeliveryCertainty::Rejected,
                DeliveryCertainty::Unknown,
            ] {
                let (sender, events) = std::sync::mpsc::channel();
                let queue = queue().with_observer(Arc::new(CompletionObserver(sender)));
                let _ = queue.handle().snapshot().await.unwrap();
                let calls = Arc::new(AtomicUsize::new(0));
                let requests = Arc::new(AtomicUsize::new(0));
                let cleanup_calls = Arc::new(AtomicUsize::new(0));
                let direct = Arc::new(Mutex::new(Vec::new()));
                let metrics = Arc::new(DrafterMetricsCollector::default());
                let backend = SyntheticBackend {
                    path,
                    profile: backend_profile,
                    context: None,
                    primary_calls: calls.clone(),
                    actual_requests: requests.clone(),
                    delivery,
                    succeed_after_rate_limit: false,
                    cleanup_calls: cleanup_calls.clone(),
                };
                let limiter = SyntheticLimiter {
                    profile: limiter_profile,
                    local: InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO),
                    outbound: DrafterOutboundLimiter::new(queue.clone()),
                    direct_feedback: direct.clone(),
                };
                let (owner, sink) = Drafter::snapshots_with_observer(
                    backend,
                    limiter,
                    DraftConfig {
                        min_update_interval: Duration::from_millis(1),
                        coalesce_window: Duration::from_millis(1),
                        refresh_interval: Duration::from_millis(80),
                        request_timeout: Duration::from_millis(40),
                        max_consecutive_preview_failures: Some(2),
                        ..DraftConfig::default()
                    },
                    metrics.clone(),
                )
                .unwrap();
                sink.push("synthetic".to_owned()).unwrap();
                let expected_failures = match delivery {
                    DeliveryCertainty::Unknown => 1,
                    DeliveryCertainty::NotAttempted | DeliveryCertainty::Rejected => 2,
                };
                if path == Path::Refresh {
                    owner.flush().await.unwrap();
                    timeout(Duration::from_secs(3), async {
                        while metrics.snapshot().rate_limit_count < expected_failures as u64 {
                            tokio::time::sleep(Duration::from_millis(1)).await;
                        }
                    })
                    .await
                    .unwrap();
                } else {
                    assert!(matches!(
                        timeout(Duration::from_secs(3), owner.flush()).await.unwrap(),
                        Err(DraftFlushError::PreviewDisabled)
                    ));
                }
                // Give any unintended later preview/refresh an actual timer
                // opportunity, without creating a new dirty revision.
                tokio::time::advance(Duration::from_secs(2)).await;
                for _ in 0..256 {
                    tokio::task::yield_now().await;
                }
                let expected_attempts = expected_failures + usize::from(path == Path::Refresh);
                assert_eq!(
                    calls.load(Ordering::SeqCst),
                    expected_attempts,
                    "RetryAfter certainty must gate repeated preview; {path:?} {delivery:?} \
                     {backend_profile:?} {limiter_profile:?}"
                );
                assert_eq!(requests.load(Ordering::SeqCst), expected_attempts);
                assert_eq!(cleanup_calls.load(Ordering::SeqCst), 0);
                assert_eq!(metrics.snapshot().rate_limit_count, expected_failures as u64);
                let error_metrics = metrics.error_snapshot();
                assert_eq!(error_metrics.retry_after_errors, expected_failures as u64);
                let observed_certainty = match delivery {
                    DeliveryCertainty::NotAttempted => error_metrics.not_attempted_errors,
                    DeliveryCertainty::Rejected => error_metrics.rejected_errors,
                    DeliveryCertainty::Unknown => error_metrics.unknown_delivery_errors,
                };
                assert_eq!(observed_certainty, expected_failures as u64);
                let snapshot = queue.handle().snapshot().await.unwrap();
                assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
                let direct = direct.lock().unwrap().clone();
                let actual = completions(&queue, events).await;
                if limiter_profile == LimiterProfile::Local {
                    assert_eq!(
                        direct,
                        vec![(DrafterRateLimitScope::Global, DELAY); expected_failures]
                    );
                    assert!(actual.is_empty());
                } else {
                    assert!(direct.is_empty());
                    let mut expected = Vec::new();
                    if path == Path::Refresh {
                        expected.push(OutboundCompletion::Success);
                    }
                    expected.extend(std::iter::repeat_n(retry_completion(), expected_failures));
                    assert_eq!(actual, expected);
                }
                drop(owner);
            }
        }
    }
}
