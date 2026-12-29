use std::{
    future::Future,
    marker::PhantomData,
    panic::{catch_unwind, AssertUnwindSafe},
    pin::Pin,
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc, Mutex,
    },
    time::Duration,
};

use tokio::{
    sync::{mpsc, oneshot, Notify},
    time::Instant,
};

#[cfg(feature = "tracing")]
use tracing::Instrument;

use super::{
    confirmation_policy::{
        classify_flush_scope, classify_rate_limit_retry, may_check_local_preview_noop,
        FlushScopeDecision, RateLimitRetryDecision,
    },
    observer::{next_instance_id, DrafterErrorEvent},
    outbound::{RequestProgressReceipt, RetryFeedbackReceipt},
    preview_failure_policy::{count_after_observation, limit_reached},
    source::FlushTarget,
    AccumulatorSource, CleanupFailure, DeliveryCertainty, DraftAbortError, DraftCommitError,
    DraftConfig, DraftFinishError, DraftFlushError, DraftPushError, DraftRevision, DraftStartError,
    DrafterAcquireError, DrafterBackend, DrafterCapabilities, DrafterErrorClass,
    DrafterErrorDisposition, DrafterEvent, DrafterEventKind, DrafterGeneration, DrafterObserver,
    DrafterOperation, DrafterPermit, DrafterPermitCompletion, DrafterPriority, DrafterRateLimitKey,
    DrafterRateLimiter, DrafterRequestClass, DrafterRequestContext, DrafterTerminalOutcome,
    PreviewOutcome, PreviewSource, ReplacePreview,
};
use teloxide_core::types::MessageGenerationStopped;

mod terminal;

/// A cloneable synchronous producer handle.
pub struct DraftSink<U> {
    apply: Arc<dyn Fn(U) -> Result<DraftRevision, DraftPushError> + Send + Sync>,
}

impl<U> Clone for DraftSink<U> {
    fn clone(&self) -> Self {
        Self { apply: Arc::clone(&self.apply) }
    }
}

impl<U> DraftSink<U> {
    pub(crate) fn new(
        apply: impl Fn(U) -> Result<DraftRevision, DraftPushError> + Send + Sync + 'static,
    ) -> Self {
        Self { apply: Arc::new(apply) }
    }

    /// Replace the latest preview snapshot.
    pub fn update(&self, preview: U) -> Result<DraftRevision, DraftPushError> {
        (self.apply)(preview)
    }

    /// Push one semantic update into an accumulator source.
    pub fn push(&self, update: U) -> Result<DraftRevision, DraftPushError> {
        (self.apply)(update)
    }
}

enum Command<B: DrafterBackend> {
    Flush {
        target: FlushTarget,
        reply: oneshot::Sender<Result<DraftRevision, DraftFlushError>>,
    },
    Commit {
        final_payload: B::Final,
        reply: oneshot::Sender<Result<B::SegmentOutput, DraftCommitError<B::Error>>>,
    },
    Finish {
        final_payload: B::Final,
        reply: oneshot::Sender<Result<B::Output, DraftFinishError<B::Error>>>,
    },
    Abort {
        reply: oneshot::Sender<Result<(), DraftAbortError<B::Error>>>,
    },
}

struct FlushWaiter {
    target: DraftRevision,
    reply: oneshot::Sender<Result<DraftRevision, DraftFlushError>>,
}

fn prune_closed_flush_waiters(waiters: &mut Vec<FlushWaiter>) {
    waiters.retain(|waiter| !waiter.reply.is_closed());
}

fn has_live_flush_demand(waiters: &[FlushWaiter], last_delivered: DraftRevision) -> bool {
    waiters.iter().any(|waiter| !waiter.reply.is_closed() && waiter.target > last_delivered)
}

/// Drop closes the receiving end before waking the worker. A cancellation
/// must not leave the worker observing a still-live flush demand.
struct FlushReplyWait<'a> {
    receiver: oneshot::Receiver<Result<DraftRevision, DraftFlushError>>,
    cancelled: &'a Notify,
    completed: bool,
}

impl Drop for FlushReplyWait<'_> {
    fn drop(&mut self) {
        self.receiver.close();
        if !self.completed {
            self.cancelled.notify_one();
        }
    }
}

enum PreviewRunResult<B: DrafterBackend> {
    Idle,
    Continue,
    Command(Option<Command<B>>),
}

enum TerminalWait {
    Permit(DrafterPermit, Instant),
    AcquireError(DrafterAcquireError),
    Deadline,
    Cancelled,
}

enum TerminalCall<T, E> {
    Completed(Result<T, E>),
    RequestTimeout,
    Deadline,
    Cancelled,
}

enum TerminalFailure {
    RequestTimeout,
    Deadline(DeliveryCertainty),
}

enum TerminalOutcome<T, E> {
    Success(Result<T, teloxide_core::types::MessageId>),
    AcceptedWithoutId,
    /// Backend failure with its classification carried in the variant
    /// (#263) — the disposition is constructed at the failure site, so
    /// correlation with a separately-threaded variable cannot drift.
    Backend {
        error: E,
        disposition: DrafterErrorDisposition,
    },
    RateLimiter(DrafterAcquireError),
    Synthetic {
        failure: TerminalFailure,
        disposition: DrafterErrorDisposition,
    },
}

impl<T, E> TerminalOutcome<T, E> {
    /// The final failure disposition carried by this outcome, if any.
    /// `RateLimiter` outcomes carry none by construction (no backend
    /// error was classified); retry-history disposition for the final
    /// error event is tracked separately by the caller.
    fn disposition(&self) -> Option<DrafterErrorDisposition> {
        match self {
            TerminalOutcome::Backend { disposition, .. }
            | TerminalOutcome::Synthetic { disposition, .. } => Some(*disposition),
            TerminalOutcome::Success(_)
            | TerminalOutcome::RateLimiter(_)
            | TerminalOutcome::AcceptedWithoutId => None,
        }
    }
}

fn terminal_delivery_certainty<T, E>(outcome: &TerminalOutcome<T, E>) -> Option<DeliveryCertainty> {
    match outcome {
        TerminalOutcome::Success(_) | TerminalOutcome::AcceptedWithoutId => None,
        TerminalOutcome::Backend { disposition, .. } => Some(disposition.delivery),
        TerminalOutcome::RateLimiter(_) => Some(DeliveryCertainty::NotAttempted),
        TerminalOutcome::Synthetic { failure: TerminalFailure::RequestTimeout, .. } => {
            Some(DeliveryCertainty::Unknown)
        }
        TerminalOutcome::Synthetic { failure: TerminalFailure::Deadline(delivery), .. } => {
            Some(*delivery)
        }
    }
}

async fn complete_permit<L>(limiter: &L, permit: DrafterPermit, completion: DrafterPermitCompletion)
where
    L: DrafterRateLimiter,
{
    let retry_after = match completion {
        DrafterPermitCompletion::RetryAfter { scope, duration } => Some((scope, duration)),
        _ => None,
    };
    // The particular lease, not the limiter capability, owns completion.
    let completion_owned = permit.owns_retry_after_completion();
    permit.complete(completion).await;
    if let Some((scope, duration)) = retry_after {
        if !completion_owned {
            apply_retry_feedback(limiter, scope, duration, None);
        }
    }
}

fn split_request_context<L>(
    limiter: &L,
    permit: DrafterPermit,
    key: super::DrafterRateLimitKey,
    priority: DrafterPriority,
    request_timeout: Duration,
) -> (Option<DrafterPermit>, Option<DrafterRequestContext>)
where
    L: DrafterRateLimiter,
{
    match limiter.request_context(permit, key, priority) {
        Ok(context) => (None, Some(context.with_request_timeout(request_timeout))),
        Err(permit) => (Some(permit), None),
    }
}

fn request_scheduler_enabled<L, B>(limiter: &L, backend: Option<&B>) -> bool
where
    L: DrafterRateLimiter,
    B: DrafterBackend,
{
    limiter.uses_request_scheduler()
        && backend.is_some_and(DrafterBackend::supports_request_scheduler)
}

fn apply_retry_feedback<L>(
    limiter: &L,
    scope: super::DrafterRateLimitScope,
    delay: Duration,
    feedback: Option<&RetryFeedbackReceipt>,
) where
    L: DrafterRateLimiter,
{
    if !feedback.is_some_and(|receipt| receipt.take_matching(scope, delay)) {
        limiter.penalize(scope, delay);
    }
}

async fn complete_optional_permit<L>(
    limiter: &L,
    permit: &mut Option<DrafterPermit>,
    completion: DrafterPermitCompletion,
    feedback: Option<&RetryFeedbackReceipt>,
) where
    L: DrafterRateLimiter,
{
    if let Some(permit) = permit.take() {
        complete_permit(limiter, permit, completion).await;
    } else if let DrafterPermitCompletion::RetryAfter { scope, duration } = completion {
        // A transferred permit is not evidence that the observed request
        // actually completed through an owning lease.
        apply_retry_feedback(limiter, scope, duration, feedback);
    }
}

async fn acquire_request_context<L>(
    limiter: &L,
    key: super::DrafterRateLimitKey,
    priority: DrafterPriority,
    request_class: DrafterRequestClass,
    request_timeout: Duration,
) -> Result<DrafterRequestContext, DrafterAcquireError>
where
    L: DrafterRateLimiter,
{
    let permit = limiter.acquire(key, priority, request_class).await?;
    match limiter.request_context(permit, key, priority) {
        Ok(context) => Ok(context.with_request_timeout(request_timeout)),
        Err(permit) => {
            // Context-only cleanup never reached the backend. The returned
            // lease proves that no request was started; refund explicitly.
            complete_permit(limiter, permit, DrafterPermitCompletion::NoRequest).await;
            Err(DrafterAcquireError::InvalidConfiguration)
        }
    }
}

#[path = "timer_deadline_policy.rs"]
mod timer_deadline_policy;

/// Check the exact timer value and the rounding headroom required by Tokio.
pub(super) fn checked_timer_deadline(now: Instant, period: Duration) -> Option<Instant> {
    let candidate = now.checked_add(period);
    let rounding_fits = candidate
        .is_some_and(|deadline| deadline.checked_add(Duration::from_nanos(999_999)).is_some());
    timer_deadline_policy::admit_deadline(candidate, rounding_fits)
}

pub(super) fn checked_enclosed_timer_deadline(
    now: Instant,
    period: Duration,
    enclosing: Instant,
) -> Instant {
    timer_deadline_policy::enclosed_deadline(checked_timer_deadline(now, period), enclosing)
}

/// The platform samples the actual enclosing deadline; the pure policy
/// treats equality as expired. Never infer admission from a ready permit.
pub(super) fn enclosing_deadline_allows_start(deadline: Option<Instant>) -> bool {
    timer_deadline_policy::allow_enclosing_start(
        deadline.map(|deadline| Instant::now() >= deadline),
    )
}

struct CleanupOperationReceipts {
    feedback: RetryFeedbackReceipt,
    progress: RequestProgressReceipt,
}

async fn wait_for_terminal_permit<L, R>(
    limiter: &L,
    key: super::DrafterRateLimitKey,
    priority: DrafterPriority,
    request_class: DrafterRequestClass,
    reply: &mut oneshot::Sender<R>,
    deadline: Option<Instant>,
    retry_not_before: Option<Instant>,
) -> TerminalWait
where
    L: DrafterRateLimiter,
{
    let Some(deadline) = deadline else {
        return if reply.is_closed() { TerminalWait::Cancelled } else { TerminalWait::Deadline };
    };
    if let Some(retry_not_before) = retry_not_before.filter(|retry| *retry > Instant::now()) {
        tokio::select! {
            biased;
            _ = reply.closed() => return TerminalWait::Cancelled,
            _ = tokio::time::sleep_until(deadline) => return TerminalWait::Deadline,
            _ = tokio::time::sleep_until(retry_not_before) => {},
        }
    }

    tokio::select! {
        biased;
        _ = reply.closed() => TerminalWait::Cancelled,
        _ = tokio::time::sleep_until(deadline) => TerminalWait::Deadline,
        permit = limiter.acquire(key, priority, request_class) => match permit {
            Ok(permit) => TerminalWait::Permit(permit, deadline),
            Err(error) => TerminalWait::AcquireError(error),
        },
    }
}

async fn await_terminal_call<F, T, E, R>(
    mut future: Pin<Box<F>>,
    request_timeout: Option<Duration>,
    deadline: Instant,
    reply: &mut oneshot::Sender<R>,
) -> TerminalCall<T, E>
where
    F: Future<Output = Result<T, E>>,
{
    // Require heap-pinned terminal state at the boundary, rather than
    // relying on every caller to remember the debug/nightly stack budget.
    // Both timeout wrappers borrow the same future.
    let call = async {
        match request_timeout.and_then(|period| checked_timer_deadline(Instant::now(), period)) {
            Some(request_deadline) => {
                tokio::time::timeout_at(request_deadline, future.as_mut()).await.map_err(|_| ())
            }
            // An unrepresentable inner deadline cannot be earlier than this
            // operation's checked absolute bound; let the outer timer classify it.
            None => Ok(future.as_mut().await),
        }
    };
    tokio::select! {
        biased;
        _ = reply.closed() => TerminalCall::Cancelled,
        result = tokio::time::timeout_at(deadline, call) => match result {
            Ok(Ok(result)) => TerminalCall::Completed(result),
            Ok(Err(_)) => TerminalCall::RequestTimeout,
            Err(_) => TerminalCall::Deadline,
        },
    }
}

/// A preview retry gate expressed as elapsed time rather than an absolute
/// Instant: even a server delay beyond the clock horizon is never shortened.
#[derive(Clone, Copy)]
struct PreviewRetryDelay {
    started: Instant,
    delay: Duration,
}

impl PreviewRetryDelay {
    fn new(delay: Duration) -> Self {
        Self { started: Instant::now(), delay }
    }

    fn remaining(self, now: Instant) -> Duration {
        self.delay.saturating_sub(now.saturating_duration_since(self.started))
    }
}

// Retry and preview readiness are separate from wake scheduling. An
// unrepresentable wake time must not make pending work ready early.
const PREVIEW_RECHECK_INTERVAL: Duration = Duration::from_secs(86_400);

fn preview_wait_remaining(now: Instant, started: Instant, delay: Duration) -> Duration {
    if now < started {
        started.duration_since(now).saturating_add(delay)
    } else {
        delay.saturating_sub(now.duration_since(started))
    }
}

/// Unknown preview delivery is retryable only when the operation has an
/// addressable, already-established target (or uses the native draft mode).
fn preview_timeout_retry_safe(
    mode: super::DrafterMode,
    request_class: DrafterRequestClass,
    has_message_id: bool,
) -> bool {
    matches!(mode, super::DrafterMode::NativeDraft)
        || (request_class == DrafterRequestClass::Mutation && has_message_id)
}

fn preview_checkpoint(now: Instant, remaining: Duration) -> Option<Instant> {
    checked_timer_deadline(now, remaining)
        .or_else(|| checked_timer_deadline(now, PREVIEW_RECHECK_INTERVAL))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WorkerPreviewState {
    Enabled,
    Disabled,
    AcceptedWithoutId(DraftRevision),
}

impl WorkerPreviewState {
    fn flush_error(self, target: DraftRevision) -> Option<DraftFlushError> {
        match self {
            Self::Enabled => None,
            Self::AcceptedWithoutId(accepted_revision) if target <= accepted_revision => {
                Some(DraftFlushError::AcceptedWithoutId { accepted_revision })
            }
            Self::Disabled | Self::AcceptedWithoutId(_) => Some(DraftFlushError::PreviewDisabled),
        }
    }

    fn accepted_without_id(self) -> bool {
        matches!(self, Self::AcceptedWithoutId(_))
    }
}

// Owned by the worker future even before it is first polled. Cancellation or
// a backend unwind must not leave the built-in source/generation live. Close
// does not invoke an accumulator callback and preserves a terminal Failed gate.
struct WorkerLiveness<S: PreviewSource> {
    source: Arc<S>,
    generation: Arc<Mutex<Option<DrafterGeneration>>>,
}

impl<S: PreviewSource> Drop for WorkerLiveness<S> {
    fn drop(&mut self) {
        self.source.close();
        *self.generation.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = None;
    }
}

struct Worker<S, B, L>
where
    S: PreviewSource,
    B: DrafterBackend<Preview = S::Preview>,
    L: DrafterRateLimiter,
{
    _liveness: WorkerLiveness<S>,
    source: Arc<S>,
    source_failed: fn(&S) -> bool,
    source_flush_target: fn(&S) -> FlushTarget,
    failure_notify: Arc<Notify>,
    notify: Arc<Notify>,
    flush_cancelled: Arc<Notify>,
    command_rx: mpsc::Receiver<Command<B>>,
    backend: Option<B>,
    limiter: L,
    config: DraftConfig,
    capabilities: DrafterCapabilities,
    last_delivered: DraftRevision,
    last_attempt: Option<Instant>,
    next_watchdog: Option<Instant>,
    retry_not_before: Option<PreviewRetryDelay>,
    retry_delay: Duration,
    consecutive_preview_failures: u32,
    preview_state: WorkerPreviewState,
    flush_waiters: Vec<FlushWaiter>,
    observer: Arc<dyn DrafterObserver>,
    rate_limit_key: super::DrafterRateLimitKey,
    instance_id: u64,
    segment: u64,
    segment_counter: Arc<AtomicU64>,
    generation: Arc<Mutex<Option<DrafterGeneration>>>,
}

impl<S, B, L> Worker<S, B, L>
where
    S: PreviewSource,
    B: DrafterBackend<Preview = S::Preview>,
    L: DrafterRateLimiter,
{
    fn source_failed(&self) -> bool {
        (self.source_failed)(&self.source)
    }

    fn sync_generation(&self) {
        let generation = self.backend.as_ref().and_then(|backend| {
            backend
                .draft_id()
                .map(|draft_id| DrafterGeneration::new(self.rate_limit_key.chat_id, draft_id))
        });
        let mut current = self.generation.lock().expect("drafter generation mutex poisoned");
        *current = if self.source_failed() { None } else { generation };
    }
}

fn emit_event(observer: &Arc<dyn DrafterObserver>, event: DrafterEvent) {
    if catch_unwind(AssertUnwindSafe(|| observer.record(event))).is_err() {
        #[cfg(feature = "tracing")]
        tracing::warn!(
            target: "telorite::drafter",
            "drafter observer panicked; event was dropped"
        );
    }
}

fn emit_error_event(observer: &Arc<dyn DrafterObserver>, error: DrafterErrorEvent) {
    if catch_unwind(AssertUnwindSafe(|| observer.record_error(error))).is_err() {
        #[cfg(feature = "tracing")]
        tracing::warn!(
            target: "telorite::drafter",
            "drafter observer panicked; classified error event was dropped"
        );
    }
}

impl<S, B, L> Worker<S, B, L>
where
    S: PreviewSource,
    B: DrafterBackend<Preview = S::Preview>,
    L: DrafterRateLimiter,
{
    async fn run(mut self) {
        // Unlike ordinary update notifications, a terminal source failure
        // must wake a worker even while it awaits admission or a backend.
        // Dropping an in-flight permit keeps the existing conservative
        // CancelledAfterGrant semantics; no delivery or retry is inferred.
        let failure = Arc::clone(&self.failure_notify);
        let interrupted = tokio::select! {
            biased;
            _ = failure.notified() => true,
            _ = self.run_loop() => false,
        };
        if interrupted {
            self.record_source_failure_stop();
        }
        // The liveness guard closes and clears even if the worker unwinds.
    }

    fn record_source_failure_stop(&self) {
        // Do not call a custom backend for metadata after interrupting it.
        emit_event(
            &self.observer,
            DrafterEvent {
                instance_id: self.instance_id,
                kind: DrafterEventKind::WorkerStop,
                mode: self.capabilities.mode,
                chat_id: self.rate_limit_key.chat_id,
                segment: self.segment,
                revision: None,
                from_revision: None,
                to_revision: None,
                operation: None,
                draft_id: None,
                preview_message_id: None,
            },
        );
    }

    async fn run_loop(&mut self) {
        loop {
            prune_closed_flush_waiters(&mut self.flush_waiters);
            if self.source_failed() {
                self.record_source_failure_stop();
                return;
            }
            match self.run_due_preview().await {
                PreviewRunResult::Continue => continue,
                PreviewRunResult::Command(Some(command)) => {
                    if !self.handle_command(command).await {
                        self.record(DrafterEventKind::WorkerStop, None, None);
                        return;
                    }
                    continue;
                }
                PreviewRunResult::Command(None) => {
                    self.source.close();
                    self.record(DrafterEventKind::WorkerStop, None, None);
                    return;
                }
                PreviewRunResult::Idle => {}
            }

            let deadline = self.next_deadline();
            tokio::select! {
                biased;
                command = self.command_rx.recv() => match command {
                    Some(command) => {
                        if !self.handle_command(command).await {
                            self.record(DrafterEventKind::WorkerStop, None, None);
                            return;
                        }
                    }
                    None => {
                        self.source.close();
                        self.record(DrafterEventKind::WorkerStop, None, None);
                        return;
                    }
                },
                _ = self.notify.notified() => {},
                _ = self.flush_cancelled.notified() => {},
                _ = async {
                    if let Some(deadline) = deadline {
                        tokio::time::sleep_until(deadline).await;
                    } else {
                        std::future::pending::<()>().await;
                    }
                } => {},
            }
        }
    }

    fn record(
        &self,
        kind: DrafterEventKind,
        revision: Option<DraftRevision>,
        operation: Option<DrafterOperation>,
    ) {
        let preview_message_id = self.backend.as_ref().and_then(DrafterBackend::preview_message_id);
        self.record_with_preview_message_id(kind, revision, operation, preview_message_id);
    }

    fn record_with_preview_message_id(
        &self,
        kind: DrafterEventKind,
        revision: Option<DraftRevision>,
        operation: Option<DrafterOperation>,
        preview_message_id: Option<teloxide_core::types::MessageId>,
    ) {
        emit_event(
            &self.observer,
            DrafterEvent {
                instance_id: self.instance_id,
                kind,
                mode: self.capabilities.mode,
                chat_id: self.rate_limit_key.chat_id,
                segment: self.segment,
                revision,
                from_revision: None,
                to_revision: None,
                operation,
                draft_id: self.backend.as_ref().and_then(DrafterBackend::draft_id),
                preview_message_id,
            },
        );
    }

    fn record_error(
        &self,
        kind: DrafterEventKind,
        revision: Option<DraftRevision>,
        operation: Option<DrafterOperation>,
        disposition: DrafterErrorDisposition,
    ) {
        let preview_message_id = self.backend.as_ref().and_then(DrafterBackend::preview_message_id);
        self.record_error_with_preview_message_id(
            kind,
            revision,
            operation,
            preview_message_id,
            disposition,
        );
    }

    fn record_error_with_preview_message_id(
        &self,
        kind: DrafterEventKind,
        revision: Option<DraftRevision>,
        operation: Option<DrafterOperation>,
        preview_message_id: Option<teloxide_core::types::MessageId>,
        disposition: DrafterErrorDisposition,
    ) {
        emit_error_event(
            &self.observer,
            DrafterErrorEvent {
                event: DrafterEvent {
                    instance_id: self.instance_id,
                    kind,
                    mode: self.capabilities.mode,
                    chat_id: self.rate_limit_key.chat_id,
                    segment: self.segment,
                    revision,
                    from_revision: None,
                    to_revision: None,
                    operation,
                    draft_id: self.backend.as_ref().and_then(DrafterBackend::draft_id),
                    preview_message_id,
                },
                disposition,
            },
        );
    }

    fn record_range(
        &self,
        kind: DrafterEventKind,
        revision: Option<DraftRevision>,
        from_revision: DraftRevision,
        to_revision: DraftRevision,
        operation: Option<DrafterOperation>,
    ) {
        emit_event(
            &self.observer,
            DrafterEvent {
                instance_id: self.instance_id,
                kind,
                mode: self.capabilities.mode,
                chat_id: self.rate_limit_key.chat_id,
                segment: self.segment,
                revision,
                from_revision: Some(from_revision),
                to_revision: Some(to_revision),
                operation,
                draft_id: self.backend.as_ref().and_then(DrafterBackend::draft_id),
                preview_message_id: self
                    .backend
                    .as_ref()
                    .and_then(DrafterBackend::preview_message_id),
            },
        );
    }

    fn watchdog_due(&self, now: Instant) -> bool {
        self.capabilities.expires_without_refresh
            && self.next_watchdog.is_some_and(|deadline| now >= deadline)
    }

    fn next_deadline(&self) -> Option<Instant> {
        if self.preview_state != WorkerPreviewState::Enabled || !self.source.is_running() {
            return None;
        }

        let now = Instant::now();
        let current_revision = self.source.current_revision();
        let base_wait = if current_revision > self.last_delivered {
            let flush_requested = has_live_flush_demand(&self.flush_waiters, self.last_delivered);
            if flush_requested {
                Duration::ZERO
            } else {
                preview_wait_remaining(
                    now,
                    self.source.dirty_since().unwrap_or(now),
                    self.config.coalesce_window,
                )
            }
        } else {
            self.next_watchdog?.saturating_duration_since(now)
        };
        // Dirty coalescing cannot postpone an already confirmed expiring
        // preview's maintenance deadline. Cadence and retry gates still apply.
        let base_wait = self
            .next_watchdog
            .map_or(base_wait, |deadline| base_wait.min(deadline.saturating_duration_since(now)));
        let cadence_wait = self.last_attempt.map_or(Duration::ZERO, |last_attempt| {
            preview_wait_remaining(now, last_attempt, self.config.min_update_interval)
        });
        let retry_wake = self
            .retry_not_before
            .map_or(Duration::ZERO, |retry| retry.remaining(now).min(PREVIEW_RECHECK_INTERVAL));
        preview_checkpoint(now, base_wait.max(cadence_wait).max(retry_wake))
    }

    /// Ordinary changed-preview coalescing is independent of a refresh
    /// already waiting for admission. A dirty source before its coalescing
    /// boundary remains eligible for refresh without priority promotion.
    fn ordinary_changed_wait(&self, now: Instant) -> Option<Duration> {
        if self.source.current_revision() <= self.last_delivered {
            return None;
        }
        self.source
            .dirty_since()
            .map(|since| preview_wait_remaining(now, since, self.config.coalesce_window))
    }

    async fn run_due_preview(&mut self) -> PreviewRunResult<B> {
        if !self.source.is_running() {
            return PreviewRunResult::Idle;
        }

        if self.preview_state != WorkerPreviewState::Enabled {
            self.complete_flushes();
            return PreviewRunResult::Idle;
        }

        let now = Instant::now();
        let current_revision = self.source.current_revision();
        let changed = current_revision > self.last_delivered;
        let flush_requested = has_live_flush_demand(&self.flush_waiters, self.last_delivered);
        let coalesced_due = changed
            && self.source.dirty_since().is_some_and(|since| {
                preview_wait_remaining(now, since, self.config.coalesce_window).is_zero()
            });
        let cadence_due = self.last_attempt.is_none_or(|last_attempt| {
            preview_wait_remaining(now, last_attempt, self.config.min_update_interval).is_zero()
        });
        let retry_due = self.retry_not_before.is_none_or(|retry| retry.remaining(now).is_zero());
        let changed_due = changed && (flush_requested || coalesced_due) && cadence_due && retry_due;
        let refresh_due = self.watchdog_due(now) && cadence_due && retry_due;
        // A cancelled flush must not cancel an independently due refresh.
        let flush_only = changed_due && !coalesced_due && !refresh_due;
        if !changed_due && !refresh_due {
            self.complete_flushes();
            return PreviewRunResult::Idle;
        }

        let reason =
            if changed_due { DrafterOperation::Preview } else { DrafterOperation::Refresh };
        let priority = if changed_due {
            DrafterPriority::ChangedPreview
        } else {
            DrafterPriority::RefreshPreview
        };
        let Some(backend) = self.backend.as_ref() else {
            return PreviewRunResult::Idle;
        };
        let key = backend.rate_limit_key();
        let request_class = backend.first_request_class(reason);
        let request_scheduling = request_scheduler_enabled(&self.limiter, self.backend.as_ref());
        // A local payload match cannot refresh an expiring external preview.
        // Use the same operation-level guard before and after the permit.
        let may_check_noop = may_check_local_preview_noop(request_scheduling, refresh_due);
        let no_op_revision = if may_check_noop && backend.may_skip_preview() {
            self.source.snapshot().and_then(|snapshot| {
                backend.preview_is_noop(&snapshot.preview).then_some(snapshot.revision)
            })
        } else {
            None
        };
        if self.source_failed() {
            return PreviewRunResult::Continue;
        }
        if let Some(revision) = no_op_revision {
            self.acknowledge_preview(revision);
            self.complete_flushes();
            return PreviewRunResult::Continue;
        }
        let acquisition = {
            let acquire = self.limiter.acquire(key, priority, request_class);
            tokio::pin!(acquire);
            loop {
                // A plain sink update, unlike a Flush command, may first
                // become independently eligible after coalescing. Keep the
                // exact refresh acquire while that window is not yet due.
                let changed_recheck = if changed_due {
                    None
                } else {
                    let now = Instant::now();
                    match self.ordinary_changed_wait(now) {
                        Some(wait) if wait.is_zero() => return PreviewRunResult::Continue,
                        Some(wait) => preview_checkpoint(now, wait),
                        None => None,
                    }
                };
                tokio::select! {
                    permit = &mut acquire => break permit,
                    command = self.command_rx.recv() => match command {
                        Some(Command::Flush { target, reply })
                            if reply.is_closed()
                                || changed_due
                                || target.revision <= self.last_delivered
                                || !self.is_current_flush_target(&target) =>
                        {
                            // A compatible live demand joins this exact acquisition.
                            // A newly changed revision during a pending refresh still
                            // re-enters the loop with ChangedPreview priority/class.
                            prune_closed_flush_waiters(&mut self.flush_waiters);
                            if let Some(waiter) = self.accept_flush(target, reply) {
                                self.flush_waiters.push(waiter);
                            }
                        }
                        command => return PreviewRunResult::Command(command),
                    },
                    _ = self.notify.notified(), if !changed_due => {},
                    _ = async {
                        if let Some(deadline) = changed_recheck {
                            tokio::time::sleep_until(deadline).await;
                        } else {
                            std::future::pending::<()>().await;
                        }
                    }, if !changed_due => {},
                    _ = self.flush_cancelled.notified() => {
                        prune_closed_flush_waiters(&mut self.flush_waiters);
                        // Preserve the very same acquisition while a live
                        // flush or ordinary coalesced preview still needs it.
                        if flush_only
                            && !self.watchdog_due(Instant::now())
                            && !has_live_flush_demand(&self.flush_waiters, self.last_delivered)
                            && !self.source.dirty_since().is_some_and(|since| {
                                preview_wait_remaining(
                                    Instant::now(),
                                    since,
                                    self.config.coalesce_window,
                                ).is_zero()
                            })
                        {
                            return PreviewRunResult::Continue;
                        }
                    }
                }
            }
        };
        let permit = match acquisition {
            Ok(permit) => permit,
            Err(error) => {
                self.retry_not_before = Some(PreviewRetryDelay::new(self.retry_delay));
                self.fail_flushes(error);
                return PreviewRunResult::Continue;
            }
        };

        // Grant and cancellation can both become ready in one select poll.
        // Re-evaluate the urgency before any backend call; a vanished flush
        // does not cancel the underlying dirty revision or an ordinary due
        // preview. A granted but unused reservation is explicitly refunded.
        prune_closed_flush_waiters(&mut self.flush_waiters);
        if !self.source.is_running()
            || (flush_only
                && !self.watchdog_due(Instant::now())
                && !has_live_flush_demand(&self.flush_waiters, self.last_delivered)
                && !self.source.dirty_since().is_some_and(|since| {
                    preview_wait_remaining(Instant::now(), since, self.config.coalesce_window)
                        .is_zero()
                }))
        {
            complete_permit(&self.limiter, permit, DrafterPermitCompletion::NoRequest).await;
            return PreviewRunResult::Continue;
        }

        if !changed_due
            && self.ordinary_changed_wait(Instant::now()).is_some_and(|wait| wait.is_zero())
        {
            complete_permit(&self.limiter, permit, DrafterPermitCompletion::NoRequest).await;
            return PreviewRunResult::Continue;
        }

        // The state is intentionally read only now. Updates that arrived while
        // waiting for the shared limiter therefore replace the stale payload.
        let Some(snapshot) = self.source.snapshot() else {
            complete_permit(&self.limiter, permit, DrafterPermitCompletion::NoRequest).await;
            // None from a failed callback is not an acknowledged empty preview.
            if self.source_failed() {
                return PreviewRunResult::Continue;
            }
            self.last_delivered = current_revision;
            self.source.mark_delivered(current_revision);
            self.next_watchdog = None;
            self.complete_flushes();
            return PreviewRunResult::Continue;
        };
        if self.source_failed() {
            complete_permit(&self.limiter, permit, DrafterPermitCompletion::NoRequest).await;
            return PreviewRunResult::Continue;
        }
        if !changed_due
            && self.ordinary_changed_wait(Instant::now()).is_some_and(|wait| wait.is_zero())
        {
            complete_permit(&self.limiter, permit, DrafterPermitCompletion::NoRequest).await;
            return PreviewRunResult::Continue;
        }
        // Admission can span the watchdog boundary. Preserve the already
        // admitted operation/class but never locally skip required maintenance.
        let refresh_due_after_grant = refresh_due || self.watchdog_due(Instant::now());
        if may_check_local_preview_noop(request_scheduling, refresh_due_after_grant)
            && self.backend.as_ref().is_some_and(|backend| {
                backend.may_skip_preview() && backend.preview_is_noop(&snapshot.preview)
            })
        {
            complete_permit(&self.limiter, permit, DrafterPermitCompletion::NoRequest).await;
            self.acknowledge_preview(snapshot.revision);
            self.complete_flushes();
            return PreviewRunResult::Continue;
        }
        // A single real request fulfils both obligations when changed-preview
        // and watchdog eligibility coincide, without changing its admission class.
        let operation = reason;
        let (mut permit, mut request_context) = if request_scheduling {
            split_request_context(&self.limiter, permit, key, priority, self.config.request_timeout)
        } else {
            (Some(permit), None)
        };
        // Capabilities are only a hint: a returned permit retains
        // operation-level ownership, including its request timeout.
        let request_deadline = if request_context.is_some() {
            None
        } else {
            let Some(deadline) =
                checked_timer_deadline(Instant::now(), self.config.request_timeout)
            else {
                complete_optional_permit(
                    &self.limiter,
                    &mut permit,
                    DrafterPermitCompletion::NoRequest,
                    None,
                )
                .await;
                let disposition = DrafterErrorDisposition {
                    class: DrafterErrorClass::Permanent,
                    delivery: DeliveryCertainty::NotAttempted,
                };
                self.record_error(
                    DrafterEventKind::PreviewError,
                    Some(snapshot.revision),
                    Some(operation),
                    disposition,
                );
                self.handle_preview_error(disposition, operation);
                return PreviewRunResult::Continue;
            };
            Some(deadline)
        };
        let primary_feedback =
            request_context.as_mut().map(DrafterRequestContext::track_retry_feedback);
        if request_scheduling {
            self.backend
                .as_mut()
                .expect("backend exists after preview snapshot")
                .set_request_context(request_context);
        }

        // Take this evidence before the call. A local revision is not a
        // delivery acknowledgement, and a timed-out call may mutate a backend.
        let retry_safe_after_timeout = self.backend.as_ref().is_some_and(|backend| {
            preview_timeout_retry_safe(
                self.capabilities.mode,
                backend.first_request_class(operation),
                backend.preview_message_id().is_some(),
            )
        });
        self.last_attempt = Some(Instant::now());
        self.retry_not_before = None;
        // Refresh denotes an operation actually starting to perform due
        // maintenance, even when that operation is admitted as Preview.
        // An abandoned/refused acquire must not count as a refresh request.
        if refresh_due_after_grant {
            self.record(
                DrafterEventKind::Refresh,
                Some(snapshot.revision),
                Some(DrafterOperation::Refresh),
            );
        }
        self.record(DrafterEventKind::PreviewStart, Some(snapshot.revision), Some(operation));
        let result = {
            let backend = self.backend.as_mut().expect("backend exists before preview");
            if let Some(deadline) = request_deadline {
                tokio::time::timeout_at(deadline, backend.update_outcome(snapshot.preview)).await
            } else {
                Ok(backend.update_outcome(snapshot.preview).await)
            }
        };

        match result {
            Ok(Ok(PreviewOutcome::AcceptedWithoutId)) => {
                complete_optional_permit(
                    &self.limiter,
                    &mut permit,
                    DrafterPermitCompletion::Success,
                    primary_feedback.as_ref(),
                )
                .await;
                self.preview_state = WorkerPreviewState::AcceptedWithoutId(snapshot.revision);
                self.next_watchdog = None;
                self.retry_not_before = None;
                self.complete_flushes();
            }
            Ok(Ok(PreviewOutcome::Acknowledged)) => {
                complete_optional_permit(
                    &self.limiter,
                    &mut permit,
                    DrafterPermitCompletion::Success,
                    primary_feedback.as_ref(),
                )
                .await;
                let skipped_from = DraftRevision(self.last_delivered.get().saturating_add(1));
                let skipped_to = DraftRevision(snapshot.revision.get().saturating_sub(1));
                self.acknowledge_preview(snapshot.revision);
                self.next_watchdog = self
                    .capabilities
                    .expires_without_refresh
                    .then(|| Instant::now() + self.config.refresh_interval);
                self.record(
                    DrafterEventKind::PreviewSuccess,
                    Some(snapshot.revision),
                    Some(operation),
                );
                if skipped_from <= skipped_to {
                    self.record_range(
                        DrafterEventKind::Coalesced,
                        Some(snapshot.revision),
                        skipped_from,
                        skipped_to,
                        Some(operation),
                    );
                }
                self.complete_flushes();
            }
            Ok(Err(error)) => {
                let is_request_timeout = self
                    .backend
                    .as_ref()
                    .expect("backend exists after preview")
                    .is_request_timeout(&error);
                if is_request_timeout {
                    complete_optional_permit(
                        &self.limiter,
                        &mut permit,
                        DrafterPermitCompletion::Failed,
                        primary_feedback.as_ref(),
                    )
                    .await;
                    let retry_safe = retry_safe_after_timeout;
                    let disposition = DrafterErrorDisposition {
                        class: DrafterErrorClass::Transient { retry_safe },
                        delivery: DeliveryCertainty::Unknown,
                    };
                    self.record_error(
                        DrafterEventKind::PreviewTimeout,
                        Some(snapshot.revision),
                        Some(operation),
                        disposition,
                    );
                    self.handle_preview_error(disposition, operation);
                } else {
                    let disposition = self
                        .backend
                        .as_ref()
                        .expect("backend exists after preview")
                        .classify_error(operation, &error);
                    let completion = match disposition.class {
                        DrafterErrorClass::RetryAfter { delay, scope } => {
                            DrafterPermitCompletion::RetryAfter { scope, duration: delay }
                        }
                        _ => DrafterPermitCompletion::Failed,
                    };
                    complete_optional_permit(
                        &self.limiter,
                        &mut permit,
                        completion,
                        primary_feedback.as_ref(),
                    )
                    .await;
                    self.record_error(
                        DrafterEventKind::PreviewError,
                        Some(snapshot.revision),
                        Some(operation),
                        disposition,
                    );
                    self.handle_preview_error(disposition, operation);
                }
            }
            Err(_) => {
                complete_optional_permit(
                    &self.limiter,
                    &mut permit,
                    DrafterPermitCompletion::Failed,
                    primary_feedback.as_ref(),
                )
                .await;
                let retry_safe = retry_safe_after_timeout;
                let disposition = DrafterErrorDisposition {
                    class: DrafterErrorClass::Transient { retry_safe },
                    delivery: DeliveryCertainty::Unknown,
                };
                self.record_error(
                    DrafterEventKind::PreviewTimeout,
                    Some(snapshot.revision),
                    Some(operation),
                    disposition,
                );
                self.handle_preview_error(disposition, operation);
            }
        }
        PreviewRunResult::Continue
    }

    // A confirmed revision ends the failure streak regardless of whether
    // the backend needed a request. Cadence, watchdog, and transport
    // observations are intentionally handled by their respective paths.
    fn acknowledge_preview(&mut self, revision: DraftRevision) {
        self.last_delivered = self.last_delivered.max(revision);
        self.source.mark_delivered(revision);
        self.retry_delay = self.config.retry_initial;
        self.consecutive_preview_failures =
            count_after_observation(self.consecutive_preview_failures, true);
        self.retry_not_before = None;
    }

    fn handle_preview_error(
        &mut self,
        disposition: DrafterErrorDisposition,
        operation: DrafterOperation,
    ) {
        self.consecutive_preview_failures =
            count_after_observation(self.consecutive_preview_failures, false);
        let exhausted = limit_reached(
            self.consecutive_preview_failures,
            self.config.max_consecutive_preview_failures,
        );
        match disposition.class {
            DrafterErrorClass::RetryAfter { delay, scope: _scope } => {
                self.record(DrafterEventKind::RetryAfter, None, Some(operation));
                self.retry_not_before = Some(PreviewRetryDelay::new(delay));
                // RetryAfter is rate-limit feedback, not evidence that the
                // preceding external operation had no effect. Keep explicit
                // retry-safe transient edit behavior below unchanged.
                if classify_rate_limit_retry(
                    matches!(
                        disposition.delivery,
                        DeliveryCertainty::NotAttempted | DeliveryCertainty::Rejected
                    ),
                    exhausted,
                ) != RateLimitRetryDecision::Retry
                {
                    self.preview_state = WorkerPreviewState::Disabled;
                    self.next_watchdog = None;
                    self.complete_flushes();
                }
            }
            DrafterErrorClass::Transient { retry_safe: true } if !exhausted => {
                self.record(DrafterEventKind::TransientRetry, None, Some(operation));
                self.retry_not_before = Some(PreviewRetryDelay::new(self.retry_delay));
                self.retry_delay = self.retry_delay.saturating_mul(2).min(self.config.retry_max);
            }
            DrafterErrorClass::Transient { retry_safe: false }
            | DrafterErrorClass::InvalidPayload
            | DrafterErrorClass::Permanent
            | DrafterErrorClass::Ambiguous
            | DrafterErrorClass::Transient { retry_safe: true } => {
                self.preview_state = WorkerPreviewState::Disabled;
                self.next_watchdog = None;
                self.complete_flushes();
            }
        }
    }

    fn fail_flushes(&mut self, error: DrafterAcquireError) {
        for waiter in self.flush_waiters.drain(..) {
            let _ = waiter.reply.send(Err(DraftFlushError::RateLimiter(error)));
        }
    }

    fn complete_flushes(&mut self) {
        let last_delivered = self.last_delivered;
        let preview_state = self.preview_state;
        let source_running = self.source.is_running();
        let observer = Arc::clone(&self.observer);
        let mode = self.capabilities.mode;
        let chat_id = self.rate_limit_key.chat_id;
        let segment = self.segment;
        let mut remaining = Vec::with_capacity(self.flush_waiters.len());
        for waiter in self.flush_waiters.drain(..) {
            if waiter.reply.is_closed() {
                continue;
            }
            if waiter.target <= last_delivered {
                if waiter.reply.send(Ok(last_delivered)).is_err() {
                    continue;
                }
                emit_event(
                    &observer,
                    DrafterEvent {
                        instance_id: self.instance_id,
                        kind: DrafterEventKind::FlushComplete,
                        mode,
                        chat_id,
                        segment,
                        revision: Some(last_delivered),
                        from_revision: None,
                        to_revision: None,
                        operation: None,
                        draft_id: self.backend.as_ref().and_then(DrafterBackend::draft_id),
                        preview_message_id: self
                            .backend
                            .as_ref()
                            .and_then(DrafterBackend::preview_message_id),
                    },
                );
            } else if let Some(error) = preview_state.flush_error(waiter.target) {
                let _ = waiter.reply.send(Err(error));
            } else if !source_running {
                let _ = waiter.reply.send(Err(DraftFlushError::PreviewDisabled));
            } else {
                remaining.push(waiter);
            }
        }
        self.flush_waiters = remaining;
    }

    // Non-awaiting admission shared by ordinary command handling and joining
    // a compatible pending preview. It does not own or replace the acquire.
    fn is_current_flush_target(&self, target: &FlushTarget) -> bool {
        let current = (self.source_flush_target)(&self.source);
        Arc::ptr_eq(&target.segment, &current.segment)
    }

    fn accept_flush(
        &self,
        target: FlushTarget,
        reply: oneshot::Sender<Result<DraftRevision, DraftFlushError>>,
    ) -> Option<FlushWaiter> {
        if reply.is_closed() {
            return None;
        }
        let decision = classify_flush_scope(
            self.is_current_flush_target(&target),
            target.revision <= self.last_delivered,
        );
        if decision == FlushScopeDecision::Retired {
            let _ = reply
                .send(Err(DraftFlushError::SegmentChanged { requested_revision: target.revision }));
            return None;
        }
        // Only a waiter admitted to this segment may compare ordinals.
        // Commit drains accepted waiters before changing segment identity.
        let target = target.revision;
        self.record(DrafterEventKind::FlushStart, Some(target), None);
        if decision == FlushScopeDecision::Confirmed {
            if reply.send(Ok(self.last_delivered)).is_ok() {
                self.record(DrafterEventKind::FlushComplete, Some(self.last_delivered), None);
            }
        } else if let Some(error) = self.preview_state.flush_error(target) {
            let _ = reply.send(Err(error));
        } else if !self.source.is_running() {
            let _ = reply.send(Err(DraftFlushError::PreviewDisabled));
        } else {
            return Some(FlushWaiter { target, reply });
        }
        None
    }

    async fn handle_command(&mut self, command: Command<B>) -> bool {
        match command {
            Command::Flush { target, reply } => {
                prune_closed_flush_waiters(&mut self.flush_waiters);
                if let Some(waiter) = self.accept_flush(target, reply) {
                    self.flush_waiters.push(waiter);
                }
                true
            }
            Command::Commit { final_payload, reply } => {
                self.handle_commit(final_payload, reply).await
            }
            Command::Finish { final_payload, reply } => {
                self.handle_finish(final_payload, reply).await
            }
            Command::Abort { reply } => self.handle_abort(reply).await,
        }
    }

    fn cleanup_request_class(&self) -> DrafterRequestClass {
        self.backend
            .as_ref()
            .expect("backend exists while acquiring cleanup")
            .first_request_class(DrafterOperation::Cleanup)
    }

    async fn run_success_cleanup(
        &mut self,
        key: DrafterRateLimitKey,
    ) -> Option<CleanupOperationReceipts> {
        let mut receipts = None;
        let request_scheduling = request_scheduler_enabled(&self.limiter, self.backend.as_ref());
        let cleanup_possible =
            self.backend.as_mut().is_some_and(DrafterBackend::prepare_cleanup_after_delivery);
        if !cleanup_possible {
            return None;
        }
        let cleanup_request_class = self.cleanup_request_class();
        if !request_scheduling {
            self.backend
                .as_mut()
                .expect("backend exists for successful cleanup")
                .set_request_context(None);
        }

        let Some(cleanup_deadline) =
            checked_timer_deadline(Instant::now(), self.config.request_timeout)
        else {
            self.record_cleanup_admission_failure(true);
            return None;
        };
        if request_scheduling {
            match tokio::time::timeout_at(
                cleanup_deadline,
                acquire_request_context(
                    &self.limiter,
                    key,
                    DrafterPriority::ChangedPreview,
                    cleanup_request_class,
                    self.config.request_timeout,
                ),
            )
            .await
            {
                Ok(Ok(mut context)) => {
                    if !enclosing_deadline_allows_start(Some(cleanup_deadline)) {
                        context.cancel_unused().await;
                        self.record_cleanup_admission_failure(true);
                        return None;
                    }
                    let operation_receipts = CleanupOperationReceipts {
                        feedback: context.track_retry_feedback(),
                        progress: context.track_request_progress(),
                    };
                    self.backend
                        .as_mut()
                        .expect("backend exists for successful cleanup")
                        .set_request_context(Some(
                            context.with_enclosing_deadline(cleanup_deadline),
                        ));
                    let result = {
                        let backend =
                            self.backend.as_mut().expect("backend exists for successful cleanup");
                        tokio::time::timeout_at(cleanup_deadline, backend.cleanup_after_delivery())
                            .await
                    };
                    self.backend
                        .as_mut()
                        .expect("backend exists after successful cleanup")
                        .set_request_context(None);
                    self.observe_success_cleanup_result(
                        result,
                        Some(&operation_receipts.feedback),
                        Some(&operation_receipts.progress),
                    );
                    receipts = Some(operation_receipts);
                }
                Ok(Err(_error)) => self.record_cleanup_admission_failure(false),
                Err(_) => self.record_cleanup_admission_failure(true),
            }
        } else {
            if !enclosing_deadline_allows_start(Some(cleanup_deadline)) {
                self.record_cleanup_admission_failure(true);
                return None;
            }
            let result = {
                let backend = self.backend.as_mut().expect("backend exists for cleanup");
                tokio::time::timeout_at(cleanup_deadline, backend.cleanup_after_delivery()).await
            };
            self.observe_success_cleanup_result(result, None, None);
        }
        receipts
    }

    fn observe_success_cleanup_result(
        &mut self,
        result: Result<Result<(), B::Error>, tokio::time::error::Elapsed>,
        feedback: Option<&RetryFeedbackReceipt>,
        progress: Option<&super::outbound::RequestProgressReceipt>,
    ) {
        match result {
            Ok(Ok(())) => {}
            Ok(Err(error)) => {
                if self.cleanup_local_timeout(&error, progress) {
                    self.record_cleanup_operation_timeout(progress);
                    return;
                }
                let (disposition, preview_message_id) = {
                    let backend = self.backend.as_ref().expect("backend exists after cleanup");
                    (
                        backend.classify_error(DrafterOperation::Cleanup, &error),
                        backend.preview_message_id(),
                    )
                };
                self.observe_cleanup_disposition(disposition, preview_message_id, feedback);
            }
            Err(_) => self.record_cleanup_operation_timeout(progress),
        }
    }

    fn cleanup_local_timeout(
        &self,
        error: &B::Error,
        progress: Option<&RequestProgressReceipt>,
    ) -> bool {
        progress.is_some_and(RequestProgressReceipt::deadline_before_request)
            && self.backend.as_ref().is_some_and(|backend| backend.is_request_timeout(error))
    }

    fn observe_unreported_cleanup_deadline(&self, progress: Option<&RequestProgressReceipt>) {
        if progress.is_some_and(RequestProgressReceipt::deadline_before_request) {
            self.record_cleanup_operation_timeout(progress);
        }
    }

    fn record_cleanup_operation_timeout(&self, progress: Option<&RequestProgressReceipt>) {
        if progress.is_some_and(|receipt| {
            receipt.deadline_before_request() && !receipt.claim_deadline_observation()
        }) {
            return;
        }
        if progress.is_some_and(|receipt| !receipt.has_unconfirmed_request()) {
            // Every started typed request was resolved, or none reached
            // invocation. This is a local operation deadline, not a lost
            // response. The public timeout result and existing cleanup
            // failure metric stay unchanged.
            self.record(
                DrafterEventKind::OperationDeadlineExceeded,
                None,
                Some(DrafterOperation::Cleanup),
            );
            self.record(DrafterEventKind::CleanupError, None, Some(DrafterOperation::Cleanup));
            return;
        }
        // Legacy callbacks without a receipt and any unresolved typed
        // request remain conservatively ambiguous.
        self.record_cleanup_timeout();
    }

    fn record_cleanup_timeout(&self) {
        let disposition = DrafterErrorDisposition {
            class: DrafterErrorClass::Ambiguous,
            delivery: DeliveryCertainty::Unknown,
        };
        self.record_error(
            DrafterEventKind::BackendTimeout,
            None,
            Some(DrafterOperation::Cleanup),
            disposition,
        );
        self.record_error(
            DrafterEventKind::CleanupError,
            None,
            Some(DrafterOperation::Cleanup),
            disposition,
        );
    }

    fn reset_segment_state(&mut self) {
        self.last_delivered = DraftRevision::default();
        self.last_attempt = None;
        self.next_watchdog = None;
        self.retry_not_before = None;
        self.retry_delay = self.config.retry_initial;
        self.consecutive_preview_failures = 0;
        self.preview_state = WorkerPreviewState::Enabled;
    }

    fn observe_cleanup_failure(
        &mut self,
        failure: CleanupFailure<B::Error>,
        feedback: Option<&RetryFeedbackReceipt>,
        progress: Option<&RequestProgressReceipt>,
    ) {
        if self.cleanup_local_timeout(&failure.error, progress) {
            self.record_cleanup_operation_timeout(progress);
            return;
        }
        let disposition = self
            .backend
            .as_ref()
            .expect("backend exists while observing cleanup")
            .classify_error(DrafterOperation::Cleanup, &failure.error);
        self.observe_cleanup_disposition(disposition, Some(failure.message_id), feedback);
    }

    fn observe_cleanup_disposition(
        &self,
        disposition: DrafterErrorDisposition,
        preview_message_id: Option<teloxide_core::types::MessageId>,
        feedback: Option<&RetryFeedbackReceipt>,
    ) {
        if let DrafterErrorClass::RetryAfter { delay, scope } = disposition.class {
            self.record_error_with_preview_message_id(
                DrafterEventKind::RetryAfter,
                None,
                Some(DrafterOperation::Cleanup),
                preview_message_id,
                disposition,
            );
            apply_retry_feedback(&self.limiter, scope, delay, feedback);
        }
        self.record_error_with_preview_message_id(
            DrafterEventKind::CleanupError,
            None,
            Some(DrafterOperation::Cleanup),
            preview_message_id,
            disposition,
        );
    }
}

/// Owns a drafter worker and the transition to its permanent result.
///
/// Dropping a drafter is a hard cancellation: its worker is aborted and no
/// asynchronous backend cleanup is attempted. A message-based backend may
/// therefore leave its temporary status preview in Telegram. Call [`finish`]
/// or [`abort`] on the normal lifecycle path when cleanup matters.
///
/// [`finish`]: Self::finish
/// [`abort`]: Self::abort
pub struct Drafter<S, B, L>
where
    S: PreviewSource,
    B: DrafterBackend<Preview = S::Preview>,
    L: DrafterRateLimiter,
{
    source: Arc<S>,
    source_failed: fn(&S) -> bool,
    source_flush_target: fn(&S) -> FlushTarget,
    commands: mpsc::Sender<Command<B>>,
    flush_cancelled: Arc<Notify>,
    worker: Option<tokio::task::JoinHandle<()>>,
    generation: Arc<Mutex<Option<DrafterGeneration>>>,
    _limiter: PhantomData<L>,
}

/// A cloneable control handle for a running drafter.
///
/// It is intended for update handlers: keep this handle together with the
/// producer task, then call [`Self::matches_generation_stopped`] and
/// [`Self::stop`] when Telegram reports that the user pressed Stop.
pub struct DrafterHandle<S, B>
where
    S: PreviewSource,
    B: DrafterBackend<Preview = S::Preview>,
{
    source: Arc<S>,
    source_failed: fn(&S) -> bool,
    commands: mpsc::Sender<Command<B>>,
    generation: Arc<Mutex<Option<DrafterGeneration>>>,
}

impl<S, B> Clone for DrafterHandle<S, B>
where
    S: PreviewSource,
    B: DrafterBackend<Preview = S::Preview>,
{
    fn clone(&self) -> Self {
        Self {
            source: Arc::clone(&self.source),
            source_failed: self.source_failed,
            commands: self.commands.clone(),
            generation: Arc::clone(&self.generation),
        }
    }
}

impl<S, B> DrafterHandle<S, B>
where
    S: PreviewSource,
    B: DrafterBackend<Preview = S::Preview>,
{
    /// Returns the currently active native generation, if this backend owns
    /// one. Message-based backends return `None`.
    #[must_use]
    pub fn generation(&self) -> Option<DrafterGeneration> {
        let generation = self.generation.lock().expect("drafter generation mutex poisoned");
        if (self.source_failed)(&self.source) {
            None
        } else {
            *generation
        }
    }

    /// Checks whether a Telegram Stop update belongs to this drafter's
    /// current native generation.
    #[must_use]
    pub fn matches_generation_stopped(&self, update: &MessageGenerationStopped) -> bool {
        self.generation().is_some_and(|generation| {
            generation.chat_id == update.chat.id && generation.draft_id.get() == update.draft_id
        })
    }

    /// Stops preview delivery and runs the backend's normal abort cleanup.
    ///
    /// The owning [`Drafter`] must not be used for `finish` or another
    /// terminal operation after this succeeds.
    pub async fn stop(&self) -> Result<(), super::DraftAbortError<B::Error>> {
        self.source.close();
        if (self.source_failed)(&self.source) {
            return Err(DraftAbortError::WorkerStopped);
        }
        let (reply, receiver) = oneshot::channel();
        if self.commands.send(Command::Abort { reply }).await.is_err() {
            return Err(super::DraftAbortError::WorkerStopped);
        }
        let result = receiver.await.map_err(|_| super::DraftAbortError::WorkerStopped)?;
        *self.generation.lock().expect("drafter generation mutex poisoned") = None;
        result
    }
}

impl<S, B, L> Drafter<S, B, L>
where
    S: PreviewSource,
    B: DrafterBackend<Preview = S::Preview>,
    L: DrafterRateLimiter,
{
    fn spawn(
        source: S,
        source_failed: fn(&S) -> bool,
        source_flush_target: fn(&S) -> FlushTarget,
        backend: B,
        limiter: L,
        config: DraftConfig,
        observer: Arc<dyn DrafterObserver>,
    ) -> Result<(Self, DraftSink<S::Update>), DraftStartError> {
        let capabilities = backend.capabilities();
        config.validate(capabilities).map_err(DraftStartError::InvalidConfig)?;
        let rate_limit_key = backend.rate_limit_key();
        let generation = Arc::new(Mutex::new(
            backend
                .draft_id()
                .map(|draft_id| DrafterGeneration::new(rate_limit_key.chat_id, draft_id)),
        ));
        let instance_id = next_instance_id();
        let segment_counter = Arc::new(AtomicU64::new(0));
        emit_event(
            &observer,
            DrafterEvent {
                instance_id,
                kind: DrafterEventKind::Spawn,
                mode: capabilities.mode,
                chat_id: rate_limit_key.chat_id,
                segment: 0,
                revision: None,
                from_revision: None,
                to_revision: None,
                operation: None,
                draft_id: backend.draft_id(),
                preview_message_id: backend.preview_message_id(),
            },
        );
        let source = Arc::new(source);
        let notify = Arc::new(Notify::new());
        let flush_cancelled = Arc::new(Notify::new());
        let failure_notify = Arc::new(Notify::new());
        let (commands, command_rx) = mpsc::channel(16);
        let worker = Worker {
            _liveness: WorkerLiveness {
                source: Arc::clone(&source),
                generation: Arc::clone(&generation),
            },
            source: Arc::clone(&source),
            source_failed,
            source_flush_target,
            failure_notify: Arc::clone(&failure_notify),
            notify: Arc::clone(&notify),
            flush_cancelled: Arc::clone(&flush_cancelled),
            command_rx,
            backend: Some(backend),
            limiter,
            config: config.clone(),
            capabilities,
            last_delivered: DraftRevision::default(),
            last_attempt: None,
            next_watchdog: None,
            retry_not_before: None,
            retry_delay: config.retry_initial,
            consecutive_preview_failures: 0,
            preview_state: WorkerPreviewState::Enabled,
            flush_waiters: Vec::new(),
            observer,
            rate_limit_key,
            instance_id,
            segment: 0,
            segment_counter: Arc::clone(&segment_counter),
            generation: Arc::clone(&generation),
        };
        let sink_observer = Arc::clone(&worker.observer);
        let sink_segment_counter = Arc::clone(&segment_counter);
        #[cfg(feature = "tracing")]
        let worker_span = tracing::info_span!(
            "teloxide.drafter",
            instance_id,
            mode = ?capabilities.mode,
            chat_id = rate_limit_key.chat_id.0,
        );
        #[cfg(feature = "tracing")]
        let worker = tokio::spawn(worker.run().instrument(worker_span));
        #[cfg(not(feature = "tracing"))]
        let worker = tokio::spawn(worker.run());
        let sink_source = Arc::clone(&source);
        let sink_notify = Arc::clone(&notify);
        let sink_generation = Arc::clone(&generation);
        let sink_mode = capabilities.mode;
        let sink_chat_id = rate_limit_key.chat_id;
        let sink = DraftSink::new(move |update| {
            let result = sink_source.apply(update);
            if result.is_err() && source_failed(&sink_source) {
                *sink_generation.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = None;
                failure_notify.notify_one();
            }
            let revision = result?;
            emit_event(
                &sink_observer,
                DrafterEvent {
                    instance_id,
                    kind: DrafterEventKind::Update,
                    mode: sink_mode,
                    chat_id: sink_chat_id,
                    segment: sink_segment_counter.load(Ordering::Acquire),
                    revision: Some(revision),
                    from_revision: None,
                    to_revision: None,
                    operation: None,
                    draft_id: None,
                    preview_message_id: None,
                },
            );
            sink_notify.notify_one();
            Ok(revision)
        });
        Ok((
            Self {
                source,
                source_failed,
                source_flush_target,
                commands,
                flush_cancelled,
                worker: Some(worker),
                generation,
                _limiter: PhantomData,
            },
            sink,
        ))
    }

    /// Returns a cloneable control handle for update-driven cancellation.
    #[must_use]
    pub fn handle(&self) -> DrafterHandle<S, B> {
        DrafterHandle {
            source: Arc::clone(&self.source),
            source_failed: self.source_failed,
            commands: self.commands.clone(),
            generation: Arc::clone(&self.generation),
        }
    }

    /// Returns the current native generation, if this backend owns one.
    #[must_use]
    pub fn generation(&self) -> Option<DrafterGeneration> {
        self.handle().generation()
    }

    /// Checks whether a Telegram Stop update belongs to this drafter.
    #[must_use]
    pub fn matches_generation_stopped(&self, update: &MessageGenerationStopped) -> bool {
        self.handle().matches_generation_stopped(update)
    }

    /// Waits until a revision existing in the current segment at call time
    /// has been delivered. If that segment retires before the worker handles
    /// the request, returns the SegmentChanged flush error instead of
    /// comparing the old ordinal to a new segment's delivery receipt.
    /// A revision whose accumulator produces no preview is settled locally;
    /// this does not confirm a remote message or reset backend failure history.
    /// Dropping an admitted flush withdraws its waiting demand; it does not
    /// discard the dirty revision or recall a backend operation already
    /// started.
    pub async fn flush(&self) -> Result<DraftRevision, DraftFlushError> {
        let target = (self.source_flush_target)(&self.source);
        if (self.source_failed)(&self.source) {
            return Err(DraftFlushError::WorkerStopped);
        }
        let (reply, receiver) = oneshot::channel();
        self.commands
            .send(Command::Flush { target, reply })
            .await
            .map_err(|_| DraftFlushError::WorkerStopped)?;
        let mut waiting =
            FlushReplyWait { receiver, cancelled: &self.flush_cancelled, completed: false };
        let result = (&mut waiting.receiver).await;
        waiting.completed = true;
        result.map_err(|_| DraftFlushError::WorkerStopped)?
    }

    /// Commits the current segment and reopens the producer for a new one.
    /// Cancellation before command admission leaves the producer open.
    /// [`DraftCommitError::AcknowledgedWithoutOutput`] also commits and
    /// rotates: delivery was acknowledged, but the backend has no current
    /// output object. Do not retry the committed payload in the new segment.
    pub async fn commit_segment(
        &mut self,
        final_payload: B::Final,
    ) -> Result<B::SegmentOutput, DraftCommitError<B::Error>> {
        // Acquire queue capacity before closing producers. From reservation
        // to send there is no cancellation point that can strand Transition.
        let slot = self
            .commands
            .reserve()
            .await
            .map_err(|_| DraftCommitError::WorkerStoppedBeforeCommand)?;
        if (self.source_failed)(&self.source) {
            return Err(DraftCommitError::WorkerStoppedBeforeCommand);
        }
        let (reply, receiver) = oneshot::channel();
        self.source.begin_transition();
        slot.send(Command::Commit { final_payload, reply });
        receiver.await.map_err(|_| DraftCommitError::WorkerStoppedAfterCommand {
            delivery: DeliveryCertainty::Unknown,
        })?
    }

    /// Stops previews and sends the permanent final payload.
    /// [`DraftFinishError::AcknowledgedWithoutOutput`] confirms delivery
    /// without returning a full output object; it is not a request failure.
    pub async fn finish(
        mut self,
        final_payload: B::Final,
    ) -> Result<B::Output, DraftFinishError<B::Error>> {
        self.source.close();
        if (self.source_failed)(&self.source) {
            return Err(DraftFinishError::WorkerStoppedBeforeCommand);
        }
        let (reply, receiver) = oneshot::channel();
        if self.commands.send(Command::Finish { final_payload, reply }).await.is_err() {
            return Err(DraftFinishError::WorkerStoppedBeforeCommand);
        }
        let result = receiver.await.map_err(|_| DraftFinishError::WorkerStoppedAfterCommand {
            delivery: DeliveryCertainty::Unknown,
        })?;
        if let Some(worker) = self.worker.take() {
            let _ = worker.await;
        }
        result
    }

    /// Stops previews and invokes backend abort cleanup.
    pub async fn abort(mut self) -> Result<(), DraftAbortError<B::Error>> {
        self.source.close();
        if (self.source_failed)(&self.source) {
            return Err(DraftAbortError::WorkerStopped);
        }
        let (reply, receiver) = oneshot::channel();
        if self.commands.send(Command::Abort { reply }).await.is_err() {
            return Err(DraftAbortError::WorkerStopped);
        }
        let result = receiver.await.map_err(|_| DraftAbortError::WorkerStopped)?;
        if let Some(worker) = self.worker.take() {
            let _ = worker.await;
        }
        result
    }
}

impl<S, B, L> Drop for Drafter<S, B, L>
where
    S: PreviewSource,
    B: DrafterBackend<Preview = S::Preview>,
    L: DrafterRateLimiter,
{
    fn drop(&mut self) {
        self.source.close();
        *self.generation.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = None;
        if let Some(worker) = self.worker.take() {
            worker.abort();
        }
    }
}

impl<P, B, L> Drafter<ReplacePreview<P>, B, L>
where
    P: Clone + Send + 'static,
    B: DrafterBackend<Preview = P>,
    L: DrafterRateLimiter,
{
    /// Creates a drafter whose updates replace the latest preview snapshot.
    pub fn snapshots(
        backend: B,
        limiter: L,
        config: DraftConfig,
    ) -> Result<(Self, DraftSink<P>), DraftStartError> {
        Self::snapshots_with_observer(backend, limiter, config, super::observer::default_observer())
    }

    /// Creates a snapshot drafter with a lifecycle observer.
    pub fn snapshots_with_observer(
        backend: B,
        limiter: L,
        config: DraftConfig,
        observer: Arc<dyn DrafterObserver>,
    ) -> Result<(Self, DraftSink<P>), DraftStartError> {
        Self::spawn(
            ReplacePreview::new(),
            ReplacePreview::failed,
            ReplacePreview::flush_target,
            backend,
            limiter,
            config,
            observer,
        )
    }
}

impl<A, B, L> Drafter<AccumulatorSource<A>, B, L>
where
    A: super::DraftAccumulator,
    B: DrafterBackend<Preview = A::Preview>,
    L: DrafterRateLimiter,
{
    /// Creates a drafter backed by a semantic accumulator.
    pub fn accumulating(
        accumulator: A,
        backend: B,
        limiter: L,
        config: DraftConfig,
    ) -> Result<(Self, DraftSink<A::Update>), DraftStartError> {
        Self::accumulating_with_observer(
            accumulator,
            backend,
            limiter,
            config,
            super::observer::default_observer(),
        )
    }

    /// Creates an accumulator drafter with a lifecycle observer.
    pub fn accumulating_with_observer(
        accumulator: A,
        backend: B,
        limiter: L,
        config: DraftConfig,
        observer: Arc<dyn DrafterObserver>,
    ) -> Result<(Self, DraftSink<A::Update>), DraftStartError> {
        Self::spawn(
            AccumulatorSource::new(accumulator),
            AccumulatorSource::failed,
            AccumulatorSource::flush_target,
            backend,
            limiter,
            config,
            observer,
        )
    }
}

#[cfg(test)]
use super::PreviewAck;

#[cfg(test)]
mod tests {
    #[test]
    fn preview_wake_does_not_make_an_unrepresentable_wait_due() {
        let now = tokio::time::Instant::now();
        let long = std::time::Duration::from_secs(48 * 60 * 60);
        let day = super::PREVIEW_RECHECK_INTERVAL;
        assert_eq!(super::preview_checkpoint(now, long), Some(now + long));
        let delay = std::time::Duration::MAX;
        let checkpoint = super::preview_checkpoint(now, delay).expect("one-day checkpoint");
        assert_eq!(checkpoint, now + day);
        assert_eq!(super::preview_wait_remaining(checkpoint, now, delay), delay - day);
        assert_eq!(super::preview_wait_remaining(now + long, now, long), std::time::Duration::ZERO);
        assert_eq!(super::preview_wait_remaining(now, now + day, std::time::Duration::ZERO), day);
    }

    use std::{
        convert::Infallible,
        fmt,
        sync::{
            atomic::{AtomicUsize, Ordering},
            Arc, Mutex,
        },
    };

    use super::*;
    use crate::drafter::{
        DraftAccumulator, DrafterMode, DrafterOutboundLimiter, DrafterRateLimitKey,
        DrafterRateLimitScope, DrafterRequestError, InProcessRateLimiter,
    };
    use teloxide_core::outbound::{
        AgingPolicy, OutboundLimits, OutboundQueue, OutboundSettings, WindowLimit,
    };

    #[derive(Clone, Default)]
    struct NoopLimiter;

    impl DrafterRateLimiter for NoopLimiter {
        async fn acquire(
            &self,
            _key: DrafterRateLimitKey,
            _priority: DrafterPriority,
            _request_class: DrafterRequestClass,
        ) -> Result<DrafterPermit, DrafterAcquireError> {
            Ok(DrafterPermit::new())
        }

        fn penalize(&self, _scope: DrafterRateLimitScope, _retry_after: Duration) {}
    }

    #[derive(Clone, Default)]
    struct RecordingLimiter {
        penalties: Arc<Mutex<Vec<(DrafterRateLimitScope, Duration)>>>,
    }

    impl DrafterRateLimiter for RecordingLimiter {
        async fn acquire(
            &self,
            _key: DrafterRateLimitKey,
            _priority: DrafterPriority,
            _request_class: DrafterRequestClass,
        ) -> Result<DrafterPermit, DrafterAcquireError> {
            Ok(DrafterPermit::new())
        }

        fn penalize(&self, scope: DrafterRateLimitScope, retry_after: Duration) {
            self.penalties.lock().unwrap().push((scope, retry_after));
        }
    }

    #[derive(Clone, Default)]
    struct RecordingObserver {
        events: Arc<Mutex<Vec<DrafterEvent>>>,
        errors: Arc<Mutex<Vec<DrafterErrorEvent>>>,
    }

    impl DrafterObserver for RecordingObserver {
        fn record(&self, event: DrafterEvent) {
            self.events.lock().unwrap().push(event);
        }

        fn record_error(&self, error: DrafterErrorEvent) {
            self.errors.lock().unwrap().push(error);
            self.record(error.event);
        }
    }

    struct FakeBackend {
        previews: Arc<Mutex<Vec<String>>>,
        expires_without_refresh: bool,
    }

    impl Default for FakeBackend {
        fn default() -> Self {
            Self { previews: Arc::new(Mutex::new(Vec::new())), expires_without_refresh: false }
        }
    }

    struct NoneOnceAccumulator {
        snapshot_calls: Arc<AtomicUsize>,
    }

    impl DraftAccumulator for NoneOnceAccumulator {
        type Update = String;
        type Preview = String;

        fn apply(&mut self, _update: Self::Update) {}

        fn snapshot(&self) -> Option<Self::Preview> {
            if self.snapshot_calls.fetch_add(1, Ordering::Relaxed) == 0 {
                None
            } else {
                Some("preview".to_owned())
            }
        }

        fn reset_segment(&mut self) {}
    }

    struct ContextBackend {
        context: Option<DrafterRequestContext>,
        contexts_installed: Arc<AtomicUsize>,
        requests_started: Arc<AtomicUsize>,
    }

    impl DrafterBackend for ContextBackend {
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

        fn is_request_timeout(&self, error: &Self::Error) -> bool {
            matches!(error, DrafterRequestError::Timeout)
        }

        fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
            if context.is_some() {
                self.contexts_installed.fetch_add(1, Ordering::Relaxed);
            }
            self.context = context;
        }

        async fn update(&mut self, _preview: String) -> Result<PreviewAck, Self::Error> {
            let mut context = self.context.take().expect("scheduler context");
            let requests_started = Arc::clone(&self.requests_started);
            context
                .execute(DrafterRequestClass::Send, move || async move {
                    requests_started.fetch_add(1, Ordering::Relaxed);
                    Ok(())
                })
                .await
                .map(|_| PreviewAck)
        }

        async fn commit_segment(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            Ok(final_payload.clone())
        }

        async fn finish(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            Ok(final_payload.clone())
        }

        async fn abort(&mut self) -> Result<(), Self::Error> {
            if let Some(context) = self.context.take() {
                context.cancel_unused().await;
            }
            Ok(())
        }

        fn classify_error(
            &self,
            _operation: DrafterOperation,
            _error: &Self::Error,
        ) -> DrafterErrorDisposition {
            DrafterErrorDisposition {
                class: DrafterErrorClass::Permanent,
                delivery: DeliveryCertainty::NotAttempted,
            }
        }
    }

    struct CleanupContextBackend {
        context: Option<DrafterRequestContext>,
        primary_requests: Arc<AtomicUsize>,
        cleanup_requests: Arc<AtomicUsize>,
    }

    impl DrafterBackend for CleanupContextBackend {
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

        fn cleanup_after_delivery_possible(&self) -> bool {
            true
        }

        fn is_request_timeout(&self, error: &Self::Error) -> bool {
            matches!(error, DrafterRequestError::Timeout)
        }

        fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
            self.context = context;
        }

        async fn update(&mut self, _preview: String) -> Result<PreviewAck, Self::Error> {
            if let Some(context) = self.context.take() {
                context.cancel_unused().await;
            }
            Ok(PreviewAck)
        }

        async fn commit_segment(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            Ok(final_payload.clone())
        }

        async fn finish(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            let mut context = self.context.take().expect("primary request context");
            let primary_requests = Arc::clone(&self.primary_requests);
            context
                .execute(DrafterRequestClass::Send, move || async move {
                    primary_requests.fetch_add(1, Ordering::Relaxed);
                    Ok(())
                })
                .await
                .map(|_| final_payload.clone())
        }

        async fn cleanup_after_delivery(&mut self) -> Result<(), Self::Error> {
            let mut context = self.context.take().expect("cleanup request context");
            let cleanup_requests = Arc::clone(&self.cleanup_requests);
            context
                .execute(DrafterRequestClass::Mutation, move || async move {
                    cleanup_requests.fetch_add(1, Ordering::Relaxed);
                    Ok(())
                })
                .await
                .map(|_| ())
        }

        async fn abort(&mut self) -> Result<(), Self::Error> {
            if let Some(context) = self.context.take() {
                context.cancel_unused().await;
            }
            Ok(())
        }

        fn classify_error(
            &self,
            _operation: DrafterOperation,
            _error: &Self::Error,
        ) -> DrafterErrorDisposition {
            DrafterErrorDisposition {
                class: DrafterErrorClass::Permanent,
                delivery: DeliveryCertainty::NotAttempted,
            }
        }
    }

    struct PostGrantNoopBackend {
        context: Option<DrafterRequestContext>,
        noop_checks: Arc<AtomicUsize>,
        requests_started: Arc<AtomicUsize>,
    }

    impl DrafterBackend for PostGrantNoopBackend {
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

        fn may_skip_preview(&self) -> bool {
            true
        }

        fn preview_is_noop(&self, _preview: &String) -> bool {
            self.noop_checks.fetch_add(1, Ordering::Relaxed) > 0
        }

        fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
            self.context = context;
        }

        async fn update(&mut self, _preview: String) -> Result<PreviewAck, Self::Error> {
            self.requests_started.fetch_add(1, Ordering::Relaxed);
            if let Some(context) = self.context.take() {
                context.cancel_unused().await;
            }
            Ok(PreviewAck)
        }

        async fn commit_segment(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            Ok(final_payload.clone())
        }

        async fn finish(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            Ok(final_payload.clone())
        }

        async fn abort(&mut self) -> Result<(), Self::Error> {
            if let Some(context) = self.context.take() {
                context.cancel_unused().await;
            }
            Ok(())
        }

        fn classify_error(
            &self,
            _operation: DrafterOperation,
            _error: &Self::Error,
        ) -> DrafterErrorDisposition {
            DrafterErrorDisposition {
                class: DrafterErrorClass::Permanent,
                delivery: DeliveryCertainty::NotAttempted,
            }
        }
    }

    #[tokio::test(start_paused = true)]
    async fn post_grant_preview_noop_refunds_scheduler_budget() {
        let queue = OutboundQueue::new_spawn(OutboundSettings {
            limits: OutboundLimits {
                global: vec![WindowLimit::new(2, Duration::from_secs(60))],
                chat: Vec::new(),
            },
            queue_capacity: 16,
            aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
        })
        .unwrap();
        let limiter = DrafterOutboundLimiter::new(queue);
        let blocker = limiter
            .acquire(
                DrafterRateLimitKey { chat_id: teloxide_core::types::ChatId(1) },
                DrafterPriority::ChangedPreview,
                DrafterRequestClass::Send,
            )
            .await
            .unwrap();
        let noop_checks = Arc::new(AtomicUsize::new(0));
        let requests_started = Arc::new(AtomicUsize::new(0));
        let backend = PostGrantNoopBackend {
            context: None,
            noop_checks: Arc::clone(&noop_checks),
            requests_started: Arc::clone(&requests_started),
        };
        let (drafter, sink) = Drafter::snapshots(
            backend,
            limiter.clone(),
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                ..DraftConfig::default()
            },
        )
        .unwrap();

        sink.update("preview".to_owned()).unwrap();
        tokio::time::advance(Duration::from_millis(2)).await;
        for _ in 0..10 {
            tokio::task::yield_now().await;
            if noop_checks.load(Ordering::Relaxed) >= 1 {
                break;
            }
        }
        assert_eq!(noop_checks.load(Ordering::Relaxed), 1);
        assert_eq!(requests_started.load(Ordering::Relaxed), 0);

        blocker.complete(DrafterPermitCompletion::Success).await;
        drafter.flush().await.unwrap();
        assert_eq!(noop_checks.load(Ordering::Relaxed), 2);
        assert_eq!(requests_started.load(Ordering::Relaxed), 0);

        let next = limiter
            .acquire(
                DrafterRateLimitKey { chat_id: teloxide_core::types::ChatId(1) },
                DrafterPriority::Final,
                DrafterRequestClass::Send,
            )
            .await
            .unwrap();
        next.complete(DrafterPermitCompletion::Success).await;
        let _ = drafter.abort().await;
    }

    // The test backend advertises both permitted public capabilities. Its
    // real request is a local typed context callback; no network is involved.
    struct RefreshNoopBackend {
        context: Option<DrafterRequestContext>,
        expires: bool,
        post_grant_only: bool,
        last_preview: Option<String>,
        matching_checks: Arc<AtomicUsize>,
        requests_started: Arc<AtomicUsize>,
        completed: Arc<Notify>,
        request_journal: Arc<Mutex<Vec<(Instant, String)>>>,
    }

    impl DrafterBackend for RefreshNoopBackend {
        type Preview = String;
        type Final = String;
        type SegmentOutput = String;
        type Output = String;
        type Error = DrafterRequestError;

        fn capabilities(&self) -> DrafterCapabilities {
            DrafterCapabilities {
                mode: DrafterMode::EditInPlace,
                expires_without_refresh: self.expires,
                supports_draft_thinking: false,
                supports_rich_preview: false,
            }
        }

        fn supports_request_scheduler(&self) -> bool {
            true
        }

        fn may_skip_preview(&self) -> bool {
            true
        }

        fn preview_is_noop(&self, preview: &String) -> bool {
            if self.last_preview.as_ref() != Some(preview) {
                return false;
            }
            let check = self.matching_checks.fetch_add(1, Ordering::SeqCst);
            // Bound even the old broken synchronous loop: after six matching
            // probes refuse local optimization so an actual operation runs.
            // Unlike a Tokio timeout this guard does not require Runtime progress.
            check < 6 && (!self.post_grant_only || check % 2 == 1)
        }

        fn set_request_context(&mut self, context: Option<DrafterRequestContext>) {
            self.context = context;
        }

        async fn update(&mut self, preview: String) -> Result<PreviewAck, Self::Error> {
            let mut context = self.context.take().expect("typed preview context");
            let requests = self.requests_started.clone();
            let journal = self.request_journal.clone();
            let payload = preview.clone();
            context
                .execute(DrafterRequestClass::Send, move || async move {
                    journal.lock().unwrap().push((Instant::now(), payload));
                    requests.fetch_add(1, Ordering::SeqCst);
                    Ok(())
                })
                .await?;
            self.last_preview = Some(preview);
            self.completed.notify_one();
            Ok(PreviewAck)
        }

        async fn commit_segment(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            Ok(final_payload.clone())
        }

        async fn finish(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            Ok(final_payload.clone())
        }

        async fn abort(&mut self) -> Result<(), Self::Error> {
            if let Some(context) = self.context.take() {
                context.cancel_unused().await;
            }
            Ok(())
        }

        fn classify_error(
            &self,
            _operation: DrafterOperation,
            _error: &Self::Error,
        ) -> DrafterErrorDisposition {
            DrafterErrorDisposition {
                class: DrafterErrorClass::Permanent,
                delivery: DeliveryCertainty::NotAttempted,
            }
        }
    }

    async fn refresh_noop_contract(post_grant_only: bool) {
        for expires in [false, true] {
            let queue = OutboundQueue::new_spawn(OutboundSettings {
                // Three real requests total fit in this window. A duplicate
                // preview must not consume the third refresh's budget.
                limits: OutboundLimits {
                    global: vec![WindowLimit::new(3, Duration::from_secs(60))],
                    chat: Vec::new(),
                },
                queue_capacity: 16,
                aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
            })
            .unwrap();
            let matching_checks = Arc::new(AtomicUsize::new(0));
            let requests_started = Arc::new(AtomicUsize::new(0));
            let completed = Arc::new(Notify::new());
            let observer = Arc::new(RecordingObserver::default());
            let backend = RefreshNoopBackend {
                context: None,
                expires,
                post_grant_only,
                last_preview: None,
                matching_checks: matching_checks.clone(),
                requests_started: requests_started.clone(),
                completed: completed.clone(),
                request_journal: Arc::default(),
            };
            let (drafter, sink) = Drafter::snapshots_with_observer(
                backend,
                DrafterOutboundLimiter::new(queue.clone()),
                DraftConfig {
                    coalesce_window: Duration::from_millis(1),
                    min_update_interval: Duration::from_millis(1),
                    refresh_interval: Duration::from_secs(5),
                    request_timeout: Duration::from_secs(1),
                    ..DraftConfig::default()
                },
                observer.clone(),
            )
            .unwrap();

            let first = sink.update("state".to_owned()).unwrap();
            assert_eq!(
                tokio::time::timeout(Duration::from_secs(1), drafter.flush())
                    .await
                    .unwrap()
                    .unwrap(),
                first
            );
            await_flush_probe(&completed).await;
            assert_eq!(requests_started.load(Ordering::SeqCst), 1);

            // Positive control: normal changed revision with identical payload
            // still uses the selected pre- or post-grant optimization.
            let duplicate = sink.update("state".to_owned()).unwrap();
            assert!(duplicate > first);
            assert_eq!(
                tokio::time::timeout(Duration::from_secs(1), drafter.flush())
                    .await
                    .unwrap()
                    .unwrap(),
                duplicate
            );
            assert_eq!(requests_started.load(Ordering::SeqCst), 1);
            let normal_checks = if post_grant_only { 2 } else { 1 };
            assert_eq!(matching_checks.load(Ordering::SeqCst), normal_checks);
            let count_refresh_events = || {
                observer
                    .events
                    .lock()
                    .unwrap()
                    .iter()
                    .filter(|event| event.kind == DrafterEventKind::Refresh)
                    .count()
            };
            assert_eq!(count_refresh_events(), 0);

            for deadline in 1..=2 {
                tokio::time::advance(Duration::from_secs(5)).await;
                if expires {
                    // Safe even on old code because the callback above will
                    // stop classifying matches as local no-op after six calls.
                    await_flush_probe(&completed).await;
                }
                // A flush also witnesses that the worker handles commands
                // instead of repeatedly consuming a past watchdog deadline.
                assert_eq!(
                    tokio::time::timeout(Duration::from_secs(1), drafter.flush())
                        .await
                        .unwrap()
                        .unwrap(),
                    duplicate
                );
                assert_eq!(
                    matching_checks.load(Ordering::SeqCst),
                    normal_checks,
                    "mandatory refresh must bypass local no-op checks"
                );
                assert_eq!(
                    requests_started.load(Ordering::SeqCst),
                    if expires { deadline + 1 } else { 1 }
                );
                assert_eq!(count_refresh_events(), if expires { deadline } else { 0 });
                {
                    let events = observer.events.lock().unwrap();
                    assert_eq!(
                        events
                            .iter()
                            .filter(|event| event.kind == DrafterEventKind::PreviewSuccess
                                && event.operation == Some(DrafterOperation::Refresh))
                            .count(),
                        if expires { deadline } else { 0 }
                    );
                }
                let snapshot = queue.handle().snapshot().await.unwrap();
                assert_eq!((snapshot.pending, snapshot.in_flight), (0, 0));
                for _ in 0..3 {
                    tokio::task::yield_now().await;
                }
                assert_eq!(count_refresh_events(), if expires { deadline } else { 0 });
            }
            tokio::time::timeout(Duration::from_secs(1), drafter.abort()).await.unwrap().unwrap();
            assert!(observer
                .events
                .lock()
                .unwrap()
                .iter()
                .any(|e| e.kind == DrafterEventKind::WorkerStop));
        }
    }

    #[tokio::test(start_paused = true)]
    async fn mandatory_refresh_bypasses_pre_grant_noop() {
        refresh_noop_contract(false).await;
    }

    #[tokio::test(start_paused = true)]
    async fn mandatory_refresh_bypasses_post_grant_noop() {
        refresh_noop_contract(true).await;
    }

    async fn watchdog_coalesce_contract(post_grant_only: bool) {
        // Bounded paused-time matrix. No flush or other command is issued
        // for the dirty revision before the maintenance deadline.
        for (expires, coalesce) in [(true, 40), (true, 14), (false, 40)] {
            for payload in ["A", "B"] {
                let queue = OutboundQueue::new_spawn(OutboundSettings {
                    limits: OutboundLimits {
                        global: vec![WindowLimit::new(4, Duration::from_secs(60))],
                        chat: Vec::new(),
                    },
                    queue_capacity: 16,
                    aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
                })
                .unwrap();
                let matching_checks = Arc::new(AtomicUsize::new(0));
                let requests_started = Arc::new(AtomicUsize::new(0));
                let journal = Arc::new(Mutex::new(Vec::new()));
                let completed = Arc::new(Notify::new());
                let observer = Arc::new(RecordingObserver::default());
                let backend = RefreshNoopBackend {
                    context: None,
                    expires,
                    post_grant_only,
                    last_preview: None,
                    matching_checks: matching_checks.clone(),
                    requests_started: requests_started.clone(),
                    completed,
                    request_journal: journal.clone(),
                };
                let (drafter, sink) = Drafter::snapshots_with_observer(
                    backend,
                    DrafterOutboundLimiter::new(queue.clone()),
                    DraftConfig {
                        coalesce_window: Duration::from_secs(coalesce),
                        min_update_interval: Duration::from_millis(1),
                        refresh_interval: Duration::from_secs(15),
                        request_timeout: Duration::from_secs(5),
                        ..DraftConfig::default()
                    },
                    observer.clone(),
                )
                .unwrap();
                let first = sink.update("A".to_owned()).unwrap();
                assert_eq!(drafter.flush().await.unwrap(), first);
                let acknowledged_at = Instant::now();
                assert_eq!(journal.lock().unwrap().len(), 1);
                tokio::time::advance(Duration::from_secs(1)).await;
                let dirty = sink.update(payload.to_owned()).unwrap();
                assert!(dirty > first);
                for _ in 0..32 {
                    tokio::task::yield_now().await;
                }
                tokio::time::advance(Duration::from_millis(13_999)).await;
                for _ in 0..32 {
                    tokio::task::yield_now().await;
                }
                assert_eq!(
                    requests_started.load(Ordering::SeqCst),
                    1,
                    "dirty preview attempted before maintenance/coalesce deadline"
                );
                tokio::time::advance(Duration::from_millis(2)).await;
                // No timeout awaiting the old worker: that would advance
                // virtual time to coalesce and mask the missed deadline.
                for _ in 0..256 {
                    if observer.events.lock().unwrap().iter().any(|e| {
                        e.kind == DrafterEventKind::PreviewSuccess && e.revision == Some(dirty)
                    }) {
                        break;
                    }
                    tokio::task::yield_now().await;
                }
                if expires {
                    let observed = journal.lock().unwrap().clone();
                    assert_eq!(
                        observed.len(),
                        2,
                        "dirty expiring preview missed the maintenance deadline"
                    );
                    assert_eq!(observed[1].1, payload);
                    assert!(observed[1].0 >= acknowledged_at + Duration::from_secs(15));
                    assert!(observed[1].0 <= acknowledged_at + Duration::from_millis(15_002));
                    assert_eq!(
                        matching_checks.load(Ordering::SeqCst),
                        0,
                        "due maintenance cannot be a local equal-payload no-op"
                    );
                    let expected_op = if coalesce == 14 {
                        DrafterOperation::Preview
                    } else {
                        DrafterOperation::Refresh
                    };
                    {
                        let events = observer.events.lock().unwrap();
                        assert_eq!(
                            events
                                .iter()
                                .filter(|e| e.kind == DrafterEventKind::PreviewSuccess
                                    && e.revision == Some(dirty)
                                    && e.operation == Some(expected_op))
                                .count(),
                            1
                        );
                        assert_eq!(
                            events.iter().filter(|e| e.kind == DrafterEventKind::Refresh).count(),
                            1
                        );
                    }
                    assert_eq!(drafter.flush().await.unwrap(), dirty);
                    assert_eq!(requests_started.load(Ordering::SeqCst), 2);
                } else {
                    assert_eq!(journal.lock().unwrap().len(), 1);
                    assert!(!observer
                        .events
                        .lock()
                        .unwrap()
                        .iter()
                        .any(|e| e.kind == DrafterEventKind::Refresh));
                }
                assert_eq!(queue.handle().snapshot().await.unwrap().in_flight, 0);
                drafter.abort().await.unwrap();
            }
        }
    }

    #[tokio::test(start_paused = true)]
    async fn dirty_watchdog_precedes_coalesce_pre_grant() {
        watchdog_coalesce_contract(false).await;
    }

    #[tokio::test(start_paused = true)]
    async fn dirty_watchdog_precedes_coalesce_post_grant() {
        watchdog_coalesce_contract(true).await;
    }

    #[tokio::test(start_paused = true)]
    async fn successful_final_is_not_changed_by_cleanup_admission_deadline() {
        let primary_requests = Arc::new(AtomicUsize::new(0));
        let cleanup_requests = Arc::new(AtomicUsize::new(0));
        let queue = OutboundQueue::new_spawn(OutboundSettings {
            limits: OutboundLimits {
                global: vec![teloxide_core::outbound::WindowLimit::new(1, Duration::from_secs(60))],
                chat: Vec::new(),
            },
            queue_capacity: 16,
            aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
        })
        .unwrap();
        let backend = CleanupContextBackend {
            context: None,
            primary_requests: Arc::clone(&primary_requests),
            cleanup_requests: Arc::clone(&cleanup_requests),
        };
        let (drafter, _sink) = Drafter::snapshots(
            backend,
            DrafterOutboundLimiter::new(queue),
            DraftConfig {
                request_timeout: Duration::from_millis(20),
                terminal_timeout: Duration::from_millis(10),
                ..DraftConfig::default()
            },
        )
        .unwrap();

        let finish = tokio::spawn(async move { drafter.finish("final".to_owned()).await });
        for _ in 0..5 {
            tokio::task::yield_now().await;
        }
        assert_eq!(primary_requests.load(Ordering::Relaxed), 1);
        tokio::time::advance(Duration::from_millis(21)).await;
        let result = tokio::time::timeout(Duration::from_secs(1), finish)
            .await
            .expect("cleanup admission must be bounded")
            .unwrap();

        assert_eq!(result.unwrap(), "final");
        assert_eq!(cleanup_requests.load(Ordering::Relaxed), 0);
    }

    fn queue_backed_drafter_limiter_with_global_window() -> DrafterOutboundLimiter {
        DrafterOutboundLimiter::new(
            OutboundQueue::new_spawn(OutboundSettings {
                limits: OutboundLimits {
                    global: vec![WindowLimit::new(1, Duration::from_secs(60))],
                    chat: Vec::new(),
                },
                queue_capacity: 16,
                aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
            })
            .unwrap(),
        )
    }

    impl DrafterBackend for FakeBackend {
        type Preview = String;
        type Final = String;
        type SegmentOutput = String;
        type Output = String;
        type Error = Infallible;

        fn capabilities(&self) -> DrafterCapabilities {
            DrafterCapabilities {
                mode: DrafterMode::EditInPlace,
                expires_without_refresh: self.expires_without_refresh,
                supports_draft_thinking: false,
                supports_rich_preview: false,
            }
        }

        async fn update(&mut self, preview: String) -> Result<PreviewAck, Self::Error> {
            self.previews.lock().unwrap().push(preview);
            Ok(PreviewAck)
        }

        async fn commit_segment(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            Ok(final_payload.clone())
        }

        async fn finish(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            Ok(final_payload.clone())
        }

        async fn abort(&mut self) -> Result<(), Self::Error> {
            Ok(())
        }

        fn classify_error(
            &self,
            _operation: DrafterOperation,
            error: &Self::Error,
        ) -> DrafterErrorDisposition {
            match *error {}
        }
    }

    #[derive(Clone, Copy, Debug)]
    enum TestError {
        RetryAfter,
        Transient,
        InvalidPayload,
        Rejected,
        Ambiguous,
    }

    impl fmt::Display for TestError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "{self:?}")
        }
    }

    impl std::error::Error for TestError {}

    struct ClassifiedBackend {
        previews: Arc<Mutex<Vec<String>>>,
        update_calls: usize,
        fail_updates_at: &'static [usize],
        final_attempts: Arc<Mutex<usize>>,
        retry_final_once: bool,
        rejected_final: bool,
        ambiguous_final: bool,
        commit_attempts: Arc<Mutex<usize>>,
        retry_commit_once: bool,
        invalid_commit_once: bool,
        cleanup_retry_once: bool,
        abort_cleanup_retry_once: bool,
        abort_calls: Arc<Mutex<usize>>,
        preview_message_id: Option<teloxide_core::types::MessageId>,
        expires_without_refresh: bool,
    }

    impl DrafterBackend for ClassifiedBackend {
        type Preview = String;
        type Final = String;
        type SegmentOutput = String;
        type Output = String;
        type Error = TestError;

        fn capabilities(&self) -> DrafterCapabilities {
            DrafterCapabilities {
                mode: DrafterMode::NativeDraft,
                expires_without_refresh: self.expires_without_refresh,
                supports_draft_thinking: false,
                supports_rich_preview: false,
            }
        }

        async fn update(&mut self, preview: String) -> Result<PreviewAck, Self::Error> {
            self.update_calls += 1;
            self.previews.lock().unwrap().push(preview);
            if self.fail_updates_at.contains(&self.update_calls) {
                Err(TestError::Transient)
            } else {
                Ok(PreviewAck)
            }
        }

        async fn commit_segment(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            *self.commit_attempts.lock().unwrap() += 1;
            if self.invalid_commit_once {
                self.invalid_commit_once = false;
                Err(TestError::InvalidPayload)
            } else if self.retry_commit_once {
                self.retry_commit_once = false;
                Err(TestError::RetryAfter)
            } else {
                Ok(final_payload.clone())
            }
        }

        async fn finish(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            *self.final_attempts.lock().unwrap() += 1;
            if self.ambiguous_final {
                Err(TestError::Ambiguous)
            } else if self.rejected_final {
                self.rejected_final = false;
                Err(TestError::Rejected)
            } else if self.retry_final_once {
                self.retry_final_once = false;
                Err(TestError::RetryAfter)
            } else {
                Ok(final_payload.clone())
            }
        }

        async fn abort(&mut self) -> Result<(), Self::Error> {
            *self.abort_calls.lock().unwrap() += 1;
            if self.abort_cleanup_retry_once {
                self.abort_cleanup_retry_once = false;
                Err(TestError::RetryAfter)
            } else {
                Ok(())
            }
        }

        fn preview_message_id(&self) -> Option<teloxide_core::types::MessageId> {
            self.preview_message_id
        }

        fn take_cleanup_failure(&mut self) -> Option<CleanupFailure<Self::Error>> {
            if self.cleanup_retry_once {
                self.cleanup_retry_once = false;
                let message_id = self.preview_message_id.take().expect("cleanup preview id");
                Some(CleanupFailure { message_id, error: TestError::RetryAfter })
            } else {
                None
            }
        }

        fn classify_error(
            &self,
            _operation: DrafterOperation,
            error: &Self::Error,
        ) -> DrafterErrorDisposition {
            let (class, delivery) = match error {
                TestError::RetryAfter => (
                    DrafterErrorClass::RetryAfter {
                        delay: Duration::from_millis(20),
                        scope: DrafterRateLimitScope::Global,
                    },
                    DeliveryCertainty::Rejected,
                ),
                TestError::Transient => {
                    (DrafterErrorClass::Transient { retry_safe: true }, DeliveryCertainty::Unknown)
                }
                TestError::InvalidPayload => {
                    (DrafterErrorClass::InvalidPayload, DeliveryCertainty::NotAttempted)
                }
                TestError::Rejected => (DrafterErrorClass::Permanent, DeliveryCertainty::Rejected),
                TestError::Ambiguous => (DrafterErrorClass::Ambiguous, DeliveryCertainty::Unknown),
            };
            DrafterErrorDisposition { class, delivery }
        }
    }

    struct AlwaysRetryAfterBackend {
        retry_after: Duration,
        preview_attempts: Option<Arc<Mutex<usize>>>,
        commit_attempts: Arc<Mutex<usize>>,
        finish_attempts: Arc<Mutex<usize>>,
        abort_calls: Arc<Mutex<usize>>,
    }

    impl DrafterBackend for AlwaysRetryAfterBackend {
        type Preview = String;
        type Final = String;
        type SegmentOutput = String;
        type Output = String;
        type Error = TestError;

        fn capabilities(&self) -> DrafterCapabilities {
            DrafterCapabilities {
                mode: DrafterMode::EditInPlace,
                expires_without_refresh: false,
                supports_draft_thinking: false,
                supports_rich_preview: false,
            }
        }

        async fn update(&mut self, _preview: String) -> Result<PreviewAck, Self::Error> {
            if let Some(attempts) = &self.preview_attempts {
                *attempts.lock().unwrap() += 1;
                return Err(TestError::RetryAfter);
            }
            Ok(PreviewAck)
        }

        async fn commit_segment(&mut self, _final_payload: &String) -> Result<String, Self::Error> {
            *self.commit_attempts.lock().unwrap() += 1;
            Err(TestError::RetryAfter)
        }

        async fn finish(&mut self, _final_payload: &String) -> Result<String, Self::Error> {
            *self.finish_attempts.lock().unwrap() += 1;
            Err(TestError::RetryAfter)
        }

        async fn abort(&mut self) -> Result<(), Self::Error> {
            *self.abort_calls.lock().unwrap() += 1;
            Ok(())
        }

        fn classify_error(
            &self,
            _operation: DrafterOperation,
            error: &Self::Error,
        ) -> DrafterErrorDisposition {
            assert!(matches!(error, TestError::RetryAfter));
            DrafterErrorDisposition {
                class: DrafterErrorClass::RetryAfter {
                    delay: self.retry_after,
                    scope: DrafterRateLimitScope::Global,
                },
                delivery: DeliveryCertainty::Rejected,
            }
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum PendingTerminalRoute {
        Commit,
        Finish,
        Abort,
    }

    struct HangingBackend {
        calls: Arc<Mutex<Vec<PendingTerminalRoute>>>,
        entered: Arc<tokio::sync::Notify>,
    }

    impl HangingBackend {
        async fn pending<T>(&self, route: PendingTerminalRoute) -> T {
            self.calls.lock().unwrap().push(route);
            self.entered.notify_one();
            std::future::pending().await
        }
    }

    impl DrafterBackend for HangingBackend {
        type Preview = String;
        type Final = String;
        type SegmentOutput = String;
        type Output = String;
        type Error = TestError;

        fn capabilities(&self) -> DrafterCapabilities {
            DrafterCapabilities {
                mode: DrafterMode::EditInPlace,
                expires_without_refresh: false,
                supports_draft_thinking: false,
                supports_rich_preview: false,
            }
        }

        async fn update(&mut self, _preview: String) -> Result<PreviewAck, Self::Error> {
            Ok(PreviewAck)
        }

        async fn commit_segment(&mut self, _final_payload: &String) -> Result<String, Self::Error> {
            self.pending(PendingTerminalRoute::Commit).await
        }

        async fn finish(&mut self, _final_payload: &String) -> Result<String, Self::Error> {
            self.pending(PendingTerminalRoute::Finish).await
        }

        async fn abort(&mut self) -> Result<(), Self::Error> {
            self.pending(PendingTerminalRoute::Abort).await
        }

        fn classify_error(
            &self,
            _operation: DrafterOperation,
            _error: &Self::Error,
        ) -> DrafterErrorDisposition {
            DrafterErrorDisposition {
                class: DrafterErrorClass::Ambiguous,
                delivery: DeliveryCertainty::Unknown,
            }
        }
    }

    struct HangingAbortBackend {
        abort_calls: Arc<Mutex<usize>>,
    }

    impl DrafterBackend for HangingAbortBackend {
        type Preview = String;
        type Final = String;
        type SegmentOutput = String;
        type Output = String;
        type Error = TestError;

        fn capabilities(&self) -> DrafterCapabilities {
            DrafterCapabilities {
                mode: DrafterMode::EditInPlace,
                expires_without_refresh: false,
                supports_draft_thinking: false,
                supports_rich_preview: false,
            }
        }

        async fn update(&mut self, _preview: String) -> Result<PreviewAck, Self::Error> {
            Ok(PreviewAck)
        }

        async fn commit_segment(&mut self, _final_payload: &String) -> Result<String, Self::Error> {
            Ok(String::new())
        }

        async fn finish(&mut self, _final_payload: &String) -> Result<String, Self::Error> {
            Err(TestError::Rejected)
        }

        async fn abort(&mut self) -> Result<(), Self::Error> {
            *self.abort_calls.lock().unwrap() += 1;
            std::future::pending().await
        }

        fn classify_error(
            &self,
            _operation: DrafterOperation,
            error: &Self::Error,
        ) -> DrafterErrorDisposition {
            assert!(matches!(error, TestError::Rejected));
            DrafterErrorDisposition {
                class: DrafterErrorClass::Permanent,
                delivery: DeliveryCertainty::Rejected,
            }
        }
    }

    #[derive(Clone)]
    struct BlockingPreviewLimiter {
        preview_started: Arc<tokio::sync::Notify>,
    }

    impl DrafterRateLimiter for BlockingPreviewLimiter {
        async fn acquire(
            &self,
            _key: DrafterRateLimitKey,
            priority: DrafterPriority,
            _request_class: DrafterRequestClass,
        ) -> Result<DrafterPermit, DrafterAcquireError> {
            if matches!(priority, DrafterPriority::RefreshPreview | DrafterPriority::ChangedPreview)
            {
                self.preview_started.notify_one();
                std::future::pending::<()>().await;
            }
            Ok(DrafterPermit::new())
        }

        fn penalize(&self, _scope: DrafterRateLimitScope, _retry_after: Duration) {}
    }

    #[derive(Clone)]
    struct PermitGateLimiter {
        permit_started: Arc<tokio::sync::Notify>,
        release_permit: Arc<tokio::sync::Notify>,
    }

    impl DrafterRateLimiter for PermitGateLimiter {
        async fn acquire(
            &self,
            _key: DrafterRateLimitKey,
            priority: DrafterPriority,
            _request_class: DrafterRequestClass,
        ) -> Result<DrafterPermit, DrafterAcquireError> {
            if matches!(priority, DrafterPriority::RefreshPreview | DrafterPriority::ChangedPreview)
            {
                self.permit_started.notify_one();
                self.release_permit.notified().await;
            }
            Ok(DrafterPermit::new())
        }

        fn penalize(&self, _scope: DrafterRateLimitScope, _retry_after: Duration) {}
    }

    #[tokio::test]
    async fn closed_flush_waiters_are_removed_without_losing_live_targets() {
        let cancelled = Notify::new();
        let (first, first_receiver) = oneshot::channel();
        let (second, second_receiver) = oneshot::channel();
        let (third, third_receiver) = oneshot::channel();
        let (fourth, fourth_receiver) = oneshot::channel();
        let abandoned =
            FlushReplyWait { receiver: first_receiver, cancelled: &cancelled, completed: false };
        let also_abandoned =
            FlushReplyWait { receiver: fourth_receiver, cancelled: &cancelled, completed: false };
        let mut waiters = vec![
            FlushWaiter { target: DraftRevision(3), reply: first },
            FlushWaiter { target: DraftRevision(1), reply: second },
            FlushWaiter { target: DraftRevision(2), reply: third },
            FlushWaiter { target: DraftRevision(4), reply: fourth },
        ];

        drop(abandoned);
        drop(also_abandoned);
        // Notify may coalesce two cancellations into one wake. Pruning must
        // observe both closed receivers, not assume a one-to-one wake count.
        tokio::time::timeout(Duration::from_secs(1), cancelled.notified()).await.unwrap();
        assert!(waiters[0].reply.is_closed() && waiters[3].reply.is_closed());
        assert!(!has_live_flush_demand(&waiters, DraftRevision(2)));
        prune_closed_flush_waiters(&mut waiters);
        assert_eq!(
            waiters.iter().map(|waiter| waiter.target).collect::<Vec<_>>(),
            vec![DraftRevision(1), DraftRevision(2)]
        );
        assert!(has_live_flush_demand(&waiters, DraftRevision(1)));

        drop(second_receiver);
        prune_closed_flush_waiters(&mut waiters);
        assert_eq!(waiters.len(), 1);
        assert_eq!(waiters[0].target, DraftRevision(2));
        drop(third_receiver);
        prune_closed_flush_waiters(&mut waiters);
        assert!(waiters.is_empty());
    }

    #[derive(Clone, Default)]
    struct FlushGateLimiter {
        started: Arc<AtomicUsize>,
        cancelled: Arc<AtomicUsize>,
        produced: Arc<AtomicUsize>,
        priorities: Arc<Mutex<Vec<DrafterPriority>>>,
        classes: Arc<Mutex<Vec<DrafterRequestClass>>>,
        entered: Arc<Notify>,
        released: Arc<Notify>,
        cancellation_observed: Arc<Notify>,
        completions: Arc<Mutex<Vec<DrafterPermitCompletion>>>,
    }

    impl FlushGateLimiter {
        fn assert_accounting(
            &self,
            started: usize,
            cancelled: usize,
            produced: usize,
            completions: &[DrafterPermitCompletion],
        ) {
            assert_eq!(self.started.load(Ordering::SeqCst), started);
            assert_eq!(self.cancelled.load(Ordering::SeqCst), cancelled);
            assert_eq!(self.produced.load(Ordering::SeqCst), produced);
            assert_eq!(self.completions.lock().unwrap().as_slice(), completions);
        }
    }

    struct FlushPermitProbe(Arc<Mutex<Vec<DrafterPermitCompletion>>>);

    impl crate::drafter::limiter::DrafterPermitLease for FlushPermitProbe {
        fn complete(
            self: Box<Self>,
            completion: DrafterPermitCompletion,
        ) -> Pin<Box<dyn Future<Output = ()> + Send>> {
            self.0.lock().unwrap().push(completion);
            Box::pin(async {})
        }
    }

    struct PendingFlushAcquire<'a> {
        gate: &'a FlushGateLimiter,
        completed: bool,
    }

    impl Drop for PendingFlushAcquire<'_> {
        fn drop(&mut self) {
            if !self.completed {
                self.gate.cancelled.fetch_add(1, Ordering::SeqCst);
                self.gate.cancellation_observed.notify_one();
            }
        }
    }

    impl DrafterRateLimiter for FlushGateLimiter {
        async fn acquire(
            &self,
            _key: DrafterRateLimitKey,
            priority: DrafterPriority,
            request_class: DrafterRequestClass,
        ) -> Result<DrafterPermit, DrafterAcquireError> {
            if matches!(priority, DrafterPriority::ChangedPreview | DrafterPriority::RefreshPreview)
            {
                let mut pending = PendingFlushAcquire { gate: self, completed: false };
                self.started.fetch_add(1, Ordering::SeqCst);
                self.priorities.lock().unwrap().push(priority);
                self.classes.lock().unwrap().push(request_class);
                self.entered.notify_one();
                self.released.notified().await;
                pending.completed = true;
                self.produced.fetch_add(1, Ordering::SeqCst);
                return Ok(DrafterPermit::from_lease(FlushPermitProbe(Arc::clone(
                    &self.completions,
                ))));
            }
            Ok(DrafterPermit::new())
        }

        fn penalize(&self, _scope: DrafterRateLimitScope, _retry_after: Duration) {}
    }

    #[derive(Default)]
    struct FlushLifecycleProbe {
        accepted: Notify,
        preview: Notify,
        completed: AtomicUsize,
    }

    impl DrafterObserver for FlushLifecycleProbe {
        fn record(&self, event: DrafterEvent) {
            match event.kind {
                DrafterEventKind::FlushStart => self.accepted.notify_one(),
                DrafterEventKind::FlushComplete => {
                    self.completed.fetch_add(1, Ordering::SeqCst);
                }
                DrafterEventKind::PreviewSuccess => self.preview.notify_one(),
                _ => {}
            }
        }
    }

    fn flush_cancellation_config() -> DraftConfig {
        DraftConfig {
            coalesce_window: Duration::from_secs(30),
            min_update_interval: Duration::from_millis(1),
            ..DraftConfig::default()
        }
    }

    async fn await_flush_probe(notify: &Notify) {
        tokio::time::timeout(Duration::from_secs(1), notify.notified()).await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn cancelled_flush_withdraws_only_urgent_admission_and_normal_preview_recovers() {
        let gate = FlushGateLimiter::default();
        let observer = Arc::new(FlushLifecycleProbe::default());
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend = FakeBackend { previews: Arc::clone(&previews), ..FakeBackend::default() };
        let (drafter, sink) = Drafter::snapshots_with_observer(
            backend,
            gate.clone(),
            flush_cancellation_config(),
            observer.clone(),
        )
        .unwrap();
        let revision = sink.update("dirty".to_owned()).unwrap();
        let mut flush = Box::pin(drafter.flush());
        assert!(futures::poll!(&mut flush).is_pending());
        await_flush_probe(&observer.accepted).await;
        await_flush_probe(&gate.entered).await;

        drop(flush);
        await_flush_probe(&gate.cancellation_observed).await;
        gate.assert_accounting(1, 1, 0, &[]);
        assert!(previews.lock().unwrap().is_empty());

        // The dirty revision is still eligible at its ordinary deadline,
        // with no live flush caller forcing another preview acquisition.
        tokio::time::advance(Duration::from_secs(30)).await;
        await_flush_probe(&gate.entered).await;
        gate.released.notify_one();
        await_flush_probe(&observer.preview).await;
        gate.assert_accounting(2, 1, 1, &[DrafterPermitCompletion::Success]);
        assert_eq!(&*previews.lock().unwrap(), &["dirty"]);
        assert_eq!(observer.completed.load(Ordering::SeqCst), 0);
        assert_eq!(drafter.flush().await.unwrap(), revision);
        drafter.abort().await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn cancelled_flush_does_not_restart_ordinary_due_admission() {
        let gate = FlushGateLimiter::default();
        let observer = Arc::new(FlushLifecycleProbe::default());
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend = FakeBackend { previews: Arc::clone(&previews), ..FakeBackend::default() };
        let (drafter, sink) = Drafter::snapshots_with_observer(
            backend,
            gate.clone(),
            flush_cancellation_config(),
            observer.clone(),
        )
        .unwrap();
        let revision = sink.update("ordinary".to_owned()).unwrap();
        tokio::time::advance(Duration::from_secs(30)).await;
        await_flush_probe(&gate.entered).await;

        // A single closed command already accepted into the normal channel
        // is not live demand and must not interrupt this ordinary acquire.
        let (reply, receiver) = oneshot::channel();
        drop(receiver);
        let target = (drafter.source_flush_target)(&drafter.source);
        assert_eq!(target.revision, revision);
        assert!(drafter.commands.send(Command::Flush { target, reply }).await.is_ok());
        tokio::time::sleep(Duration::from_millis(1)).await;
        gate.assert_accounting(1, 0, 0, &[]);

        let mut flush = Box::pin(drafter.flush());
        assert!(futures::poll!(&mut flush).is_pending());
        await_flush_probe(&observer.accepted).await;
        tokio::time::sleep(Duration::from_millis(1)).await;
        gate.assert_accounting(1, 0, 0, &[]);
        drop(flush);
        tokio::time::sleep(Duration::from_millis(1)).await;
        gate.assert_accounting(1, 0, 0, &[]);

        gate.released.notify_one();
        await_flush_probe(&observer.preview).await;
        assert_eq!(&*previews.lock().unwrap(), &["ordinary"]);
        gate.assert_accounting(1, 0, 1, &[DrafterPermitCompletion::Success]);
        assert_eq!(observer.completed.load(Ordering::SeqCst), 0);
        drafter.abort().await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn flush_join_preserves_refresh_only_for_already_delivered_target() {
        let gate = FlushGateLimiter::default();
        let observer = Arc::new(FlushLifecycleProbe::default());
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend =
            FakeBackend { previews: Arc::clone(&previews), expires_without_refresh: true };
        let (drafter, sink) = Drafter::snapshots_with_observer(
            backend,
            gate.clone(),
            DraftConfig {
                refresh_interval: Duration::from_secs(5),
                request_timeout: Duration::from_secs(1),
                ..flush_cancellation_config()
            },
            observer.clone(),
        )
        .unwrap();
        let old = sink.update("old".to_owned()).unwrap();
        let mut initial = Box::pin(drafter.flush());
        assert!(futures::poll!(&mut initial).is_pending());
        await_flush_probe(&observer.accepted).await;
        await_flush_probe(&gate.entered).await;
        gate.released.notify_one();
        assert_eq!(
            tokio::time::timeout(Duration::from_secs(1), initial).await.unwrap().unwrap(),
            old
        );
        await_flush_probe(&observer.preview).await;
        tokio::time::advance(Duration::from_secs(5)).await;
        await_flush_probe(&gate.entered).await;
        gate.assert_accounting(2, 0, 1, &[DrafterPermitCompletion::Success]);

        // A satisfied flush can complete while the refresh waits, without
        // discarding its admission. A new revision needs ChangedPreview.
        assert_eq!(
            tokio::time::timeout(Duration::from_secs(1), drafter.flush()).await.unwrap().unwrap(),
            old
        );
        await_flush_probe(&observer.accepted).await;
        gate.assert_accounting(2, 0, 1, &[DrafterPermitCompletion::Success]);
        let latest = sink.update("latest".to_owned()).unwrap();
        let mut live = Box::pin(drafter.flush());
        assert!(futures::poll!(&mut live).is_pending());
        await_flush_probe(&observer.accepted).await;
        await_flush_probe(&gate.cancellation_observed).await;
        await_flush_probe(&gate.entered).await;
        gate.assert_accounting(3, 1, 1, &[DrafterPermitCompletion::Success]);
        assert_eq!(
            gate.priorities.lock().unwrap().as_slice(),
            &[
                DrafterPriority::ChangedPreview,
                DrafterPriority::RefreshPreview,
                DrafterPriority::ChangedPreview,
            ]
        );
        assert_eq!(&*previews.lock().unwrap(), &["old"]);
        gate.released.notify_one();
        assert_eq!(
            tokio::time::timeout(Duration::from_secs(1), live).await.unwrap().unwrap(),
            latest
        );
        gate.assert_accounting(
            3,
            1,
            2,
            &[DrafterPermitCompletion::Success, DrafterPermitCompletion::Success],
        );
        assert_eq!(&*previews.lock().unwrap(), &["old", "latest"]);
        assert_eq!(observer.completed.load(Ordering::SeqCst), 3);
        drafter.abort().await.unwrap();
    }

    // The public timing contract permits a watchdog refresh to use the
    // newest dirty payload before ordinary coalescing expires, but an
    // independently eligible changed preview must use changed priority.
    // Use different first-request classes to catch stale admission as well
    // as stale observer labels; no network or external scheduler.
    struct RefreshPriorityBackend {
        previews: Arc<Mutex<Vec<String>>>,
    }

    impl DrafterBackend for RefreshPriorityBackend {
        type Preview = String;
        type Final = String;
        type SegmentOutput = String;
        type Output = String;
        type Error = std::convert::Infallible;

        fn capabilities(&self) -> DrafterCapabilities {
            DrafterCapabilities {
                mode: DrafterMode::NativeDraft,
                expires_without_refresh: true,
                supports_draft_thinking: false,
                supports_rich_preview: false,
            }
        }

        fn first_request_class(&self, operation: DrafterOperation) -> DrafterRequestClass {
            if operation == DrafterOperation::Refresh {
                DrafterRequestClass::Mutation
            } else {
                DrafterRequestClass::Send
            }
        }

        async fn update(&mut self, preview: String) -> Result<PreviewAck, Self::Error> {
            self.previews.lock().unwrap().push(preview);
            Ok(PreviewAck)
        }
        async fn commit_segment(&mut self, payload: &String) -> Result<String, Self::Error> {
            Ok(payload.clone())
        }
        async fn finish(&mut self, payload: &String) -> Result<String, Self::Error> {
            Ok(payload.clone())
        }
        async fn abort(&mut self) -> Result<(), Self::Error> {
            Ok(())
        }
        fn classify_error(
            &self,
            _: DrafterOperation,
            error: &Self::Error,
        ) -> DrafterErrorDisposition {
            match *error {}
        }
    }

    #[derive(Default)]
    struct RefreshPriorityObserver {
        preview: Notify,
        successful_operations: Mutex<Vec<DrafterOperation>>,
        events: Mutex<Vec<DrafterEvent>>,
        metrics: super::super::DrafterMetricsCollector,
    }

    impl DrafterObserver for RefreshPriorityObserver {
        fn record(&self, event: DrafterEvent) {
            self.events.lock().unwrap().push(event);
            self.metrics.record(event);
            if event.kind == DrafterEventKind::PreviewSuccess {
                self.successful_operations
                    .lock()
                    .unwrap()
                    .push(event.operation.expect("actual operation"));
                self.preview.notify_one();
            }
        }
    }

    async fn plain_dirty_after_refresh_wait(release_at_ms: u64, expect_event_coherence: bool) {
        const COALESCE: Duration = Duration::from_millis(10);
        let gate = FlushGateLimiter::default();
        let observer = Arc::new(RefreshPriorityObserver::default());
        let previews = Arc::new(Mutex::new(Vec::new()));
        let (drafter, sink) = Drafter::snapshots_with_observer(
            RefreshPriorityBackend { previews: previews.clone() },
            gate.clone(),
            DraftConfig {
                coalesce_window: COALESCE,
                min_update_interval: Duration::from_millis(1),
                refresh_interval: Duration::from_secs(5),
                request_timeout: Duration::from_secs(1),
                ..DraftConfig::default()
            },
            observer.clone(),
        )
        .unwrap();
        let old = sink.update("old".to_owned()).unwrap();
        let mut initial = Box::pin(drafter.flush());
        assert!(futures::poll!(initial.as_mut()).is_pending());
        await_flush_probe(&gate.entered).await;
        gate.released.notify_one();
        assert_eq!(initial.await.unwrap(), old);
        await_flush_probe(&observer.preview).await;
        tokio::time::advance(Duration::from_secs(5)).await;
        await_flush_probe(&gate.entered).await;
        gate.assert_accounting(2, 0, 1, &[DrafterPermitCompletion::Success]);
        assert_eq!(
            gate.priorities.lock().unwrap().as_slice(),
            &[DrafterPriority::ChangedPreview, DrafterPriority::RefreshPreview]
        );

        // No flush or command is issued for the latest payload.
        let latest = sink.update("latest".to_owned()).unwrap();
        assert!(latest > old);
        let dirty = tokio::time::Instant::now();
        let release_at = Duration::from_millis(release_at_ms);
        let changed_eligible = release_at >= COALESCE;
        // Real release and coalescing timer can become ready on one poll.
        // Set explicit virtual time first, release before yielding the
        // current-thread test to the worker. Either cancelled pending
        // refresh or refunded unused grant is a valid transition.
        let mut advance = Box::pin(tokio::time::advance(release_at));
        assert!(futures::poll!(advance.as_mut()).is_pending());
        assert_eq!(tokio::time::Instant::now(), dirty + release_at);
        gate.released.notify_one();
        advance.await;

        // Await either actual successful delivery or actual updated
        // acquisition. If the old grant was produced but unused, that
        // completion is the independent reason to release the next gate.
        let mut observed_new_gate = false;
        tokio::time::timeout(Duration::from_secs(1), async {
        tokio::select! {
            biased;
            _ = observer.preview.notified() => {},
            _ = gate.entered.notified() => {
                observed_new_gate = true;
                if gate.completions.lock().unwrap().contains(&DrafterPermitCompletion::NoRequest) {
                    gate.released.notify_one();
                }
                await_flush_probe(&observer.preview).await;
            }
        }
        }).await.expect("actual refresh delivery/reclassified gate did not arrive");
        assert_eq!(
            tokio::time::Instant::now(),
            dirty + release_at,
            "no hidden clock advance to satisfy changed-priority witness"
        );

        let priorities = gate.priorities.lock().unwrap().clone();
        let classes = gate.classes.lock().unwrap().clone();
        let operations = observer.successful_operations.lock().unwrap().clone();
        assert_eq!(&*previews.lock().unwrap(), &["old", "latest"]);
        if expect_event_coherence {
            let events = observer.events.lock().unwrap();
            let refreshes = events
                .iter()
                .enumerate()
                .filter(|(_, e)| e.kind == DrafterEventKind::Refresh)
                .collect::<Vec<_>>();
            assert_eq!(
                refreshes.len(),
                1,
                "one maintenance request must not count abandoned refresh admission"
            );
            let (refresh_index, refresh) = refreshes[0];
            assert_eq!(
                refresh.revision,
                Some(latest),
                "Refresh event must identify actual maintenance snapshot rather than prior \
                 admission target"
            );
            assert_eq!(refresh.operation, Some(DrafterOperation::Refresh));
            let started = events
                .iter()
                .position(|event| {
                    event.kind == DrafterEventKind::PreviewStart && event.revision == Some(latest)
                })
                .expect("actual latest preview start");
            assert!(refresh_index < started);
            assert_eq!(observer.metrics.snapshot().refresh_requests, 1);
        }
        if changed_eligible {
            assert_eq!(
                priorities,
                vec![
                    DrafterPriority::ChangedPreview,
                    DrafterPriority::RefreshPreview,
                    DrafterPriority::ChangedPreview,
                ],
                "independently due plain update must not inherit refresh admission priority"
            );
            assert_eq!(
                classes,
                vec![
                    DrafterRequestClass::Send,
                    DrafterRequestClass::Mutation,
                    DrafterRequestClass::Send,
                ]
            );
            assert_eq!(operations, vec![DrafterOperation::Preview, DrafterOperation::Preview]);
            let outcomes = gate.completions.lock().unwrap();
            let refunded =
                outcomes.iter().filter(|v| **v == DrafterPermitCompletion::NoRequest).count();
            assert_eq!(
                gate.cancelled.load(Ordering::SeqCst) + refunded,
                1,
                "cancel the obsolete pending acquire or refund the actual unused grant exactly \
                 once"
            );
        } else {
            assert!(!observed_new_gate);
            assert_eq!(
                priorities,
                vec![DrafterPriority::ChangedPreview, DrafterPriority::RefreshPreview]
            );
            assert_eq!(classes, vec![DrafterRequestClass::Send, DrafterRequestClass::Mutation]);
            assert_eq!(operations, vec![DrafterOperation::Preview, DrafterOperation::Refresh]);
            gate.assert_accounting(
                2,
                0,
                2,
                &[DrafterPermitCompletion::Success, DrafterPermitCompletion::Success],
            );
        }
        drafter.abort().await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn plain_update_during_refresh_wait_reclassifies_when_coalesced_due() {
        plain_dirty_after_refresh_wait(10, false).await;
    }

    #[tokio::test(start_paused = true)]
    async fn plain_update_during_refresh_wait_keeps_refresh_before_coalescing() {
        plain_dirty_after_refresh_wait(9, false).await;
    }

    #[tokio::test(start_paused = true)]
    async fn refresh_event_uses_actual_snapshot_before_coalescing() {
        plain_dirty_after_refresh_wait(9, true).await;
    }

    #[tokio::test(start_paused = true)]
    async fn refresh_event_once_for_reclassified_coeligible_request() {
        plain_dirty_after_refresh_wait(10, true).await;
    }

    #[tokio::test(start_paused = true)]
    async fn abandoned_refresh_admission_does_not_count_request() {
        let gate = FlushGateLimiter::default();
        let observer = Arc::new(RefreshPriorityObserver::default());
        let previews = Arc::new(Mutex::new(Vec::new()));
        let (drafter, sink) = Drafter::snapshots_with_observer(
            RefreshPriorityBackend { previews: previews.clone() },
            gate.clone(),
            DraftConfig {
                coalesce_window: Duration::from_millis(10),
                min_update_interval: Duration::from_millis(1),
                refresh_interval: Duration::from_secs(5),
                request_timeout: Duration::from_secs(1),
                ..DraftConfig::default()
            },
            observer.clone(),
        )
        .unwrap();
        let old = sink.update("old".to_owned()).unwrap();
        let mut initial = Box::pin(drafter.flush());
        assert!(futures::poll!(initial.as_mut()).is_pending());
        await_flush_probe(&gate.entered).await;
        gate.released.notify_one();
        assert_eq!(initial.await.unwrap(), old);
        await_flush_probe(&observer.preview).await;
        tokio::time::advance(Duration::from_secs(5)).await;
        await_flush_probe(&gate.entered).await;
        gate.assert_accounting(2, 0, 1, &[DrafterPermitCompletion::Success]);
        // Never release this refresh grant. Abort must cancel the actual
        // pending admission, without a new preview request or refresh event.
        tokio::time::timeout(Duration::from_secs(1), drafter.abort()).await.unwrap().unwrap();
        gate.assert_accounting(2, 1, 1, &[DrafterPermitCompletion::Success]);
        assert_eq!(&*previews.lock().unwrap(), &["old"]);
        assert_eq!(
            observer.metrics.snapshot().refresh_requests,
            0,
            "abandoned maintenance admission must not count refresh request"
        );
        assert!(!observer
            .events
            .lock()
            .unwrap()
            .iter()
            .any(|e| e.kind == DrafterEventKind::Refresh));
    }

    #[tokio::test(start_paused = true)]
    async fn simultaneous_flush_cancellation_and_grant_never_force_obsolete_urgency() {
        let gate = FlushGateLimiter::default();
        let observer = Arc::new(FlushLifecycleProbe::default());
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend = FakeBackend { previews: Arc::clone(&previews), ..FakeBackend::default() };
        let (drafter, sink) = Drafter::snapshots_with_observer(
            backend,
            gate.clone(),
            flush_cancellation_config(),
            observer.clone(),
        )
        .unwrap();
        sink.update("ordinary later".to_owned()).unwrap();
        let mut flush = Box::pin(drafter.flush());
        assert!(futures::poll!(&mut flush).is_pending());
        await_flush_probe(&observer.accepted).await;
        await_flush_probe(&gate.entered).await;

        // Both readiness and withdrawal are published without an intervening
        // worker poll. Either branch can win: no request may start, and a
        // completed acquisition must receive exactly NoRequest.
        gate.released.notify_one();
        drop(flush);
        tokio::time::sleep(Duration::from_millis(1)).await;
        assert!(previews.lock().unwrap().is_empty());
        assert_eq!(observer.completed.load(Ordering::SeqCst), 0);
        match gate.produced.load(Ordering::SeqCst) {
            0 => gate.assert_accounting(1, 1, 0, &[]),
            1 => gate.assert_accounting(1, 0, 1, &[DrafterPermitCompletion::NoRequest]),
            other => panic!("one acquisition produced {other} permits"),
        }
        drafter.abort().await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn pending_urgent_cancellation_preserves_due_watchdog() {
        // Cancellation after a pending urgent acquire crosses the watchdog
        // deadline, both with and without a simultaneous grant.
        for simultaneous_grant in [false, true] {
            let gate = FlushGateLimiter::default();
            let observer = Arc::new(RecordingObserver::default());
            let previews = Arc::new(Mutex::new(Vec::new()));
            let backend =
                FakeBackend { previews: Arc::clone(&previews), expires_without_refresh: true };
            let (drafter, sink) = Drafter::snapshots_with_observer(
                backend,
                gate.clone(),
                DraftConfig {
                    coalesce_window: Duration::from_secs(40),
                    refresh_interval: Duration::from_secs(15),
                    request_timeout: Duration::from_secs(5),
                    ..flush_cancellation_config()
                },
                observer.clone(),
            )
            .unwrap();
            let first = sink.update("A".to_owned()).unwrap();
            let mut initial = Box::pin(drafter.flush());
            assert!(futures::poll!(&mut initial).is_pending());
            await_flush_probe(&gate.entered).await;
            gate.released.notify_one();
            assert_eq!(initial.await.unwrap(), first);
            let acknowledged_at = Instant::now();
            tokio::time::advance(Duration::from_secs(1)).await;
            let dirty = sink.update("B".to_owned()).unwrap();
            let mut urgent = Box::pin(drafter.flush());
            assert!(futures::poll!(&mut urgent).is_pending());
            await_flush_probe(&gate.entered).await;
            gate.assert_accounting(2, 0, 1, &[DrafterPermitCompletion::Success]);
            tokio::time::advance(Duration::from_millis(14_001)).await;
            assert!(Instant::now() >= acknowledged_at + Duration::from_secs(15));
            if simultaneous_grant {
                gate.released.notify_one();
            }
            drop(urgent);
            if !simultaneous_grant {
                for _ in 0..64 {
                    tokio::task::yield_now().await;
                }
                assert_eq!(
                    gate.cancelled.load(Ordering::SeqCst),
                    0,
                    "cancelled urgent waiter abandoned an independently due watchdog"
                );
                gate.assert_accounting(2, 0, 1, &[DrafterPermitCompletion::Success]);
                gate.released.notify_one();
            }
            for _ in 0..256 {
                if observer.events.lock().unwrap().iter().any(|e| {
                    e.kind == DrafterEventKind::PreviewSuccess && e.revision == Some(dirty)
                }) {
                    break;
                }
                tokio::task::yield_now().await;
            }
            assert_eq!(
                &*previews.lock().unwrap(),
                &["A", "B"],
                "due watchdog must use the existing urgent admission exactly once"
            );
            assert_eq!(
                gate.priorities.lock().unwrap().as_slice(),
                &[DrafterPriority::ChangedPreview, DrafterPriority::ChangedPreview]
            );
            gate.assert_accounting(
                2,
                0,
                2,
                &[DrafterPermitCompletion::Success, DrafterPermitCompletion::Success],
            );
            assert!(Instant::now() <= acknowledged_at + Duration::from_millis(15_002));
            {
                let events = observer.events.lock().unwrap();
                assert_eq!(
                    events
                        .iter()
                        .filter(|e| e.kind == DrafterEventKind::PreviewSuccess
                            && e.revision == Some(dirty)
                            && e.operation == Some(DrafterOperation::Preview))
                        .count(),
                    1
                );
                assert_eq!(
                    events.iter().filter(|e| e.kind == DrafterEventKind::Refresh).count(),
                    1
                );
            }
            assert_eq!(drafter.flush().await.unwrap(), dirty);
            drafter.abort().await.unwrap();
        }
    }

    async fn check_live_flush_after_peer_cancellation(stop: bool, cancel_peer: bool) {
        let gate = FlushGateLimiter::default();
        let observer = Arc::new(FlushLifecycleProbe::default());
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend = FakeBackend { previews: Arc::clone(&previews), ..FakeBackend::default() };
        let (drafter, sink) = Drafter::snapshots_with_observer(
            backend,
            gate.clone(),
            flush_cancellation_config(),
            observer.clone(),
        )
        .unwrap();
        sink.update("first".to_owned()).unwrap();
        let mut first = Box::pin(drafter.flush());
        assert!(futures::poll!(&mut first).is_pending());
        await_flush_probe(&observer.accepted).await;
        await_flush_probe(&gate.entered).await;

        gate.assert_accounting(1, 0, 0, &[]);
        let latest = sink.update("latest".to_owned()).unwrap();
        let mut live = Box::pin(drafter.flush());
        assert!(futures::poll!(&mut live).is_pending());
        await_flush_probe(&observer.accepted).await;
        // Allow the accepted live command to settle back into a pending
        // acquire, without advancing anywhere near the coalescing deadline.
        tokio::time::sleep(Duration::from_millis(1)).await;
        gate.assert_accounting(1, 0, 0, &[]);

        let mut first = if cancel_peer {
            drop(first);
            tokio::time::sleep(Duration::from_millis(1)).await;
            gate.assert_accounting(1, 0, 0, &[]);
            None
        } else {
            Some(first)
        };

        if stop {
            let handle = drafter.handle();
            tokio::time::timeout(Duration::from_secs(1), handle.stop()).await.unwrap().unwrap();
            assert!(matches!(live.await, Err(DraftFlushError::WorkerStopped)));
            gate.assert_accounting(1, 1, 0, &[]);
            assert_eq!(observer.completed.load(Ordering::SeqCst), 0);
            assert!(previews.lock().unwrap().is_empty());
            assert!(matches!(sink.update("closed".to_owned()), Err(DraftPushError::Closed)));
        } else {
            gate.released.notify_one();
            assert_eq!(
                tokio::time::timeout(Duration::from_secs(1), live).await.unwrap().unwrap(),
                latest
            );
            if let Some(first) = first.take() {
                assert_eq!(
                    tokio::time::timeout(Duration::from_secs(1), first).await.unwrap().unwrap(),
                    latest
                );
            }
            assert_eq!(&*previews.lock().unwrap(), &["latest"]);
            gate.assert_accounting(1, 0, 1, &[DrafterPermitCompletion::Success]);
            assert_eq!(observer.completed.load(Ordering::SeqCst), if cancel_peer { 1 } else { 2 });
            drop(first);
            drafter.abort().await.unwrap();
        }
    }

    #[tokio::test(start_paused = true)]
    async fn cancelled_flush_peer_does_not_restart_live_admission() {
        check_live_flush_after_peer_cancellation(false, true).await;
        check_live_flush_after_peer_cancellation(false, false).await;
    }

    #[tokio::test(start_paused = true)]
    async fn cancelled_flush_peer_does_not_prevent_terminal_shutdown() {
        check_live_flush_after_peer_cancellation(true, true).await;
    }

    #[tokio::test(start_paused = true)]
    async fn latest_snapshot_is_sent_once_after_coalesce_window() {
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend = FakeBackend { previews: Arc::clone(&previews), ..FakeBackend::default() };
        let (drafter, sink) = Drafter::snapshots(
            backend,
            NoopLimiter,
            DraftConfig { min_update_interval: Duration::from_millis(1), ..DraftConfig::default() },
        )
        .unwrap();
        for value in 0..100 {
            sink.update(value.to_string()).unwrap();
        }
        tokio::time::advance(Duration::from_millis(100)).await;
        drafter.flush().await.unwrap();
        assert_eq!(&*previews.lock().unwrap(), &["99"]);
        let _ = drafter.abort().await;
    }

    #[tokio::test(start_paused = true)]
    async fn sink_rejects_updates_after_finish_starts() {
        let (drafter, sink) = Drafter::snapshots(
            FakeBackend::default(),
            NoopLimiter,
            DraftConfig { min_update_interval: Duration::from_millis(1), ..DraftConfig::default() },
        )
        .unwrap();
        let finish = tokio::spawn(async move { drafter.finish("done".to_owned()).await });
        tokio::task::yield_now().await;
        assert!(matches!(sink.update("late".to_owned()), Err(DraftPushError::Closed)));
        finish.await.unwrap().unwrap();
    }

    /// #342 measurement harness (not a correctness gate): size of the
    /// unpolled `finish()` future for a `FakeBackend` snapshot drafter.
    /// Run explicitly:
    /// `cargo test -p teloxide --lib --features drafter
    /// drafter_finish_future_size_measurement --release -- --ignored
    /// --nocapture`
    /// `finish()` consumes the `Drafter` by value, so the future owns the
    /// drafter state plus the final payload; the caller holds it once
    /// per draft (see the size table in `teloxide-core`'s download
    /// harness). Dropping the unpolled future drops the drafter, which
    /// aborts its worker.
    #[tokio::test]
    #[ignore = "measurement harness for #342; run explicitly"]
    async fn drafter_finish_future_size_measurement() {
        let (drafter, _sink) =
            Drafter::snapshots(FakeBackend::default(), NoopLimiter, DraftConfig::default())
                .unwrap();
        let future = drafter.finish("done".to_owned());
        eprintln!("drafter_finish_future_size_bytes={}", std::mem::size_of_val(&future));
        drop(future);

        let (drafter, _sink) =
            Drafter::snapshots(FakeBackend::default(), NoopLimiter, DraftConfig::default())
                .unwrap();
        let pinned = Box::pin(drafter.finish("done".to_owned()));
        eprintln!("drafter_finish_future_pinned_bytes={}", std::mem::size_of_val(&*pinned));
        drop(pinned);
    }

    #[tokio::test(start_paused = true)]
    async fn finish_preempts_preview_waiting_for_limiter() {
        let previews = Arc::new(Mutex::new(Vec::new()));
        let preview_started = Arc::new(tokio::sync::Notify::new());
        let backend = FakeBackend { previews: Arc::clone(&previews), ..FakeBackend::default() };
        let limiter = BlockingPreviewLimiter { preview_started: Arc::clone(&preview_started) };
        let (drafter, sink) = Drafter::snapshots(
            backend,
            limiter,
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                ..DraftConfig::default()
            },
        )
        .unwrap();

        sink.update("stale".to_owned()).unwrap();
        tokio::time::advance(Duration::from_millis(2)).await;
        preview_started.notified().await;
        let result = drafter.finish("final".to_owned()).await.unwrap();

        assert_eq!(result, "final");
        assert!(previews.lock().unwrap().is_empty());
    }

    #[tokio::test(start_paused = true)]
    async fn closed_source_is_rechecked_after_permit() {
        let previews = Arc::new(Mutex::new(Vec::new()));
        let permit_started = Arc::new(tokio::sync::Notify::new());
        let release_permit = Arc::new(tokio::sync::Notify::new());
        let backend = FakeBackend { previews: Arc::clone(&previews), ..FakeBackend::default() };
        let limiter = PermitGateLimiter {
            permit_started: Arc::clone(&permit_started),
            release_permit: Arc::clone(&release_permit),
        };
        let (drafter, sink) = Drafter::snapshots(
            backend,
            limiter,
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                ..DraftConfig::default()
            },
        )
        .unwrap();

        sink.update("stale".to_owned()).unwrap();
        tokio::time::advance(Duration::from_millis(2)).await;
        permit_started.notified().await;
        drafter.source.close();
        release_permit.notify_one();

        let result = drafter.finish("final".to_owned()).await.unwrap();
        assert_eq!(result, "final");
        assert!(previews.lock().unwrap().is_empty());
    }

    #[tokio::test(start_paused = true)]
    async fn snapshot_is_built_after_permit_and_uses_latest_revision() {
        let previews = Arc::new(Mutex::new(Vec::new()));
        let permit_started = Arc::new(tokio::sync::Notify::new());
        let release_permit = Arc::new(tokio::sync::Notify::new());
        let backend = FakeBackend { previews: Arc::clone(&previews), ..FakeBackend::default() };
        let limiter = PermitGateLimiter {
            permit_started: Arc::clone(&permit_started),
            release_permit: Arc::clone(&release_permit),
        };
        let (drafter, sink) = Drafter::snapshots(
            backend,
            limiter,
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                ..DraftConfig::default()
            },
        )
        .unwrap();

        sink.update("old".to_owned()).unwrap();
        tokio::time::advance(Duration::from_millis(2)).await;
        permit_started.notified().await;
        sink.update("latest".to_owned()).unwrap();
        release_permit.notify_one();
        drafter.flush().await.unwrap();

        assert_eq!(&*previews.lock().unwrap(), &["latest"]);
        let _ = drafter.abort().await;
    }

    struct TextAccumulator(String);

    impl DraftAccumulator for TextAccumulator {
        type Update = String;
        type Preview = String;

        fn apply(&mut self, update: Self::Update) {
            self.0.push_str(&update);
        }

        fn snapshot(&self) -> Option<Self::Preview> {
            (!self.0.is_empty()).then(|| self.0.clone())
        }

        fn reset_segment(&mut self) {
            self.0.clear();
        }
    }

    #[cfg(feature = "webhooks-axum")]
    async fn review_first_send<L: DrafterRateLimiter>(limiter: L, empty_first: bool) -> usize {
        use crate::{drafter::EditInPlaceBackend, types::ChatId, Bot};
        use axum::{routing::post, Router};

        let socket = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = socket.local_addr().unwrap();
        let calls = Arc::new(AtomicUsize::new(0));
        let counter = calls.clone();
        let router = Router::new().route(
            "/bot123:offline/SendMessage",
            post(move |body: String| {
                let counter = counter.clone();
                async move {
                    let body: serde_json::Value = serde_json::from_str(&body).unwrap();
                    assert_eq!(body["text"], "visible");
                    counter.fetch_add(1, Ordering::SeqCst);
                    // The server received the complete request but never acknowledged it.
                    std::future::pending::<()>().await;
                }
            }),
        );
        let server = tokio::spawn(async move { axum::serve(socket, router).await.unwrap() });
        let client = reqwest::Client::builder().no_proxy().build().unwrap();
        let bot = Bot::with_client("123:offline", client)
            .set_api_url(format!("http://{addr}").parse().unwrap());
        let backend = EditInPlaceBackend::new(bot, ChatId(7));
        let config = DraftConfig {
            request_timeout: Duration::from_millis(200),
            retry_initial: Duration::from_millis(10),
            min_update_interval: Duration::from_millis(10),
            ..DraftConfig::default()
        };
        let (drafter, sink) =
            Drafter::accumulating(TextAccumulator(String::new()), backend, limiter, config)
                .unwrap();
        if empty_first {
            sink.push(String::new()).unwrap();
            drafter.flush().await.unwrap();
            assert_eq!(calls.load(Ordering::SeqCst), 0);
        }
        sink.push("visible".into()).unwrap();
        let result = tokio::time::timeout(Duration::from_secs(5), drafter.flush()).await.unwrap();
        server.abort();
        assert!(matches!(result, Err(DraftFlushError::PreviewDisabled)), "{result:?}");
        calls.load(Ordering::SeqCst)
    }

    #[cfg(feature = "webhooks-axum")]
    #[tokio::test]
    async fn review_lost_first_receipt_in_process() {
        let limiter = || InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO);
        assert_eq!(review_first_send(limiter(), false).await, 1);
        assert_eq!(review_first_send(limiter(), true).await, 1);
    }

    #[cfg(feature = "webhooks-axum")]
    #[tokio::test]
    async fn review_lost_first_receipt_outbound() {
        let limiter = || {
            DrafterOutboundLimiter::new(
                OutboundQueue::new_spawn(OutboundSettings {
                    limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
                    queue_capacity: 16,
                    aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
                })
                .unwrap(),
            )
        };
        assert_eq!(review_first_send(limiter(), false).await, 1);
        assert_eq!(review_first_send(limiter(), true).await, 1);
    }

    #[tokio::test]
    async fn empty_accumulator_snapshot_does_not_hold_scheduler_lane() {
        let snapshot_calls = Arc::new(AtomicUsize::new(0));
        let contexts_installed = Arc::new(AtomicUsize::new(0));
        let requests_started = Arc::new(AtomicUsize::new(0));
        let backend = ContextBackend {
            context: None,
            contexts_installed: Arc::clone(&contexts_installed),
            requests_started: Arc::clone(&requests_started),
        };
        let (drafter, sink) = Drafter::accumulating(
            NoneOnceAccumulator { snapshot_calls: Arc::clone(&snapshot_calls) },
            backend,
            queue_backed_drafter_limiter_with_global_window(),
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                request_timeout: Duration::from_secs(1),
                retry_initial: Duration::from_millis(1),
                retry_max: Duration::from_millis(10),
                terminal_timeout: Duration::from_secs(1),
                ..DraftConfig::default()
            },
        )
        .unwrap();

        sink.push("update".to_owned()).unwrap();
        tokio::time::sleep(Duration::from_millis(20)).await;
        assert!(snapshot_calls.load(Ordering::Relaxed) >= 1);
        sink.push("update2".to_owned()).unwrap();
        tokio::time::sleep(Duration::from_millis(50)).await;

        assert!(snapshot_calls.load(Ordering::Relaxed) >= 2);
        assert_eq!(contexts_installed.load(Ordering::Relaxed), 1);
        assert_eq!(requests_started.load(Ordering::Relaxed), 1);
        let _ = drafter.abort().await;
    }

    #[tokio::test(start_paused = true)]
    async fn accumulator_builds_preview_only_when_worker_reads_it() {
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend = FakeBackend { previews: Arc::clone(&previews), ..FakeBackend::default() };
        let (drafter, sink) = Drafter::accumulating(
            TextAccumulator(String::new()),
            backend,
            NoopLimiter,
            DraftConfig {
                coalesce_window: Duration::from_millis(10),
                min_update_interval: Duration::from_millis(1),
                ..DraftConfig::default()
            },
        )
        .unwrap();
        sink.push("a".to_owned()).unwrap();
        sink.push("b".to_owned()).unwrap();
        tokio::time::advance(Duration::from_millis(11)).await;
        drafter.flush().await.unwrap();
        assert_eq!(&*previews.lock().unwrap(), &["ab"]);
        let _ = drafter.abort().await;
    }

    #[tokio::test(start_paused = true)]
    async fn accumulator_resets_after_segment_commit() {
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend = FakeBackend { previews: Arc::clone(&previews), ..FakeBackend::default() };
        let (mut drafter, sink) = Drafter::accumulating(
            TextAccumulator(String::new()),
            backend,
            NoopLimiter,
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                ..DraftConfig::default()
            },
        )
        .unwrap();

        sink.push("abc".to_owned()).unwrap();
        drafter.flush().await.unwrap();
        drafter.commit_segment("abc".to_owned()).await.unwrap();
        sink.push("d".to_owned()).unwrap();
        drafter.flush().await.unwrap();

        assert_eq!(&*previews.lock().unwrap(), &["abc", "d"]);
        let _ = drafter.abort().await;
    }

    #[tokio::test(start_paused = true)]
    async fn active_deadline_validation_rejects_overflow_without_a_fixed_duration_cap() {
        use crate::drafter::{DraftConfigError, DraftStartError};

        for (name, config) in [
            (
                "coalesce_window",
                DraftConfig { coalesce_window: Duration::MAX, ..DraftConfig::default() },
            ),
            (
                "min_update_interval",
                DraftConfig { min_update_interval: Duration::MAX, ..DraftConfig::default() },
            ),
            (
                "request_timeout",
                DraftConfig { request_timeout: Duration::MAX, ..DraftConfig::default() },
            ),
            (
                "terminal_timeout",
                DraftConfig { terminal_timeout: Duration::MAX, ..DraftConfig::default() },
            ),
        ] {
            assert!(matches!(
                Drafter::snapshots(FakeBackend::default(), NoopLimiter, config),
                Err(DraftStartError::InvalidConfig(DraftConfigError::UnrepresentableDeadline(field)))
                    if field == name
            ));
        }

        let long = Duration::from_secs(25 * 60 * 60);
        let (drafter, _sink) = Drafter::snapshots(
            FakeBackend::default(),
            NoopLimiter,
            DraftConfig {
                coalesce_window: long,
                min_update_interval: long,
                request_timeout: long,
                terminal_timeout: long,
                refresh_interval: Duration::MAX,
                retry_initial: Duration::MAX,
                retry_max: Duration::MAX,
                ..DraftConfig::default()
            },
        )
        .expect("25-hour active durations and non-absolute fields remain valid");
        drafter.abort().await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn preview_rechecks_the_clock_horizon_before_backend_invocation() {
        let now = Instant::now();
        let mut valid = 0;
        let mut invalid = u64::MAX;
        while invalid - valid > 1 {
            let probe = valid + (invalid - valid) / 2;
            if super::checked_timer_deadline(now, Duration::from_secs(probe)).is_some() {
                valid = probe;
            } else {
                invalid = probe;
            }
        }
        let request_timeout = Duration::from_secs(valid - 1);
        let backend = FakeBackend::default();
        let previews = Arc::clone(&backend.previews);
        let (drafter, sink) = Drafter::snapshots(
            backend,
            NoopLimiter,
            DraftConfig { request_timeout, ..DraftConfig::default() },
        )
        .expect("the request timer fits at startup");
        tokio::time::advance(Duration::from_secs(3)).await;
        assert!(super::checked_timer_deadline(Instant::now(), request_timeout).is_none());
        sink.push("state".to_owned()).unwrap();
        assert!(matches!(drafter.flush().await, Err(DraftFlushError::PreviewDisabled)));
        assert!(previews.lock().unwrap().is_empty());
    }

    #[tokio::test(start_paused = true)]
    async fn non_expiring_preview_does_not_evaluate_unused_refresh_interval() {
        let backend = FakeBackend::default();
        let previews = Arc::clone(&backend.previews);
        let (drafter, sink) = Drafter::snapshots(
            backend,
            NoopLimiter,
            DraftConfig { refresh_interval: Duration::MAX, ..DraftConfig::default() },
        )
        .unwrap();
        sink.push("state".to_owned()).unwrap();
        drafter.flush().await.unwrap();
        tokio::time::advance(Duration::from_secs(60)).await;
        assert_eq!(&*previews.lock().unwrap(), &["state"]);
        drafter.abort().await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn expiring_backend_is_refreshed_without_new_updates() {
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend =
            FakeBackend { previews: Arc::clone(&previews), expires_without_refresh: true };
        let (drafter, sink) = Drafter::snapshots(
            backend,
            NoopLimiter,
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                refresh_interval: Duration::from_millis(20),
                request_timeout: Duration::from_millis(5),
                ..DraftConfig::default()
            },
        )
        .unwrap();
        sink.update("state".to_owned()).unwrap();
        drafter.flush().await.unwrap();
        for _ in 0..5 {
            tokio::task::yield_now().await;
        }
        tokio::time::advance(Duration::from_millis(25)).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(previews.lock().unwrap().len(), 2);
        let _ = drafter.abort().await;
    }

    #[tokio::test(start_paused = true)]
    async fn preview_transient_backoff_doubles_caps_and_resets_after_success() {
        struct PreviewStarts(tokio::sync::mpsc::UnboundedSender<Instant>);

        impl DrafterObserver for PreviewStarts {
            fn record(&self, event: DrafterEvent) {
                if event.kind == DrafterEventKind::PreviewStart {
                    let _ = self.0.send(Instant::now());
                }
            }
        }

        async fn next(rx: &mut tokio::sync::mpsc::UnboundedReceiver<Instant>) -> Instant {
            tokio::time::timeout(Duration::from_secs(1), rx.recv()).await.unwrap().unwrap()
        }

        fn assert_delay(from: Instant, to: Instant, ms: u64) {
            let elapsed = to.duration_since(from);
            // Tokio may round a sleep deadline up to the next tick.
            assert!(
                (Duration::from_millis(ms)..=Duration::from_millis(ms + 1)).contains(&elapsed),
                "expected {ms}ms plus at most one timer tick, got {elapsed:?}"
            );
        }

        let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel();
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend = ClassifiedBackend {
            previews: Arc::clone(&previews),
            update_calls: 0,
            fail_updates_at: &[1, 2, 3, 4, 6],
            final_attempts: Arc::new(Mutex::new(0)),
            retry_final_once: false,
            rejected_final: false,
            ambiguous_final: false,
            commit_attempts: Arc::new(Mutex::new(0)),
            retry_commit_once: false,
            invalid_commit_once: false,
            cleanup_retry_once: false,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::new(Mutex::new(0)),
            preview_message_id: None,
            expires_without_refresh: false,
        };
        let (drafter, sink) = Drafter::snapshots_with_observer(
            backend,
            NoopLimiter,
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                retry_initial: Duration::from_millis(20),
                retry_max: Duration::from_millis(60),
                ..DraftConfig::default()
            },
            Arc::new(PreviewStarts(tx)),
        )
        .unwrap();

        sink.update("first".to_owned()).unwrap();
        let mut previous = next(&mut rx).await;
        for delay in [20, 40, 60, 60] {
            let current = next(&mut rx).await;
            assert_delay(previous, current, delay);
            previous = current;
        }
        drafter.flush().await.unwrap();

        sink.update("second".to_owned()).unwrap();
        let first = next(&mut rx).await;
        let retry = next(&mut rx).await;
        assert_delay(first, retry, 20);
        assert_eq!(
            previews.lock().unwrap().as_slice(),
            ["first", "first", "first", "first", "first", "second", "second"]
        );
        drafter.flush().await.unwrap();
        drafter.abort().await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn refresh_respects_retry_backoff() {
        let previews = Arc::new(Mutex::new(Vec::new()));
        let backend = ClassifiedBackend {
            previews: Arc::clone(&previews),
            update_calls: 0,
            fail_updates_at: &[2],
            final_attempts: Arc::new(Mutex::new(0)),
            retry_final_once: false,
            rejected_final: false,
            ambiguous_final: false,
            commit_attempts: Arc::new(Mutex::new(0)),
            retry_commit_once: false,
            invalid_commit_once: false,
            cleanup_retry_once: false,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::new(Mutex::new(0)),
            preview_message_id: None,
            expires_without_refresh: true,
        };
        let limiter = InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO);
        let (drafter, sink) = Drafter::snapshots(
            backend,
            limiter,
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                refresh_interval: Duration::from_millis(10),
                request_timeout: Duration::from_millis(5),
                retry_initial: Duration::from_millis(20),
                retry_max: Duration::from_millis(40),
                ..DraftConfig::default()
            },
        )
        .unwrap();

        sink.update("state".to_owned()).unwrap();
        drafter.flush().await.unwrap();
        tokio::time::advance(Duration::from_millis(11)).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(previews.lock().unwrap().len(), 2);

        tokio::time::advance(Duration::from_millis(19)).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(previews.lock().unwrap().len(), 2);

        tokio::time::advance(Duration::from_millis(1)).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(previews.lock().unwrap().len(), 3);
        let _ = drafter.abort().await;
    }

    #[tokio::test(start_paused = true)]
    async fn classified_preview_error_reaches_observer_without_raw_error() {
        let backend = ClassifiedBackend {
            previews: Arc::new(Mutex::new(Vec::new())),
            update_calls: 0,
            fail_updates_at: &[1],
            final_attempts: Arc::new(Mutex::new(0)),
            retry_final_once: false,
            rejected_final: false,
            ambiguous_final: false,
            commit_attempts: Arc::new(Mutex::new(0)),
            retry_commit_once: false,
            invalid_commit_once: false,
            cleanup_retry_once: false,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::new(Mutex::new(0)),
            preview_message_id: None,
            expires_without_refresh: false,
        };
        let observer = RecordingObserver::default();
        let observer_ref = Arc::new(observer.clone());
        let (drafter, sink) = Drafter::snapshots_with_observer(
            backend,
            NoopLimiter,
            DraftConfig { max_consecutive_preview_failures: Some(1), ..DraftConfig::default() },
            Arc::clone(&observer_ref) as Arc<dyn DrafterObserver>,
        )
        .unwrap();

        sink.update("preview".to_owned()).unwrap();
        assert!(matches!(drafter.flush().await, Err(DraftFlushError::PreviewDisabled)));

        let classified_error = {
            let errors = observer.errors.lock().unwrap();
            let error = errors
                .iter()
                .find(|error| error.event.kind == DrafterEventKind::PreviewError)
                .expect("classified preview error");
            assert_eq!(error.disposition.class, DrafterErrorClass::Transient { retry_safe: true });
            assert_eq!(error.disposition.delivery, DeliveryCertainty::Unknown);
            *error
        };
        let metrics = super::super::DrafterMetricsCollector::default();
        metrics.record_error(classified_error);
        let error_metrics = metrics.error_snapshot();
        assert_eq!(error_metrics.transient_errors, 1);
        assert_eq!(error_metrics.unknown_delivery_errors, 1);
        let _ = drafter.abort().await;
    }

    #[tokio::test(start_paused = true)]
    async fn final_retries_explicit_retry_after() {
        let final_attempts = Arc::new(Mutex::new(0));
        let backend = ClassifiedBackend {
            previews: Arc::new(Mutex::new(Vec::new())),
            update_calls: 0,
            fail_updates_at: &[],
            final_attempts: Arc::clone(&final_attempts),
            retry_final_once: true,
            rejected_final: false,
            ambiguous_final: false,
            commit_attempts: Arc::new(Mutex::new(0)),
            retry_commit_once: false,
            invalid_commit_once: false,
            cleanup_retry_once: false,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::new(Mutex::new(0)),
            preview_message_id: None,
            expires_without_refresh: false,
        };
        let limiter = InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO);
        let (drafter, _sink) =
            Drafter::snapshots(backend, limiter, DraftConfig::default()).unwrap();
        let finish = tokio::spawn(async move { drafter.finish("final".to_owned()).await });

        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(*final_attempts.lock().unwrap(), 1);
        tokio::time::advance(Duration::from_millis(20)).await;
        let result = finish.await.unwrap().unwrap();

        assert_eq!(result, "final");
        assert_eq!(*final_attempts.lock().unwrap(), 2);
    }

    #[tokio::test(start_paused = true)]
    async fn preview_retry_after_honors_full_finite_delay_across_checkpoints() {
        let attempts = Arc::new(Mutex::new(0));
        let abort_calls = Arc::new(Mutex::new(0));
        let checkpoint = Duration::from_secs(24 * 60 * 60);
        let retry_after = checkpoint + Duration::from_secs(12 * 60 * 60);
        let backend = AlwaysRetryAfterBackend {
            retry_after,
            preview_attempts: Some(Arc::clone(&attempts)),
            commit_attempts: Arc::new(Mutex::new(0)),
            finish_attempts: Arc::new(Mutex::new(0)),
            abort_calls: Arc::clone(&abort_calls),
        };
        let (drafter, sink) =
            Drafter::snapshots(backend, NoopLimiter, DraftConfig::default()).unwrap();
        sink.push("preview".to_owned()).unwrap();
        tokio::time::advance(Duration::from_millis(100)).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(*attempts.lock().unwrap(), 1);

        // A daily wake checks the remaining delay; it must not admit a
        // new attempt. The one full interval after rejection still applies.
        tokio::time::advance(checkpoint).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(*attempts.lock().unwrap(), 1);

        let one_ms = Duration::from_millis(1);
        tokio::time::advance(retry_after - checkpoint - one_ms).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(*attempts.lock().unwrap(), 1);
        tokio::time::advance(one_ms).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(*attempts.lock().unwrap(), 2);

        tokio::time::timeout(Duration::from_secs(1), drafter.abort()).await.unwrap().unwrap();
        assert_eq!(*abort_calls.lock().unwrap(), 1);
    }

    #[test]
    fn unknown_preview_delivery_requires_an_addressed_operation() {
        for mode in [DrafterMode::EditInPlace, DrafterMode::StatusEditThenSendFinal] {
            assert!(!preview_timeout_retry_safe(mode, DrafterRequestClass::Send, false));
            assert!(!preview_timeout_retry_safe(mode, DrafterRequestClass::Send, true));
            assert!(!preview_timeout_retry_safe(mode, DrafterRequestClass::Mutation, false));
            assert!(preview_timeout_retry_safe(mode, DrafterRequestClass::Mutation, true));
        }
        assert!(preview_timeout_retry_safe(
            DrafterMode::NativeDraft,
            DrafterRequestClass::Mutation,
            false,
        ));
    }

    #[tokio::test(start_paused = true)]
    async fn preview_retry_after_honors_consecutive_failure_budget() {
        let attempts = Arc::new(Mutex::new(0));
        let backend = AlwaysRetryAfterBackend {
            retry_after: Duration::from_secs(1),
            preview_attempts: Some(Arc::clone(&attempts)),
            commit_attempts: Arc::new(Mutex::new(0)),
            finish_attempts: Arc::new(Mutex::new(0)),
            abort_calls: Arc::new(Mutex::new(0)),
        };
        let (drafter, sink) = Drafter::snapshots(
            backend,
            NoopLimiter,
            DraftConfig { max_consecutive_preview_failures: Some(1), ..DraftConfig::default() },
        )
        .unwrap();
        sink.push("preview".to_owned()).unwrap();
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(3), drafter.flush()).await,
            Ok(Err(DraftFlushError::PreviewDisabled))
        ));
        assert_eq!(*attempts.lock().unwrap(), 1);
        let _ = drafter.abort().await;
    }

    async fn empty_snapshot_is_neutral_contract<L: DrafterRateLimiter>(limiter: L) {
        struct OptionalSnapshot(Option<String>);
        impl DraftAccumulator for OptionalSnapshot {
            type Update = Option<String>;
            type Preview = String;
            fn apply(&mut self, update: Self::Update) {
                self.0 = update;
            }
            fn snapshot(&self) -> Option<Self::Preview> {
                self.0.clone()
            }
            fn reset_segment(&mut self) {
                self.0 = None;
            }
        }
        let attempts = Arc::new(Mutex::new(0));
        let observer = RecordingObserver::default();
        let backend = AlwaysRetryAfterBackend {
            retry_after: Duration::from_secs(1),
            preview_attempts: Some(Arc::clone(&attempts)),
            commit_attempts: Arc::new(Mutex::new(0)),
            finish_attempts: Arc::new(Mutex::new(0)),
            abort_calls: Arc::new(Mutex::new(0)),
        };
        let (owner, sink) = Drafter::accumulating_with_observer(
            OptionalSnapshot(None),
            backend,
            limiter,
            DraftConfig { max_consecutive_preview_failures: Some(2), ..DraftConfig::default() },
            Arc::new(observer.clone()),
        )
        .unwrap();
        sink.push(Some("first".into())).unwrap();
        tokio::time::timeout(Duration::from_secs(3), async {
            loop {
                if observer
                    .events
                    .lock()
                    .unwrap()
                    .iter()
                    .any(|e| e.kind == DrafterEventKind::RetryAfter)
                {
                    break;
                }
                tokio::time::sleep(Duration::from_millis(1)).await;
            }
        })
        .await
        .unwrap();
        sink.push(None).unwrap();
        tokio::time::timeout(Duration::from_secs(3), owner.flush()).await.unwrap().unwrap();
        assert_eq!(
            *attempts.lock().unwrap(),
            1,
            "empty snapshot is not a request or backend confirmation"
        );
        sink.push(Some("second".into())).unwrap();
        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(3), owner.flush()).await,
            Ok(Err(DraftFlushError::PreviewDisabled))
        ));
        assert_eq!(*attempts.lock().unwrap(), 2);
        let _ = owner.abort().await;
    }

    #[tokio::test(start_paused = true)]
    async fn empty_snapshot_does_not_reset_consecutive_failures_in_process_or_outbound() {
        empty_snapshot_is_neutral_contract(InProcessRateLimiter::new(
            Duration::ZERO,
            Duration::ZERO,
        ))
        .await;
        let limiter = DrafterOutboundLimiter::new(
            OutboundQueue::new_spawn(OutboundSettings {
                limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
                queue_capacity: 16,
                aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
            })
            .unwrap(),
        );
        empty_snapshot_is_neutral_contract(limiter).await;
    }

    #[tokio::test(start_paused = true)]
    async fn overflowing_preview_retry_stays_pending_and_can_be_aborted() {
        let attempts = Arc::new(Mutex::new(0));
        let abort_calls = Arc::new(Mutex::new(0));
        let backend = AlwaysRetryAfterBackend {
            retry_after: Duration::MAX,
            preview_attempts: Some(Arc::clone(&attempts)),
            commit_attempts: Arc::new(Mutex::new(0)),
            finish_attempts: Arc::new(Mutex::new(0)),
            abort_calls: Arc::clone(&abort_calls),
        };
        let (drafter, sink) =
            Drafter::snapshots(backend, NoopLimiter, DraftConfig::default()).unwrap();
        sink.push("preview".to_owned()).unwrap();
        tokio::time::advance(Duration::from_millis(100)).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(*attempts.lock().unwrap(), 1);
        tokio::time::advance(Duration::from_secs(2 * 24 * 60 * 60)).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(*attempts.lock().unwrap(), 1);
        tokio::time::timeout(Duration::from_secs(1), drafter.abort()).await.unwrap().unwrap();
        assert_eq!(*abort_calls.lock().unwrap(), 1);
    }

    #[tokio::test(start_paused = true)]
    async fn final_retry_after_budget_is_bounded() {
        let finish_attempts = Arc::new(Mutex::new(0));
        let observer = RecordingObserver::default();
        let observer_ref = Arc::new(observer.clone());
        let backend = AlwaysRetryAfterBackend {
            retry_after: Duration::from_millis(20),
            preview_attempts: None,
            commit_attempts: Arc::new(Mutex::new(0)),
            finish_attempts: Arc::clone(&finish_attempts),
            abort_calls: Arc::new(Mutex::new(0)),
        };
        let (drafter, _sink) = Drafter::snapshots_with_observer(
            backend,
            NoopLimiter,
            DraftConfig {
                terminal_retry_budget: 2,
                terminal_timeout: Duration::from_secs(1),
                ..DraftConfig::default()
            },
            Arc::clone(&observer_ref) as Arc<dyn DrafterObserver>,
        )
        .unwrap();

        let finish = tokio::spawn(async move { drafter.finish("final".to_owned()).await });
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        for _ in 0..2 {
            tokio::time::advance(Duration::from_millis(20)).await;
            for _ in 0..3 {
                tokio::task::yield_now().await;
            }
        }
        let result = tokio::time::timeout(Duration::from_secs(1), finish)
            .await
            .expect("finish must not retry forever")
            .unwrap();

        assert!(matches!(
            result,
            Err(DraftFinishError::Backend {
                class: DrafterErrorClass::RetryAfter { .. },
                delivery: DeliveryCertainty::Rejected,
                ..
            })
        ));
        assert_eq!(*finish_attempts.lock().unwrap(), 3);
        assert!(observer
            .events
            .lock()
            .unwrap()
            .iter()
            .any(|event| event.kind == DrafterEventKind::RetryExhausted));
    }

    #[tokio::test(start_paused = true)]
    async fn terminal_deadline_before_first_permit_still_aborts_preview() {
        for route in [PendingTerminalRoute::Commit, PendingTerminalRoute::Finish] {
            let commit_attempts = Arc::new(Mutex::new(0));
            let final_attempts = Arc::new(Mutex::new(0));
            let abort_calls = Arc::new(Mutex::new(0));
            let backend = ClassifiedBackend {
                previews: Arc::new(Mutex::new(Vec::new())),
                update_calls: 0,
                fail_updates_at: &[],
                final_attempts: Arc::clone(&final_attempts),
                retry_final_once: false,
                rejected_final: false,
                ambiguous_final: false,
                commit_attempts: Arc::clone(&commit_attempts),
                retry_commit_once: false,
                invalid_commit_once: false,
                cleanup_retry_once: false,
                abort_cleanup_retry_once: false,
                abort_calls: Arc::clone(&abort_calls),
                preview_message_id: Some(teloxide_core::types::MessageId(91)),
                expires_without_refresh: false,
            };
            let limiter = InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO);
            limiter.penalize(DrafterRateLimitScope::Global, Duration::from_secs(10));
            let (mut drafter, _sink) = Drafter::snapshots(
                backend,
                limiter,
                DraftConfig {
                    request_timeout: Duration::from_secs(1),
                    terminal_timeout: Duration::from_secs(1),
                    ..DraftConfig::default()
                },
            )
            .unwrap();

            match route {
                PendingTerminalRoute::Commit => assert!(matches!(
                    drafter.commit_segment("segment".to_owned()).await,
                    Err(DraftCommitError::DeadlineExceeded {
                        delivery: DeliveryCertainty::NotAttempted
                    })
                )),
                PendingTerminalRoute::Finish => assert!(matches!(
                    drafter.finish("final".to_owned()).await,
                    Err(DraftFinishError::DeadlineExceeded {
                        delivery: DeliveryCertainty::NotAttempted
                    })
                )),
                PendingTerminalRoute::Abort => unreachable!(),
            }
            assert_eq!(*commit_attempts.lock().unwrap(), 0);
            assert_eq!(*final_attempts.lock().unwrap(), 0);
            assert_eq!(*abort_calls.lock().unwrap(), 1);
        }
    }

    #[tokio::test(start_paused = true)]
    async fn retry_after_beyond_terminal_deadline_still_runs_cleanup() {
        for retry_after in [Duration::from_millis(20), Duration::MAX] {
            let abort_calls = Arc::new(Mutex::new(0));
            let backend = AlwaysRetryAfterBackend {
                retry_after,
                preview_attempts: None,
                commit_attempts: Arc::new(Mutex::new(0)),
                finish_attempts: Arc::new(Mutex::new(0)),
                abort_calls: Arc::clone(&abort_calls),
            };
            let (drafter, _sink) = Drafter::snapshots(
                backend,
                NoopLimiter,
                DraftConfig {
                    request_timeout: Duration::from_secs(1),
                    terminal_timeout: Duration::from_millis(10),
                    ..DraftConfig::default()
                },
            )
            .unwrap();

            let finish = tokio::spawn(async move { drafter.finish("final".to_owned()).await });
            for _ in 0..3 {
                tokio::task::yield_now().await;
            }
            tokio::time::advance(Duration::from_millis(10)).await;
            let result = finish.await.unwrap();

            assert!(matches!(
                result,
                Err(DraftFinishError::DeadlineExceeded { delivery: DeliveryCertainty::Rejected })
            ));
            assert_eq!(*abort_calls.lock().unwrap(), 1);
        }
    }

    #[tokio::test(start_paused = true)]
    async fn segment_retry_after_beyond_terminal_deadline_preserves_rejected_cleanup() {
        for retry_after in [Duration::from_millis(20), Duration::MAX] {
            let abort_calls = Arc::new(Mutex::new(0));
            let backend = AlwaysRetryAfterBackend {
                retry_after,
                preview_attempts: None,
                commit_attempts: Arc::new(Mutex::new(0)),
                finish_attempts: Arc::new(Mutex::new(0)),
                abort_calls: Arc::clone(&abort_calls),
            };
            let (mut drafter, _sink) = Drafter::snapshots(
                backend,
                NoopLimiter,
                DraftConfig {
                    request_timeout: Duration::from_secs(1),
                    terminal_timeout: Duration::from_millis(10),
                    ..DraftConfig::default()
                },
            )
            .unwrap();

            let commit =
                tokio::spawn(async move { drafter.commit_segment("segment".to_owned()).await });
            for _ in 0..3 {
                tokio::task::yield_now().await;
            }
            tokio::time::advance(Duration::from_millis(10)).await;
            let result = commit.await.unwrap();

            assert!(matches!(
                result,
                Err(DraftCommitError::DeadlineExceeded { delivery: DeliveryCertainty::Rejected })
            ));
            assert_eq!(*abort_calls.lock().unwrap(), 1);
        }
    }

    #[tokio::test(start_paused = true)]
    async fn segment_commit_retry_after_budget_is_bounded() {
        let commit_attempts = Arc::new(Mutex::new(0));
        let backend = AlwaysRetryAfterBackend {
            retry_after: Duration::from_millis(20),
            preview_attempts: None,
            commit_attempts: Arc::clone(&commit_attempts),
            finish_attempts: Arc::new(Mutex::new(0)),
            abort_calls: Arc::new(Mutex::new(0)),
        };
        let (mut drafter, _sink) = Drafter::snapshots(
            backend,
            NoopLimiter,
            DraftConfig {
                terminal_retry_budget: 2,
                terminal_timeout: Duration::from_secs(1),
                ..DraftConfig::default()
            },
        )
        .unwrap();

        let commit =
            tokio::spawn(async move { drafter.commit_segment("segment".to_owned()).await });
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        for _ in 0..2 {
            tokio::time::advance(Duration::from_millis(20)).await;
            for _ in 0..3 {
                tokio::task::yield_now().await;
            }
        }
        let result = tokio::time::timeout(Duration::from_secs(1), commit)
            .await
            .expect("commit must not retry forever")
            .unwrap();

        assert!(matches!(
            result,
            Err(DraftCommitError::Backend {
                class: DrafterErrorClass::RetryAfter { .. },
                delivery: DeliveryCertainty::Rejected,
                ..
            })
        ));
        assert_eq!(*commit_attempts.lock().unwrap(), 3);
    }

    #[tokio::test(start_paused = true)]
    async fn caller_cancellation_stops_terminal_retry() {
        let finish_attempts = Arc::new(Mutex::new(0));
        let backend = AlwaysRetryAfterBackend {
            retry_after: Duration::from_millis(20),
            preview_attempts: None,
            commit_attempts: Arc::new(Mutex::new(0)),
            finish_attempts: Arc::clone(&finish_attempts),
            abort_calls: Arc::new(Mutex::new(0)),
        };
        let (drafter, _sink) = Drafter::snapshots(
            backend,
            NoopLimiter,
            DraftConfig { terminal_timeout: Duration::from_secs(10), ..DraftConfig::default() },
        )
        .unwrap();
        let finish = tokio::spawn(async move { drafter.finish("final".to_owned()).await });

        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(*finish_attempts.lock().unwrap(), 1);
        finish.abort();
        let _ = finish.await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        tokio::time::advance(Duration::from_secs(30)).await;
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }

        assert_eq!(*finish_attempts.lock().unwrap(), 1);
    }

    #[tokio::test(start_paused = true)]
    async fn terminal_request_timeout_matrix_preserves_public_outcomes() {
        use PendingTerminalRoute::{Abort, Commit, Finish};

        for route in [Commit, Finish, Abort] {
            let calls = Arc::new(Mutex::new(Vec::new()));
            let entered = Arc::new(tokio::sync::Notify::new());
            let backend =
                HangingBackend { calls: Arc::clone(&calls), entered: Arc::clone(&entered) };
            let (mut drafter, _sink) = Drafter::snapshots(
                backend,
                NoopLimiter,
                DraftConfig {
                    request_timeout: Duration::from_millis(20),
                    terminal_timeout: Duration::from_secs(1),
                    ..DraftConfig::default()
                },
            )
            .unwrap();
            let operation = tokio::spawn(Box::pin(async move {
                match route {
                    Commit => assert!(matches!(
                        drafter.commit_segment("segment".to_owned()).await,
                        Err(DraftCommitError::RequestTimeout {
                            delivery: DeliveryCertainty::Unknown
                        })
                    )),
                    Finish => assert!(matches!(
                        drafter.finish("final".to_owned()).await,
                        Err(DraftFinishError::RequestTimeout {
                            delivery: DeliveryCertainty::Unknown
                        })
                    )),
                    Abort => assert!(matches!(
                        drafter.abort().await,
                        Err(DraftAbortError::RequestTimeout)
                    )),
                }
            }));

            tokio::time::timeout(Duration::from_secs(1), entered.notified())
                .await
                .expect("backend must be entered");
            let started = Instant::now();
            tokio::time::advance(Duration::from_millis(19)).await;
            assert!(!operation.is_finished(), "{route:?}: deadline fired early");
            tokio::time::advance(Duration::from_millis(1)).await;
            tokio::time::timeout(Duration::from_secs(1), operation)
                .await
                .expect("request timeout must finish")
                .unwrap();
            assert!(started.elapsed() < Duration::from_secs(1), "{route:?}: terminal timeout used");
            assert_eq!(calls.lock().unwrap().as_slice(), [route]);
        }
    }

    #[tokio::test(start_paused = true)]
    async fn cleanup_has_its_own_timeout_after_terminal_deadline() {
        let abort_calls = Arc::new(Mutex::new(0));
        let observer = RecordingObserver::default();
        let observer_ref = Arc::new(observer.clone());
        let backend = HangingAbortBackend { abort_calls: Arc::clone(&abort_calls) };
        let (drafter, _sink) = Drafter::snapshots_with_observer(
            backend,
            NoopLimiter,
            DraftConfig {
                request_timeout: Duration::from_millis(20),
                terminal_timeout: Duration::from_millis(1),
                ..DraftConfig::default()
            },
            Arc::clone(&observer_ref) as Arc<dyn DrafterObserver>,
        )
        .unwrap();

        let finish = tokio::spawn(async move { drafter.finish("final".to_owned()).await });
        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        tokio::time::advance(Duration::from_millis(21)).await;
        let result = finish.await.unwrap();

        assert!(matches!(
            result,
            Err(DraftFinishError::Backend {
                class: DrafterErrorClass::Permanent,
                delivery: DeliveryCertainty::Rejected,
                ..
            })
        ));
        assert_eq!(*abort_calls.lock().unwrap(), 1);
        assert!(observer.events.lock().unwrap().iter().any(|event| {
            event.kind == DrafterEventKind::BackendTimeout
                && event.operation == Some(DrafterOperation::Cleanup)
        }));
    }

    #[tokio::test(start_paused = true)]
    async fn cleanup_retry_after_penalizes_shared_limiter() {
        let penalties = Arc::new(Mutex::new(Vec::new()));
        let limiter = RecordingLimiter { penalties: Arc::clone(&penalties) };
        let backend = ClassifiedBackend {
            previews: Arc::new(Mutex::new(Vec::new())),
            update_calls: 0,
            fail_updates_at: &[],
            final_attempts: Arc::new(Mutex::new(0)),
            retry_final_once: false,
            rejected_final: false,
            ambiguous_final: false,
            commit_attempts: Arc::new(Mutex::new(0)),
            retry_commit_once: false,
            invalid_commit_once: false,
            cleanup_retry_once: true,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::new(Mutex::new(0)),
            preview_message_id: Some(teloxide_core::types::MessageId(77)),
            expires_without_refresh: false,
        };
        let observer = RecordingObserver::default();
        let observer_ref = Arc::new(observer.clone());
        let (drafter, _sink) = Drafter::snapshots_with_observer(
            backend,
            limiter,
            DraftConfig::default(),
            Arc::clone(&observer_ref) as Arc<dyn DrafterObserver>,
        )
        .unwrap();

        drafter.finish("final".to_owned()).await.unwrap();

        assert_eq!(
            penalties.lock().unwrap().as_slice(),
            &[(DrafterRateLimitScope::Global, Duration::from_millis(20))]
        );
        let events = observer.events.lock().unwrap();
        let cleanup_event = events
            .iter()
            .find(|event| event.kind == DrafterEventKind::CleanupError)
            .expect("cleanup event");
        assert_eq!(cleanup_event.preview_message_id, Some(teloxide_core::types::MessageId(77)));
    }

    #[tokio::test(start_paused = true)]
    async fn cleanup_failure_detaches_old_preview_before_next_segment() {
        let observer = RecordingObserver::default();
        let observer_ref = Arc::new(observer.clone());
        let backend = ClassifiedBackend {
            previews: Arc::new(Mutex::new(Vec::new())),
            update_calls: 0,
            fail_updates_at: &[],
            final_attempts: Arc::new(Mutex::new(0)),
            retry_final_once: false,
            rejected_final: false,
            ambiguous_final: false,
            commit_attempts: Arc::new(Mutex::new(0)),
            retry_commit_once: false,
            invalid_commit_once: false,
            cleanup_retry_once: true,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::new(Mutex::new(0)),
            preview_message_id: Some(teloxide_core::types::MessageId(77)),
            expires_without_refresh: false,
        };
        let (mut drafter, sink) = Drafter::snapshots_with_observer(
            backend,
            NoopLimiter,
            DraftConfig::default(),
            Arc::clone(&observer_ref) as Arc<dyn DrafterObserver>,
        )
        .unwrap();

        drafter.commit_segment("segment".to_owned()).await.unwrap();
        sink.update("next segment".to_owned()).unwrap();
        drafter.flush().await.unwrap();

        let events = observer.events.lock().unwrap();
        let cleanup_event = events
            .iter()
            .find(|event| event.kind == DrafterEventKind::CleanupError)
            .expect("cleanup event");
        assert_eq!(cleanup_event.preview_message_id, Some(teloxide_core::types::MessageId(77)));
        let preview_start = events
            .iter()
            .rev()
            .find(|event| event.kind == DrafterEventKind::PreviewStart)
            .expect("next segment preview");
        assert_eq!(preview_start.preview_message_id, None);
    }

    #[tokio::test(start_paused = true)]
    async fn abort_cleanup_retry_after_penalizes_shared_limiter() {
        for best_effort in [false, true] {
            let penalties = Arc::new(Mutex::new(Vec::new()));
            let calls = Arc::new(Mutex::new(0));
            let limiter = RecordingLimiter { penalties: Arc::clone(&penalties) };
            let backend = ClassifiedBackend {
                previews: Arc::new(Mutex::new(Vec::new())),
                update_calls: 0,
                fail_updates_at: &[],
                final_attempts: Arc::new(Mutex::new(0)),
                retry_final_once: false,
                rejected_final: false,
                ambiguous_final: false,
                commit_attempts: Arc::new(Mutex::new(0)),
                retry_commit_once: false,
                invalid_commit_once: false,
                cleanup_retry_once: best_effort,
                abort_cleanup_retry_once: !best_effort,
                abort_calls: Arc::clone(&calls),
                preview_message_id: Some(teloxide_core::types::MessageId(88)),
                expires_without_refresh: false,
            };
            let observer = RecordingObserver::default();
            let (drafter, _sink) = Drafter::snapshots_with_observer(
                backend,
                limiter,
                DraftConfig::default(),
                Arc::new(observer.clone()) as Arc<dyn DrafterObserver>,
            )
            .unwrap();

            let result = drafter.abort().await;
            if best_effort {
                assert!(result.is_ok());
            } else {
                assert!(matches!(result, Err(DraftAbortError::Backend(TestError::RetryAfter))));
            }
            assert_eq!(*calls.lock().unwrap(), 1);
            assert_eq!(
                penalties.lock().unwrap().as_slice(),
                &[(DrafterRateLimitScope::Global, Duration::from_millis(20))]
            );
            let events = observer.events.lock().unwrap();
            assert_eq!(
                events.iter().filter(|event| event.kind == DrafterEventKind::RetryAfter).count(),
                1
            );
            assert_eq!(
                events.iter().filter(|event| event.kind == DrafterEventKind::CleanupError).count(),
                1
            );
            assert_eq!(
                events.iter().any(|event| event.kind == DrafterEventKind::AbortError),
                !best_effort
            );
        }
    }

    #[tokio::test(start_paused = true)]
    async fn segment_commit_retries_explicit_retry_after() {
        let commit_attempts = Arc::new(Mutex::new(0));
        let backend = ClassifiedBackend {
            previews: Arc::new(Mutex::new(Vec::new())),
            update_calls: 0,
            fail_updates_at: &[],
            final_attempts: Arc::new(Mutex::new(0)),
            retry_final_once: false,
            rejected_final: false,
            ambiguous_final: false,
            commit_attempts: Arc::clone(&commit_attempts),
            retry_commit_once: true,
            invalid_commit_once: false,
            cleanup_retry_once: false,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::new(Mutex::new(0)),
            preview_message_id: None,
            expires_without_refresh: false,
        };
        let limiter = InProcessRateLimiter::new(Duration::ZERO, Duration::ZERO);
        let (mut drafter, _sink) =
            Drafter::snapshots(backend, limiter, DraftConfig::default()).unwrap();
        let commit =
            tokio::spawn(async move { drafter.commit_segment("segment".to_owned()).await });

        for _ in 0..3 {
            tokio::task::yield_now().await;
        }
        assert_eq!(*commit_attempts.lock().unwrap(), 1);
        tokio::time::advance(Duration::from_millis(20)).await;
        assert_eq!(commit.await.unwrap().unwrap(), "segment");
        assert_eq!(*commit_attempts.lock().unwrap(), 2);
    }

    #[tokio::test(start_paused = true)]
    async fn review_flush_after_invalid_commit() {
        let commit_attempts = Arc::new(Mutex::new(0));
        let backend = ClassifiedBackend {
            previews: Arc::new(Mutex::new(Vec::new())),
            update_calls: 0,
            fail_updates_at: &[],
            final_attempts: Arc::new(Mutex::new(0)),
            retry_final_once: false,
            rejected_final: false,
            ambiguous_final: false,
            commit_attempts: Arc::clone(&commit_attempts),
            retry_commit_once: false,
            invalid_commit_once: true,
            cleanup_retry_once: false,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::new(Mutex::new(0)),
            preview_message_id: None,
            expires_without_refresh: false,
        };
        let (mut drafter, sink) =
            Drafter::snapshots(backend, NoopLimiter, DraftConfig::default()).unwrap();

        sink.push("pending preview".to_owned()).unwrap();
        let first = drafter.commit_segment("invalid".to_owned()).await;
        assert!(matches!(
            first,
            Err(DraftCommitError::Backend {
                source: TestError::InvalidPayload,
                class: DrafterErrorClass::InvalidPayload,
                delivery: DeliveryCertainty::NotAttempted,
            })
        ));
        assert!(matches!(
            sink.update("must wait for corrected commit".to_owned()),
            Err(DraftPushError::ClosedForTransition)
        ));

        let (outcome, ()) =
            tokio::join!(tokio::time::timeout(Duration::from_secs(2), drafter.flush()), async {
                for _ in 0..30 {
                    tokio::time::advance(Duration::from_millis(100)).await;
                }
            });
        assert_eq!(drafter.commit_segment("corrected".to_owned()).await.unwrap(), "corrected");
        assert_eq!(*commit_attempts.lock().unwrap(), 2);
        drafter.finish("final".to_owned()).await.unwrap();
        assert!(matches!(outcome, Ok(Err(_))), "undeliverable flush: {outcome:?}");
    }

    #[tokio::test(start_paused = true)]
    async fn review_preview_retry_after_budget() {
        let attempts = Arc::new(Mutex::new(0));
        let backend = AlwaysRetryAfterBackend {
            retry_after: Duration::from_secs(1),
            preview_attempts: Some(Arc::clone(&attempts)),
            commit_attempts: Arc::new(Mutex::new(0)),
            finish_attempts: Arc::new(Mutex::new(0)),
            abort_calls: Arc::new(Mutex::new(0)),
        };
        let config =
            DraftConfig { max_consecutive_preview_failures: Some(1), ..DraftConfig::default() };
        let (drafter, sink) = Drafter::snapshots(backend, NoopLimiter, config).unwrap();
        sink.push("preview".to_owned()).unwrap();
        let outcome = tokio::time::timeout(Duration::from_millis(3500), drafter.flush()).await;
        let count = *attempts.lock().unwrap();
        assert_eq!(count, 1, "flush result: {outcome:?}");
        assert!(matches!(outcome, Ok(Err(DraftFlushError::PreviewDisabled))));
    }

    #[tokio::test(start_paused = true)]
    async fn invalid_segment_commit_keeps_worker_for_corrected_payload() {
        let commit_attempts = Arc::new(Mutex::new(0));
        let backend = ClassifiedBackend {
            previews: Arc::new(Mutex::new(Vec::new())),
            update_calls: 0,
            fail_updates_at: &[],
            final_attempts: Arc::new(Mutex::new(0)),
            retry_final_once: false,
            rejected_final: false,
            ambiguous_final: false,
            commit_attempts: Arc::clone(&commit_attempts),
            retry_commit_once: false,
            invalid_commit_once: true,
            cleanup_retry_once: false,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::new(Mutex::new(0)),
            preview_message_id: None,
            expires_without_refresh: false,
        };
        let (mut drafter, sink) =
            Drafter::snapshots(backend, NoopLimiter, DraftConfig::default()).unwrap();

        sink.update("pending preview".to_owned()).unwrap();
        let first = drafter.commit_segment("invalid".to_owned()).await;
        assert!(matches!(
            first,
            Err(DraftCommitError::Backend {
                source: TestError::InvalidPayload,
                class: DrafterErrorClass::InvalidPayload,
                delivery: DeliveryCertainty::NotAttempted,
            })
        ));
        assert!(matches!(
            sink.update("must wait for corrected commit".to_owned()),
            Err(DraftPushError::ClosedForTransition)
        ));

        assert!(matches!(
            tokio::time::timeout(Duration::from_secs(2), drafter.flush()).await,
            Ok(Err(DraftFlushError::PreviewDisabled))
        ));
        assert_eq!(drafter.commit_segment("corrected".to_owned()).await.unwrap(), "corrected");
        assert_eq!(*commit_attempts.lock().unwrap(), 2);
        drafter.finish("final".to_owned()).await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn rejected_final_cleans_up_preview_before_returning_error() {
        let abort_calls = Arc::new(Mutex::new(0));
        let backend = ClassifiedBackend {
            previews: Arc::new(Mutex::new(Vec::new())),
            update_calls: 0,
            fail_updates_at: &[],
            final_attempts: Arc::new(Mutex::new(0)),
            retry_final_once: false,
            rejected_final: true,
            ambiguous_final: false,
            commit_attempts: Arc::new(Mutex::new(0)),
            retry_commit_once: false,
            invalid_commit_once: false,
            cleanup_retry_once: false,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::clone(&abort_calls),
            preview_message_id: Some(teloxide_core::types::MessageId(90)),
            expires_without_refresh: false,
        };
        let (drafter, _sink) = Drafter::snapshots(backend, NoopLimiter, DraftConfig::default())
            .expect("fake drafter should start");

        assert!(matches!(
            drafter.finish("final".to_owned()).await,
            Err(DraftFinishError::Backend {
                class: DrafterErrorClass::Permanent,
                delivery: DeliveryCertainty::Rejected,
                ..
            })
        ));
        assert_eq!(*abort_calls.lock().unwrap(), 1);
    }

    #[tokio::test(start_paused = true)]
    async fn ambiguous_final_is_not_retried() {
        let final_attempts = Arc::new(Mutex::new(0));
        let abort_calls = Arc::new(Mutex::new(0));
        let backend = ClassifiedBackend {
            previews: Arc::new(Mutex::new(Vec::new())),
            update_calls: 0,
            fail_updates_at: &[],
            final_attempts: Arc::clone(&final_attempts),
            retry_final_once: false,
            rejected_final: false,
            ambiguous_final: true,
            commit_attempts: Arc::new(Mutex::new(0)),
            retry_commit_once: false,
            invalid_commit_once: false,
            cleanup_retry_once: false,
            abort_cleanup_retry_once: false,
            abort_calls: Arc::clone(&abort_calls),
            preview_message_id: None,
            expires_without_refresh: false,
        };
        let (drafter, _sink) =
            Drafter::snapshots(backend, NoopLimiter, DraftConfig::default()).unwrap();
        let result = drafter.finish("final".to_owned()).await;

        assert!(matches!(
            result,
            Err(DraftFinishError::Backend {
                source: TestError::Ambiguous,
                class: DrafterErrorClass::Ambiguous,
                delivery: DeliveryCertainty::Unknown,
            })
        ));
        assert_eq!(*final_attempts.lock().unwrap(), 1);
        assert_eq!(*abort_calls.lock().unwrap(), 0);
    }

    struct PanickingObserver;

    impl DrafterObserver for PanickingObserver {
        fn record(&self, _event: DrafterEvent) {
            panic!("observer failure");
        }
    }

    #[tokio::test(start_paused = true)]
    async fn observer_panic_does_not_reach_synchronous_producer() {
        let observer: Arc<dyn DrafterObserver> = Arc::new(PanickingObserver);
        let (drafter, sink) = Drafter::snapshots_with_observer(
            FakeBackend::default(),
            NoopLimiter,
            DraftConfig::default(),
            observer,
        )
        .unwrap();

        assert!(sink.update("preview".to_owned()).is_ok());
        drafter.abort().await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn metrics_observer_records_scheduler_lifecycle() {
        let collector = Arc::new(super::super::DrafterMetricsCollector::default());
        let (drafter, sink) = Drafter::snapshots_with_observer(
            FakeBackend::default(),
            NoopLimiter,
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                ..DraftConfig::default()
            },
            Arc::clone(&collector) as Arc<dyn DrafterObserver>,
        )
        .unwrap();

        for index in 0..100 {
            sink.update(index.to_string()).unwrap();
        }
        tokio::time::advance(Duration::from_millis(2)).await;
        drafter.flush().await.unwrap();
        let _ = drafter.finish("final".to_owned()).await;

        let snapshot = collector.snapshot();
        assert_eq!(snapshot.received_updates, 100);
        assert_eq!(snapshot.sent_previews, 1);
        assert_eq!(snapshot.coalesced_updates, 99);
    }

    #[tokio::test(start_paused = true)]
    async fn lifecycle_events_have_unique_instance_ids() {
        let observer = RecordingObserver::default();
        let observer_ref = Arc::new(observer.clone());
        let (drafter_a, _sink_a) = Drafter::snapshots_with_observer(
            FakeBackend::default(),
            NoopLimiter,
            DraftConfig::default(),
            Arc::clone(&observer_ref) as Arc<dyn DrafterObserver>,
        )
        .unwrap();
        let (drafter_b, _sink_b) = Drafter::snapshots_with_observer(
            FakeBackend::default(),
            NoopLimiter,
            DraftConfig::default(),
            observer_ref,
        )
        .unwrap();

        let spawn_ids: Vec<_> = {
            let events = observer.events.lock().unwrap();
            events
                .iter()
                .filter(|event| event.kind == DrafterEventKind::Spawn)
                .map(|event| event.instance_id)
                .collect()
        };
        assert_eq!(spawn_ids.len(), 2);
        assert_ne!(spawn_ids[0], spawn_ids[1]);
        drafter_a.finish("a".to_owned()).await.unwrap();
        drafter_b.finish("b".to_owned()).await.unwrap();
    }

    #[tokio::test(start_paused = true)]
    async fn update_after_segment_commit_has_new_segment_id() {
        let observer = RecordingObserver::default();
        let observer_ref = Arc::new(observer.clone());
        let (mut drafter, sink) = Drafter::snapshots_with_observer(
            FakeBackend::default(),
            NoopLimiter,
            DraftConfig::default(),
            observer_ref,
        )
        .unwrap();

        drafter.commit_segment("segment".to_owned()).await.unwrap();
        sink.update("new segment".to_owned()).unwrap();

        let update_segment = {
            let events = observer.events.lock().unwrap();
            events
                .iter()
                .rev()
                .find(|event| event.kind == DrafterEventKind::Update)
                .expect("update event")
                .segment
        };
        assert_eq!(update_segment, 1);
        drafter.finish("final".to_owned()).await.unwrap();
    }
    struct GatedCommitBackend {
        previews: Arc<Mutex<Vec<String>>>,
        commit_started: Arc<Notify>,
        release_commit: Arc<Notify>,
        abort_calls: Arc<AtomicUsize>,
    }

    impl DrafterBackend for GatedCommitBackend {
        type Preview = String;
        type Final = String;
        type SegmentOutput = String;
        type Output = String;
        type Error = Infallible;

        fn capabilities(&self) -> DrafterCapabilities {
            DrafterCapabilities {
                mode: DrafterMode::EditInPlace,
                expires_without_refresh: false,
                supports_draft_thinking: false,
                supports_rich_preview: false,
            }
        }

        async fn update(&mut self, preview: String) -> Result<PreviewAck, Self::Error> {
            self.previews.lock().unwrap().push(preview);
            Ok(PreviewAck)
        }

        async fn commit_segment(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            self.commit_started.notify_one();
            self.release_commit.notified().await;
            Ok(final_payload.clone())
        }

        async fn finish(&mut self, final_payload: &String) -> Result<String, Self::Error> {
            Ok(final_payload.clone())
        }

        async fn abort(&mut self) -> Result<(), Self::Error> {
            self.abort_calls.fetch_add(1, Ordering::SeqCst);
            Ok(())
        }

        fn classify_error(
            &self,
            _operation: DrafterOperation,
            error: &Self::Error,
        ) -> DrafterErrorDisposition {
            match *error {}
        }
    }

    #[tokio::test(start_paused = true)]
    async fn stop_during_segment_commit_wins_over_reopen() {
        let previews = Arc::new(Mutex::new(Vec::new()));
        let commit_started = Arc::new(Notify::new());
        let release_commit = Arc::new(Notify::new());
        let abort_calls = Arc::new(AtomicUsize::new(0));
        let backend = GatedCommitBackend {
            previews: Arc::clone(&previews),
            commit_started: Arc::clone(&commit_started),
            release_commit: Arc::clone(&release_commit),
            abort_calls: Arc::clone(&abort_calls),
        };
        let observer = RecordingObserver::default();
        let (mut drafter, sink) = Drafter::snapshots_with_observer(
            backend,
            NoopLimiter,
            DraftConfig::default(),
            Arc::new(observer.clone()) as Arc<dyn DrafterObserver>,
        )
        .unwrap();
        sink.update("preview-1".to_owned()).unwrap();
        drafter.flush().await.unwrap();
        assert_eq!(&*previews.lock().unwrap(), &["preview-1"]);

        // Commit runs in the worker and blocks inside the backend.
        let handle = drafter.handle();
        let commit = tokio::spawn(async move { drafter.commit_segment("final".to_owned()).await });
        commit_started.notified().await;

        // Stop lands while the commit is in flight: it closes the
        // source and queues Abort behind the commit command.
        let mut stop = std::pin::pin!(handle.stop());
        assert!(futures::poll!(&mut stop).is_pending());
        assert!(matches!(sink.update("during-stop".to_owned()), Err(DraftPushError::Closed)));

        // The in-flight commit still completes successfully, but its
        // segment rotation must not resurrect the closed source.
        release_commit.notify_one();
        assert_eq!(commit.await.unwrap().unwrap(), "final");
        stop.await.unwrap();
        assert_eq!(abort_calls.load(Ordering::SeqCst), 1);

        // After stop, producers stay rejected and nothing late is delivered.
        assert!(matches!(sink.update("late".to_owned()), Err(DraftPushError::Closed)));
        assert_eq!(&*previews.lock().unwrap(), &["preview-1"]);

        assert!(matches!(handle.stop().await, Err(DraftAbortError::WorkerStopped)));

        // Emitted events: the in-flight commit is reported once, the
        // terminal abort runs exactly once, and nothing is delivered
        // after it.
        let kinds: Vec<DrafterEventKind> =
            observer.events.lock().unwrap().iter().map(|event| event.kind).collect();
        assert_eq!(
            kinds.iter().filter(|kind| **kind == DrafterEventKind::SegmentCommit).count(),
            1,
            "{kinds:?}"
        );
        assert_eq!(
            kinds.iter().filter(|kind| **kind == DrafterEventKind::Abort).count(),
            1,
            "{kinds:?}"
        );
        let abort_pos =
            kinds.iter().position(|kind| *kind == DrafterEventKind::Abort).expect("abort event");
        assert!(
            kinds[abort_pos..].iter().all(|kind| {
                *kind != DrafterEventKind::PreviewStart && *kind != DrafterEventKind::PreviewSuccess
            }),
            "no preview delivery after abort: {kinds:?}"
        );
    }

    #[tokio::test(start_paused = true)]
    async fn stop_during_segment_commit_wins_over_reopen_accumulator() {
        let previews = Arc::new(Mutex::new(Vec::new()));
        let commit_started = Arc::new(Notify::new());
        let release_commit = Arc::new(Notify::new());
        let abort_calls = Arc::new(AtomicUsize::new(0));
        let backend = GatedCommitBackend {
            previews: Arc::clone(&previews),
            commit_started: Arc::clone(&commit_started),
            release_commit: Arc::clone(&release_commit),
            abort_calls: Arc::clone(&abort_calls),
        };
        let observer = RecordingObserver::default();
        let (mut drafter, sink) = Drafter::accumulating_with_observer(
            TextAccumulator(String::new()),
            backend,
            NoopLimiter,
            DraftConfig {
                coalesce_window: Duration::from_millis(1),
                min_update_interval: Duration::from_millis(1),
                ..DraftConfig::default()
            },
            Arc::new(observer.clone()) as Arc<dyn DrafterObserver>,
        )
        .unwrap();
        sink.push("preview-1".to_owned()).unwrap();
        drafter.flush().await.unwrap();
        assert_eq!(&*previews.lock().unwrap(), &["preview-1"]);

        // Commit runs in the worker and blocks inside the backend.
        let handle = drafter.handle();
        let commit = tokio::spawn(async move { drafter.commit_segment("final".to_owned()).await });
        commit_started.notified().await;

        // Stop lands while the commit is in flight: closes the
        // accumulator source, queues Abort behind the commit.
        let mut stop = std::pin::pin!(handle.stop());
        assert!(futures::poll!(&mut stop).is_pending());
        assert!(matches!(sink.push("during-stop".to_owned()), Err(DraftPushError::Closed)));

        // The in-flight commit still completes, but its segment
        // rotation must not resurrect the closed accumulator source
        // (and must not reset the user accumulator from Closed).
        release_commit.notify_one();
        assert_eq!(commit.await.unwrap().unwrap(), "final");
        stop.await.unwrap();
        assert_eq!(abort_calls.load(Ordering::SeqCst), 1, "cleanup runs exactly once");

        assert!(matches!(sink.push("late".to_owned()), Err(DraftPushError::Closed)));
        assert_eq!(&*previews.lock().unwrap(), &["preview-1"]);
        assert!(matches!(handle.stop().await, Err(DraftAbortError::WorkerStopped)));

        let kinds: Vec<DrafterEventKind> =
            observer.events.lock().unwrap().iter().map(|event| event.kind).collect();
        assert_eq!(
            kinds.iter().filter(|kind| **kind == DrafterEventKind::SegmentCommit).count(),
            1,
            "{kinds:?}"
        );
        assert_eq!(
            kinds.iter().filter(|kind| **kind == DrafterEventKind::Abort).count(),
            1,
            "{kinds:?}"
        );
        let abort_pos =
            kinds.iter().position(|kind| *kind == DrafterEventKind::Abort).expect("abort event");
        assert!(
            kinds[abort_pos..].iter().all(|kind| {
                *kind != DrafterEventKind::PreviewStart && *kind != DrafterEventKind::PreviewSuccess
            }),
            "no preview delivery after abort: {kinds:?}"
        );
    }
}
