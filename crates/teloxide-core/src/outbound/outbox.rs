//! Durable, application-defined outbox runtime for outbound work.
//!
//! The outbox stores opaque application payloads and frozen scheduler metadata;
//! it deliberately does not attempt to serialize arbitrary
//! [`crate::outbound::Outbound`] requests or multipart bodies. An application
//! supplies an [`OutboxExecutor`] that knows how to decode the payload and
//! perform the side effect.
//!
//! Delivery is **at least once**. A process crash after the remote API accepts
//! a request but before [`OutboxStore::complete`] commits can cause a replay.
//! The idempotency key is exposed to the executor so applications can make the
//! remote operation idempotent where the target API supports it.

use std::{
    collections::{BTreeSet, HashMap},
    error::Error,
    fmt,
    future::Future,
    num::{NonZeroU32, NonZeroUsize},
    pin::Pin,
    sync::{Arc, Mutex},
    time::{Duration, SystemTime},
};

use futures::{
    future::BoxFuture,
    stream::{FuturesUnordered, StreamExt},
};

use super::{
    OutboundAcquireError, OutboundCompletion, OutboundCorrelationId, OutboundLane,
    OutboundMetadata, OutboundQueue, OutboundScope,
};

// Production lease time is wall-clock time, not the monotonic timer clock.
// A scoped test can advance both clocks together under a paused Tokio runtime.
#[cfg(test)]
std::thread_local! {
    static PAUSED_OUTBOX_WALL_CLOCK: std::cell::Cell<Option<(SystemTime, tokio::time::Instant)>> =
        const { std::cell::Cell::new(None) };
}

// Scoped to the worker future under test; another worker or test cannot
// contribute an observation. Compiled out of production builds.
#[cfg(test)]
tokio::task_local! {
    static EXECUTOR_GATE_OBSERVER: Box<dyn Fn(bool) + Send + Sync>;
}

fn outbox_wall_now() -> SystemTime {
    #[cfg(test)]
    if let Some((wall, timer)) = PAUSED_OUTBOX_WALL_CLOCK.with(|clock| clock.get()) {
        return wall + timer.elapsed();
    }
    SystemTime::now()
}

/// Stable identity of an outbox record.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct OutboxId(u64);

impl OutboxId {
    pub const fn new(value: u64) -> Self {
        Self(value)
    }

    pub const fn get(self) -> u64 {
        self.0
    }
}

/// Identity of a worker lease owner.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct OutboxWorkerId(u64);

impl OutboxWorkerId {
    pub const fn new(value: u64) -> Self {
        Self(value)
    }

    pub const fn get(self) -> u64 {
        self.0
    }
}

/// Fencing token and liveness snapshot for a claimed record.
///
/// `worker` + `token` are the immutable fencing identity. `until` is mutable
/// lease metadata: a heartbeat may replace it while an already-created store
/// operation is still in flight. Stores must therefore compare the worker and
/// token for fencing, then check the CURRENT lease expiry independently; they
/// must not compare the whole struct for equality.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct OutboxLease {
    pub worker: OutboxWorkerId,
    pub token: u64,
    pub until: SystemTime,
}

impl OutboxLease {
    fn has_same_fence(self, other: Self) -> bool {
        self.worker == other.worker && self.token == other.token
    }
}

/// Safe, bounded failure categories persisted by an outbox store.
///
/// The runtime intentionally persists categories rather than arbitrary
/// provider error text, which may contain response bodies or other sensitive
/// data.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OutboxFailureKind {
    RetryAfter,
    Transient,
    Permanent,
    SchedulerUnavailable,
    Exhausted,
}

/// Terminal or retryable failure information safe to persist.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OutboxFailure {
    pub kind: OutboxFailureKind,
}

impl OutboxFailure {
    pub const fn new(kind: OutboxFailureKind) -> Self {
        Self { kind }
    }
}

/// Current durable state of an outbox record.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OutboxStatus {
    Pending,
    Claimed,
    Completed,
    Failed(OutboxFailureKind),
}

/// Application payload and immutable scheduling metadata submitted to a
/// durable store.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NewOutboxRequest {
    pub idempotency_key: String,
    pub payload: Vec<u8>,
    pub payload_version: u32,
    pub metadata: OutboundMetadata,
    pub available_at: SystemTime,
    pub max_attempts: NonZeroU32,
}

impl NewOutboxRequest {
    /// Creates a request available immediately with payload version `1` and
    /// five attempts. Applications should use a stable, domain-specific key.
    pub fn new(
        idempotency_key: impl Into<String>,
        payload: Vec<u8>,
        metadata: OutboundMetadata,
    ) -> Self {
        Self {
            idempotency_key: idempotency_key.into(),
            payload,
            payload_version: 1,
            metadata,
            available_at: outbox_wall_now(),
            max_attempts: NonZeroU32::new(5).expect("five is non-zero"),
        }
    }

    pub fn with_payload_version(mut self, payload_version: u32) -> Self {
        self.payload_version = payload_version;
        self
    }

    pub fn with_available_at(mut self, available_at: SystemTime) -> Self {
        self.available_at = available_at;
        self
    }

    pub fn with_max_attempts(mut self, max_attempts: NonZeroU32) -> Self {
        self.max_attempts = max_attempts;
        self
    }
}

/// Result of durable enqueue and idempotency deduplication.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OutboxEnqueueResult {
    Inserted(OutboxId),
    Existing(OutboxId),
}

/// A record claimed by a worker and fenced by [`ClaimedOutboxRequest::lease`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimedOutboxRequest {
    pub id: OutboxId,
    pub idempotency_key: String,
    pub payload: Vec<u8>,
    pub payload_version: u32,
    pub metadata: OutboundMetadata,
    pub available_at: SystemTime,
    /// Number of delivery attempts that have actually started.
    pub attempt: u32,
    /// Observed lease claims, capped at `u32::MAX` (which means that many or
    /// more).
    pub claim_count: u32,
    pub max_attempts: NonZeroU32,
    pub lease: OutboxLease,
}

/// A safe point-in-time view useful for metrics, diagnostics and tests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutboxSnapshot {
    pub id: OutboxId,
    pub idempotency_key: String,
    pub status: OutboxStatus,
    /// Number of delivery attempts that have actually started.
    pub attempt: u32,
    /// Observed lease claims, capped at `u32::MAX` (which means that many or
    /// more).
    pub claim_count: u32,
    pub max_attempts: NonZeroU32,
    pub available_at: SystemTime,
    pub payload_version: u32,
    pub metadata: OutboundMetadata,
    pub lease: Option<OutboxLease>,
    pub last_failure: Option<OutboxFailureKind>,
}

/// A store mutation used after a failed execution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OutboxRetry {
    pub available_at: SystemTime,
    pub failure: OutboxFailure,
}

/// Result of atomically starting a delivery attempt under a valid lease.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OutboxAttemptStart {
    Started { attempt: u32 },
    Exhausted,
}

/// Store abstraction for durable outbox records.
///
/// Implementations should make lease-token checks atomic with their status
/// mutation and check expiry against a consistent authoritative wall-clock
/// domain. The `now` supplied to `claim_due` and the absolute `until` values
/// must use that domain. Persisted wall-clock deadlines are not monotonic
/// elapsed-time guarantees across clock adjustments. A PostgreSQL
/// implementation can map `claim_due` to `FOR UPDATE SKIP LOCKED` and
/// the lease-aware mutations to a token/owner predicate.
pub trait OutboxStore: Send + Sync + 'static {
    type Error: Error + Send + Sync + 'static;

    fn enqueue(
        &self,
        request: NewOutboxRequest,
    ) -> BoxFuture<'_, Result<OutboxEnqueueResult, Self::Error>>;

    /// Claims due records, leasing them until `now + lease_for`.
    ///
    /// `lease_for` must be positive and `now + lease_for` must be
    /// representable. Implementations must reject other values with an
    /// error *before* mutating any record, never by silently expiring
    /// the lease at `now`.
    fn claim_due(
        &self,
        worker: OutboxWorkerId,
        now: SystemTime,
        lease_for: Duration,
        limit: NonZeroUsize,
    ) -> BoxFuture<'_, Result<Vec<ClaimedOutboxRequest>, Self::Error>>;

    /// Extends a still-valid lease. The owner and fencing token stay stable.
    /// If `until` is at or before the current stored expiry, return the
    /// current lease unchanged. An expired current lease cannot be renewed.
    /// Implementations must fence by `worker` + `token`, not by equality of
    /// the complete lease snapshot.
    fn renew_lease(
        &self,
        id: OutboxId,
        lease: OutboxLease,
        until: SystemTime,
    ) -> BoxFuture<'_, Result<OutboxLease, Self::Error>>;

    /// Increments the delivery-attempt counter immediately before the
    /// executor is called. Claim retries never increment this counter. The
    /// lease's expiry is checked from the store's current state, while its
    /// worker/token pair is used as the fencing identity.
    fn begin_attempt(
        &self,
        id: OutboxId,
        lease: OutboxLease,
    ) -> BoxFuture<'_, Result<OutboxAttemptStart, Self::Error>>;

    fn complete(
        &self,
        id: OutboxId,
        lease: OutboxLease,
        completed_at: SystemTime,
    ) -> BoxFuture<'_, Result<(), Self::Error>>;

    fn reschedule(
        &self,
        id: OutboxId,
        lease: OutboxLease,
        retry: OutboxRetry,
    ) -> BoxFuture<'_, Result<(), Self::Error>>;

    fn fail(
        &self,
        id: OutboxId,
        lease: OutboxLease,
        failure: OutboxFailure,
    ) -> BoxFuture<'_, Result<(), Self::Error>>;
}

/// Error returned by an application-defined executor.
///
/// The executor converts provider-specific errors to these safe categories;
/// raw provider errors are not persisted by the runtime.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OutboxExecutionError {
    RetryAfter { scope: OutboundScope, duration: Duration },
    Transient,
    Permanent,
}

/// Performs the application-specific side effect for one durable record.
pub trait OutboxExecutor: Send + Sync + 'static {
    fn execute(
        &self,
        request: ClaimedOutboxRequest,
    ) -> BoxFuture<'_, Result<(), OutboxExecutionError>>;
}

/// Runtime policy for a bounded outbox worker.
#[derive(Clone, Debug)]
pub struct OutboxWorkerSettings {
    pub worker: OutboxWorkerId,
    pub max_in_flight: NonZeroUsize,
    /// Positive lease length for claimed records. Its expiry must be
    /// representable as a `SystemTime`, and the heartbeat must have a
    /// representable monotonic timer deadline. `run_once` validates both
    /// before claiming anything (#329). The initial timer uses the same
    /// renewal period as resets, without Tokio's far-future relative sleep cap.
    pub lease_for: Duration,
    pub poll_interval: Duration,
    /// Delay after a retryable scheduler acquisition failure, before a
    /// delivery attempt starts. It does not consume `max_attempts`.
    /// Persistent scheduler unavailability can keep a record pending;
    /// this setting is a delay, not a deadline or total retry budget.
    pub scheduler_retry_delay: Duration,
    pub transient_backoff_base: Duration,
    pub transient_backoff_max: Duration,
    /// Optional runtime ordering lane. The lane is not persisted; it is a
    /// worker-local execution policy layered over durable metadata.
    /// A lane owned by another queue disables claims (see
    /// [`OutboundOutbox::run_once`]).
    pub lane: Option<OutboundLane>,
}

impl Default for OutboxWorkerSettings {
    fn default() -> Self {
        Self {
            worker: OutboxWorkerId::new(1),
            max_in_flight: NonZeroUsize::new(8).expect("eight is non-zero"),
            lease_for: Duration::from_secs(60),
            poll_interval: Duration::from_secs(1),
            scheduler_retry_delay: Duration::from_secs(1),
            transient_backoff_base: Duration::from_secs(1),
            transient_backoff_max: Duration::from_secs(60),
            lane: None,
        }
    }
}

/// Error returned by the worker. Store errors are passed through unchanged;
/// queue admission failures are rescheduled and therefore do not make the
/// worker lose the durable record.
///
/// Exhaustive matches must handle [`Self::InvalidRetryDelay`].
///
/// ```compile_fail,E0004
/// use teloxide_core::outbound::OutboxWorkerError;
/// fn is_timing_error<E>(error: &OutboxWorkerError<E>) -> bool {
///     match error {
///         OutboxWorkerError::Store(_) => false,
///         OutboxWorkerError::InvalidLeaseDuration => true,
///     }
/// }
/// ```
///
/// ```
/// use teloxide_core::outbound::OutboxWorkerError;
/// fn is_timing_error<E>(error: &OutboxWorkerError<E>) -> bool {
///     match error {
///         OutboxWorkerError::Store(_) => false,
///         OutboxWorkerError::InvalidLeaseDuration | OutboxWorkerError::InvalidRetryDelay => true,
///     }
/// }
/// assert!(is_timing_error(&OutboxWorkerError::<()>::InvalidRetryDelay));
/// ```
#[derive(Debug)]
pub enum OutboxWorkerError<E> {
    Store(E),
    /// `lease_for` is zero, or its wall-clock expiry or monotonic
    /// heartbeat deadline is not representable. Also returned when a
    /// renewal fails to acknowledge within one lease period,
    /// a delayed lease reply no longer permits execution, or a backend
    /// acknowledgement violates its fencing identity contract.
    InvalidLeaseDuration,
    /// A retry delay (scheduler retry delay, transient backoff cap, or
    /// an executor `RetryAfter`) is not representable as a
    /// `SystemTime`; it is never silently shortened to "now".
    InvalidRetryDelay,
}

impl<E: fmt::Display> fmt::Display for OutboxWorkerError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Store(error) => write!(f, "outbox store operation failed: {error}"),
            Self::InvalidLeaseDuration => f.write_str(
                "outbox lease_for must be positive with a representable expiry; lease \
                 acknowledgements must be valid and timely",
            ),
            Self::InvalidRetryDelay => {
                f.write_str("outbox retry delay is not representable as a SystemTime")
            }
        }
    }
}

impl<E: Error + 'static> Error for OutboxWorkerError<E> {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Store(error) => Some(error),
            Self::InvalidLeaseDuration | Self::InvalidRetryDelay => None,
        }
    }
}

#[path = "outbox_heartbeat_policy.rs"]
mod heartbeat_policy;

fn heartbeat_period(lease_for: Duration) -> Duration {
    // Preserve the scheduling floor without extending a short lease.
    // The timer is not a real-time guarantee; the store enforces fencing.
    (lease_for / 3).max(Duration::from_millis(1)).min((lease_for / 2).max(Duration::from_nanos(1)))
}

fn heartbeat_deadline(now: tokio::time::Instant, period: Duration) -> Option<tokio::time::Instant> {
    let candidate = now.checked_add(period);
    // Tokio rounds the deadline up to the nearest millisecond internally.
    let rounding_fits = candidate
        .is_some_and(|deadline| deadline.checked_add(Duration::from_nanos(999_999)).is_some());
    heartbeat_policy::admit_timer_deadline(candidate, rounding_fits)
}

// Project an acknowledged wall expiry without allowing a later monotonic
// sample to lengthen the projection. The request origin independently
// bounds this acknowledged interval, even if the wall clock rolls back.
fn terminal_observation_deadline(
    lease: OutboxLease,
    lease_started_at: tokio::time::Instant,
    lease_for: Duration,
) -> Option<tokio::time::Instant> {
    let local = heartbeat_deadline(lease_started_at, lease_for)?;
    let sampled_at = tokio::time::Instant::now();
    let remaining = lease.until.duration_since(outbox_wall_now()).ok()?;
    // Avoid adding an unnecessarily large wall-clock remainder.
    if remaining >= local.saturating_duration_since(sampled_at) {
        Some(local)
    } else {
        heartbeat_deadline(sampled_at, remaining)
    }
}

/// Drives one operation while renewing its lease at a bounded interval.
struct LeaseHeartbeat<S: OutboxStore> {
    store: Arc<S>,
    id: OutboxId,
    lease: OutboxLease,
    lease_for: Duration,
    // Conservative local elapsed-time bound, anchored before the claim or
    // renewal request, not when a possibly delayed ACK is received.
    lease_started_at: tokio::time::Instant,
    // Frozen at acknowledgment; subsequent samples may only tighten it.
    terminal_deadline: Option<tokio::time::Instant>,
    renew_period: Duration,
    timer: Pin<Box<tokio::time::Sleep>>,
}

impl<S: OutboxStore> LeaseHeartbeat<S> {
    fn new(
        store: Arc<S>,
        id: OutboxId,
        lease: OutboxLease,
        lease_for: Duration,
        lease_started_at: tokio::time::Instant,
    ) -> Result<Self, OutboxWorkerError<S::Error>> {
        let renew_period = heartbeat_period(lease_for);
        let deadline = heartbeat_deadline(lease_started_at, renew_period)
            .ok_or(OutboxWorkerError::InvalidLeaseDuration)?;
        Ok(Self {
            store,
            id,
            lease,
            lease_for,
            lease_started_at,
            terminal_deadline: terminal_observation_deadline(lease, lease_started_at, lease_for),
            renew_period,
            timer: Box::pin(tokio::time::sleep_until(deadline)),
        })
    }

    fn lease(&self) -> OutboxLease {
        self.lease
    }

    fn before_local_deadline(&self) -> bool {
        self.lease_started_at.elapsed() < self.lease_for
    }

    async fn renew(&mut self) -> Result<(), OutboxWorkerError<S::Error>> {
        // Capture the elapsed-time origin before sampling the wall clock or
        // making the store request. A delayed ACK must not reset that origin.
        let lease_started_at = tokio::time::Instant::now();
        // The store authoritatively checks whether its current lease can
        // be renewed. An unrepresentable expiry is a configuration error
        // surfaced before any store mutation (#329).
        let Some(until) = outbox_wall_now().checked_add(self.lease_for) else {
            return Err(OutboxWorkerError::InvalidLeaseDuration);
        };
        // Schedule the next heartbeat from the request origin, never from
        // its acknowledgement. A delayed reply consumes the lease budget.
        let deadline = heartbeat_deadline(lease_started_at, self.renew_period)
            .ok_or(OutboxWorkerError::InvalidLeaseDuration)?;
        // The same reply budget applies to periodic heartbeats and explicit
        // pre-execution revalidation. A pending store future must not pin a
        // pending operation or the whole batch indefinitely. A timeout does
        // not undo a possibly committed renewal, so do not adopt any lease.
        let reply_deadline = heartbeat_deadline(lease_started_at, self.lease_for)
            .ok_or(OutboxWorkerError::InvalidLeaseDuration)?;
        let renewed = tokio::time::timeout_at(
            reply_deadline,
            self.store.renew_lease(self.id, self.lease, until),
        )
        .await
        .map_err(|_| OutboxWorkerError::InvalidLeaseDuration)?
        .map_err(OutboxWorkerError::Store)?;
        // Timeout can poll the inner future first when both are ready.
        // The reply acknowledges a previous mutation, not present ownership.
        // Recheck the same fence and both deadlines before adopting it on
        // *every* path (including periodic heartbeat, while execution waits).
        // A same-fence store acknowledgement must not shorten the raw
        // expiry; this is separate from the conservative local horizon.
        if renewed.until < self.lease.until
            || !heartbeat_policy::admit_executor_lease(
                self.lease.has_same_fence(renewed),
                renewed.until > outbox_wall_now(),
                tokio::time::Instant::now() < reply_deadline,
            )
        {
            return Err(OutboxWorkerError::InvalidLeaseDuration);
        }
        self.lease = renewed;
        self.lease_started_at = lease_started_at;
        self.terminal_deadline =
            terminal_observation_deadline(renewed, lease_started_at, self.lease_for);
        self.timer.as_mut().reset(deadline);
        Ok(())
    }

    async fn drive<F, T>(&mut self, future: F) -> Result<T, OutboxWorkerError<S::Error>>
    where
        F: Future<Output = T>,
    {
        self.drive_with_executor_gate(future, false).await
    }

    async fn drive_executor<F, T>(&mut self, future: F) -> Result<T, OutboxWorkerError<S::Error>>
    where
        F: Future<Output = T>,
    {
        self.drive_with_executor_gate(future, true).await
    }

    async fn drive_with_executor_gate<F, T>(
        &mut self,
        future: F,
        gate_executor: bool,
    ) -> Result<T, OutboxWorkerError<S::Error>>
    where
        F: Future<Output = T>,
    {
        tokio::pin!(future);
        loop {
            // Capture the last acknowledged lease, not a pending renewal.
            // Once this polling interval observes expiry, only successful
            // renewal may open another interval (even if wall time rolls back).
            let lease = self.lease;
            let lease_started_at = self.lease_started_at;
            let lease_for = self.lease_for;
            let mut can_poll = true;
            let operation = std::future::poll_fn(|cx| {
                if gate_executor {
                    can_poll = heartbeat_policy::retain_executor_poll_permission(
                        can_poll,
                        lease.until > outbox_wall_now(),
                        lease_started_at.elapsed() < lease_for,
                    );
                    #[cfg(test)]
                    let _ = EXECUTOR_GATE_OBSERVER.try_with(|observe| observe(can_poll));
                    if !can_poll {
                        // Renewal's timer/request registers the wakeup. Do
                        // not drop or re-create the original executor future.
                        return std::task::Poll::Pending;
                    }
                }
                future.as_mut().poll(cx)
            });
            // Fenced store operations may hold the connection renewal
            // needs. Keep polling them throughout; executor polls alone
            // require a locally live, acknowledged lease.
            tokio::select! {
                biased;
                result = operation => return Ok(result),
                renewed = async {
                    self.timer.as_mut().await;
                    self.renew().await
                } => renewed?,
            }
        }
    }

    async fn finish(
        &mut self,
        mutation: impl Future<Output = Result<(), S::Error>>,
    ) -> Result<(), OutboxWorkerError<S::Error>> {
        tokio::pin!(mutation);
        match self.drive(&mut mutation).await {
            Ok(reply) => reply.map_err(OutboxWorkerError::Store),
            Err(
                error @ (OutboxWorkerError::Store(_) | OutboxWorkerError::InvalidLeaseDuration),
            ) => {
                // Commit may already have retired the lease. Observe only
                // this same issued, fenced write, never issue it again.
                // Invalid renewal replies never replace the acknowledged
                // lease or authorize any later request.
                let Some(mut deadline) = self
                    .terminal_deadline
                    .zip(terminal_observation_deadline(
                        self.lease,
                        self.lease_started_at,
                        self.lease_for,
                    ))
                    .map(|(acknowledged, current)| acknowledged.min(current))
                else {
                    return Err(error);
                };
                let timer = tokio::time::sleep_until(deadline);
                tokio::pin!(timer);
                // Each clock sample may tighten, but never reopen, this
                // terminal observation interval. Observe after Pending too:
                // a poll can consume time or observe an earlier wall bound.
                let sample = |deadline: &mut tokio::time::Instant| {
                    let Some(current) = terminal_observation_deadline(
                        self.lease,
                        self.lease_started_at,
                        self.lease_for,
                    ) else {
                        return false;
                    };
                    *deadline = (*deadline).min(current);
                    tokio::time::Instant::now() <= *deadline
                };
                let reply = std::future::poll_fn(|cx| {
                    if !sample(&mut deadline) {
                        return std::task::Poll::Ready(None);
                    }
                    let result = mutation.as_mut().poll(cx);
                    if !sample(&mut deadline) {
                        return std::task::Poll::Ready(None);
                    }
                    match result {
                        std::task::Poll::Ready(reply) => std::task::Poll::Ready(Some(reply)),
                        std::task::Poll::Pending => {
                            // Poll the mutation first at exact equality,
                            // but arm the timer at the tightened bound,
                            // even if the mutation never wakes us again.
                            if deadline < timer.deadline() {
                                timer.as_mut().reset(deadline);
                            }
                            timer.as_mut().poll(cx).map(|()| None)
                        }
                    }
                })
                .await
                .map(|reply| reply.map_err(OutboxWorkerError::Store));
                heartbeat_policy::terminal_outcome(reply, Err(error))
            }
            Err(error) => Err(error),
        }
    }
}

/// Bounded durable outbox runtime.
///
/// `run_once` claims at most `max_in_flight` records and drives their futures
/// without spawning one task per record. `run_until` repeatedly polls the
/// store and can be stopped by any caller-owned future.
pub struct OutboundOutbox<S, E> {
    store: Arc<S>,
    executor: Arc<E>,
    queue: OutboundQueue,
    settings: OutboxWorkerSettings,
}

impl<S, E> OutboundOutbox<S, E>
where
    S: OutboxStore,
    E: OutboxExecutor,
{
    pub fn new(
        store: S,
        executor: E,
        queue: OutboundQueue,
        settings: OutboxWorkerSettings,
    ) -> Self {
        if settings.lane.as_ref().is_some_and(|lane| !lane.belongs_to(&queue)) {
            log::error!(
                "outbox claims disabled: ordering lane belongs to a different outbound queue"
            );
        }
        Self { store: Arc::new(store), executor: Arc::new(executor), queue, settings }
    }

    pub fn store(&self) -> &S {
        self.store.as_ref()
    }

    pub fn settings(&self) -> &OutboxWorkerSettings {
        &self.settings
    }

    pub async fn enqueue(
        &self,
        request: NewOutboxRequest,
    ) -> Result<OutboxEnqueueResult, OutboxWorkerError<S::Error>> {
        self.store.enqueue(request).await.map_err(OutboxWorkerError::Store)
    }

    /// Validates the timing domain before any record is claimed, so a
    /// rejected policy leaves durable state untouched (#329): the lease
    /// must be positive with a representable expiry, and the retry
    /// delays derived from settings must be representable. Zero retry
    /// delays remain supported (immediate retry).
    fn validate_timing(&self) -> Result<(), OutboxWorkerError<S::Error>> {
        let now = outbox_wall_now();
        let lease = self.settings.lease_for;
        if lease.is_zero()
            || now.checked_add(lease).is_none()
            || heartbeat_deadline(tokio::time::Instant::now(), heartbeat_period(lease)).is_none()
        {
            return Err(OutboxWorkerError::InvalidLeaseDuration);
        }
        if now.checked_add(self.settings.scheduler_retry_delay).is_none()
            || now.checked_add(self.settings.transient_backoff_max).is_none()
        {
            return Err(OutboxWorkerError::InvalidRetryDelay);
        }
        Ok(())
    }

    /// Claims and processes one bounded batch. The returned count includes
    /// records whose execution was rescheduled or terminally failed.
    /// A foreign ordering lane disables claims and returns zero. The
    /// configuration error is logged once at construction. No attempts
    /// or leases are consumed by a misconfigured worker.
    pub async fn run_once(&self) -> Result<usize, OutboxWorkerError<S::Error>> {
        self.validate_timing()?;
        if self.settings.lane.as_ref().is_some_and(|lane| !lane.belongs_to(&self.queue)) {
            return Ok(0);
        }
        let lease_started_at = tokio::time::Instant::now();
        let claimed = self
            .store
            .claim_due(
                self.settings.worker,
                outbox_wall_now(),
                self.settings.lease_for,
                self.settings.max_in_flight,
            )
            .await
            .map_err(OutboxWorkerError::Store)?;
        if claimed.is_empty() {
            return Ok(0);
        }

        let mut jobs = FuturesUnordered::new();
        for request in claimed {
            jobs.push(self.execute_claimed(request, lease_started_at));
        }
        let mut processed = 0;
        let mut first_error = None;
        while let Some(result) = jobs.next().await {
            processed += 1;
            if let Err(error) = result {
                if first_error.is_none() {
                    first_error = Some(error);
                }
            }
        }
        if let Some(error) = first_error {
            Err(error)
        } else {
            Ok(processed)
        }
    }

    /// Runs until `shutdown` resolves. Shutdown stops new claims but lets
    /// the currently running batch finish, including its lease-protected
    /// executor and durable terminal transitions.
    pub async fn run_until<F>(self, shutdown: F) -> Result<(), OutboxWorkerError<S::Error>>
    where
        F: Future<Output = ()> + Send,
    {
        let mut shutdown = Box::pin(shutdown);
        let mut first_poll = true;
        loop {
            if first_poll {
                first_poll = false;
                tokio::select! {
                    biased;
                    _ = &mut shutdown => return Ok(()),
                    _ = tokio::task::yield_now() => {}
                }
            } else {
                tokio::select! {
                    biased;
                    _ = &mut shutdown => return Ok(()),
                    _ = tokio::time::sleep(self.settings.poll_interval) => {}
                }
            }
            self.run_once().await?;
        }
    }

    async fn execute_claimed(
        &self,
        mut request: ClaimedOutboxRequest,
        lease_started_at: tokio::time::Instant,
    ) -> Result<(), OutboxWorkerError<S::Error>> {
        // The claim contract assigns this worker. Do not schedule work
        // or invoke a durable transition under a foreign owner.
        if request.lease.worker != self.settings.worker {
            return Err(OutboxWorkerError::InvalidLeaseDuration);
        }
        let id = request.id;
        let attempt_before_start = request.attempt;
        let max_attempts = request.max_attempts.get();
        let store = self.store.clone();
        let executor = self.executor.clone();
        let mut heartbeat = LeaseHeartbeat::new(
            store.clone(),
            id,
            request.lease,
            self.settings.lease_for,
            lease_started_at,
        )?;
        let correlation_id = OutboundCorrelationId::new(id.get());

        let acquire = match &self.settings.lane {
            Some(lane) => {
                lane.acquire_unstarted_with_correlation(request.metadata.clone(), correlation_id)
            }
            None => self
                .queue
                .handle()
                .acquire_unstarted_with_correlation(request.metadata.clone(), correlation_id),
        };
        let acquire = heartbeat.drive(acquire).await?;
        let mut permit = match acquire {
            Ok(permit) => permit,
            Err(
                OutboundAcquireError::QueueFull
                | OutboundAcquireError::Closed
                | OutboundAcquireError::IdentityExhausted
                | OutboundAcquireError::ForeignLane,
            ) => {
                return self
                    .retry_or_fail(
                        &mut heartbeat,
                        id,
                        attempt_before_start,
                        max_attempts,
                        OutboxFailure::new(OutboxFailureKind::SchedulerUnavailable),
                        self.settings.scheduler_retry_delay,
                    )
                    .await;
            }
            Err(
                OutboundAcquireError::WeightExceedsWindow { .. }
                | OutboundAcquireError::IncompatibleCoalesceMetadata,
            ) => {
                let lease = heartbeat.lease();
                return heartbeat
                    .finish(store.fail(id, lease, OutboxFailure::new(OutboxFailureKind::Permanent)))
                    .await;
            }
            Err(OutboundAcquireError::Superseded) => {
                return self
                    .retry_or_fail(
                        &mut heartbeat,
                        id,
                        attempt_before_start,
                        max_attempts,
                        OutboxFailure::new(OutboxFailureKind::SchedulerUnavailable),
                        self.settings.scheduler_retry_delay,
                    )
                    .await;
            }
        };

        let begin = heartbeat
            .drive(store.begin_attempt(id, heartbeat.lease()))
            .await?
            .map_err(OutboxWorkerError::Store)?;
        let attempt = match begin {
            OutboxAttemptStart::Started { attempt } => attempt,
            OutboxAttemptStart::Exhausted => {
                heartbeat.drive(permit.complete_and_await(OutboundCompletion::NoRequest)).await?;
                let lease = heartbeat.lease();
                return heartbeat
                    .finish(store.fail(id, lease, OutboxFailure::new(OutboxFailureKind::Exhausted)))
                    .await;
            }
        };

        // A slow begin may have won the race with a pending renewal.
        // Confirm ownership with the store before starting under a stale snapshot.
        if heartbeat.lease().until <= outbox_wall_now() || !heartbeat.before_local_deadline() {
            heartbeat.renew().await?;
        }
        // A successful renewal reply acknowledges a past mutation; the
        // reply itself may arrive after expiry and another worker's claim.
        // Recheck the acknowledged fence and both deadlines after the await,
        // with no further await before invocation. The unstarted permit
        // refunds the unused scheduler charge on refusal; a durable attempt counter
        // already incremented by begin_attempt cannot be rolled back.
        let lease = heartbeat.lease();
        if !heartbeat_policy::admit_executor_lease(
            lease.has_same_fence(request.lease),
            lease.until > outbox_wall_now(),
            heartbeat.before_local_deadline(),
        ) {
            return Err(OutboxWorkerError::InvalidLeaseDuration);
        }
        request.attempt = attempt;
        request.lease = lease;
        // This is intentionally immediately adjacent to executor invocation:
        // the scheduler's OrderedStart lane is released only at this boundary.
        permit.start();
        let execution = heartbeat.drive_executor(executor.execute(request)).await?;
        match execution {
            Ok(()) => {
                heartbeat.drive(permit.complete_and_await(OutboundCompletion::Success)).await?;
                let lease = heartbeat.lease();
                heartbeat.finish(store.complete(id, lease, outbox_wall_now())).await
            }
            Err(OutboxExecutionError::RetryAfter { scope, duration }) => {
                heartbeat
                    .drive(
                        permit
                            .complete_and_await(OutboundCompletion::RetryAfter { scope, duration }),
                    )
                    .await?;
                self.retry_or_fail(
                    &mut heartbeat,
                    id,
                    attempt,
                    max_attempts,
                    OutboxFailure::new(OutboxFailureKind::RetryAfter),
                    duration,
                )
                .await
            }
            Err(OutboxExecutionError::Transient) => {
                heartbeat.drive(permit.complete_and_await(OutboundCompletion::Failed)).await?;
                self.retry_or_fail(
                    &mut heartbeat,
                    id,
                    attempt,
                    max_attempts,
                    OutboxFailure::new(OutboxFailureKind::Transient),
                    self.transient_backoff(attempt),
                )
                .await
            }
            Err(OutboxExecutionError::Permanent) => {
                heartbeat.drive(permit.complete_and_await(OutboundCompletion::Failed)).await?;
                let lease = heartbeat.lease();
                heartbeat
                    .finish(store.fail(id, lease, OutboxFailure::new(OutboxFailureKind::Permanent)))
                    .await
            }
        }
    }

    async fn retry_or_fail(
        &self,
        heartbeat: &mut LeaseHeartbeat<S>,
        id: OutboxId,
        attempt: u32,
        max_attempts: u32,
        failure: OutboxFailure,
        delay: Duration,
    ) -> Result<(), OutboxWorkerError<S::Error>> {
        let lease = heartbeat.lease();
        if attempt >= max_attempts {
            return heartbeat
                .finish(self.store.fail(
                    id,
                    lease,
                    OutboxFailure::new(OutboxFailureKind::Exhausted),
                ))
                .await;
        }
        // An unrepresentable retry delay must not silently become an
        // immediate retry: reject it before the reschedule mutation.
        // The record stays claimed under its current lease and becomes
        // reclaimable at expiry (#329).
        let Some(available_at) = outbox_wall_now().checked_add(delay) else {
            return Err(OutboxWorkerError::InvalidRetryDelay);
        };
        heartbeat
            .finish(self.store.reschedule(id, lease, OutboxRetry { available_at, failure }))
            .await
    }

    fn transient_backoff(&self, attempt: u32) -> Duration {
        let mut delay = self.settings.transient_backoff_base;
        // Zero stays zero under doubling and would never reach a positive cap.
        if delay.is_zero() {
            return Duration::ZERO;
        }
        for _ in 1..attempt {
            delay = delay.checked_mul(2).unwrap_or(self.settings.transient_backoff_max);
            if delay >= self.settings.transient_backoff_max {
                return self.settings.transient_backoff_max;
            }
        }
        delay.min(self.settings.transient_backoff_max)
    }
}

/// In-memory store for deterministic tests, examples and small applications.
/// Production applications should implement [`OutboxStore`] against their
/// durable database.
#[derive(Clone, Default)]
pub struct InMemoryOutboxStore {
    inner: Arc<Mutex<InMemoryState>>,
}

#[derive(Default)]
struct InMemoryState {
    next_id: u64,
    next_lease_token: u64,
    records: HashMap<OutboxId, InMemoryRecord>,
    by_key: HashMap<String, OutboxId>,
    /// Ordered index of exactly the `Pending` records, keyed by
    /// `(available_at, id)` — the claim order. Keeps claim from
    /// scanning/sorting retained terminal history (#394).
    ready: BTreeSet<(SystemTime, OutboxId)>,
    /// Ordered index of exactly the `Claimed` records, keyed by
    /// `(lease.until, id)` for the expiry sweep in `claim_due`.
    expiring: BTreeSet<(SystemTime, OutboxId)>,
    clock: LeaseClock,
    fail_next_complete: bool,
    #[cfg(test)]
    delay_next_complete: Option<Duration>,
}

// Production still samples SystemTime only at the lease validity check.
// Tests may freeze that clock independently of the caller's claim_due input.
#[derive(Clone, Copy, Default)]
struct LeaseClock {
    #[cfg(test)]
    fixed: Option<SystemTime>,
}

impl LeaseClock {
    fn now(self) -> SystemTime {
        #[cfg(test)]
        if let Some(now) = self.fixed {
            return now;
        }
        outbox_wall_now()
    }
}

impl InMemoryState {
    /// Test-only invariant check: both indexes must mirror the record
    /// statuses exactly. Every status transition maintains them.
    #[cfg(test)]
    fn assert_index_consistent(&self) {
        let mut ready = BTreeSet::new();
        let mut expiring = BTreeSet::new();
        for (&id, record) in &self.records {
            match &record.status {
                InMemoryStatus::Pending => {
                    ready.insert((record.request.available_at, id));
                }
                InMemoryStatus::Claimed(lease) => {
                    expiring.insert((lease.until, id));
                }
                InMemoryStatus::Completed | InMemoryStatus::Failed(_) => {}
            }
        }
        assert_eq!(ready, self.ready, "ready index diverged from record statuses");
        assert_eq!(expiring, self.expiring, "expiring index diverged from record statuses");
    }
}

struct InMemoryRecord {
    request: NewOutboxRequest,
    attempt: u32,
    claim_count: u32,
    status: InMemoryStatus,
    last_failure: Option<OutboxFailureKind>,
}

enum InMemoryStatus {
    Pending,
    Claimed(OutboxLease),
    Completed,
    Failed(OutboxFailureKind),
}

/// Exhaustive matches must handle [`Self::InvalidLeaseDuration`].
///
/// ```compile_fail,E0004
/// use teloxide_core::outbound::InMemoryOutboxError;
/// fn label(error: &InMemoryOutboxError) -> &'static str {
///     match error {
///         InMemoryOutboxError::Conflict { .. } => "conflict",
///         InMemoryOutboxError::NotFound { .. } => "not found",
///         InMemoryOutboxError::LeaseMismatch { .. } => "lease mismatch",
///         InMemoryOutboxError::Poisoned => "poisoned",
///         InMemoryOutboxError::InjectedFailure => "injected failure",
///     }
/// }
/// ```
///
/// ```
/// use teloxide_core::outbound::InMemoryOutboxError;
/// fn label(error: &InMemoryOutboxError) -> &'static str {
///     match error {
///         InMemoryOutboxError::InvalidLeaseDuration => "invalid lease duration",
///         InMemoryOutboxError::Conflict { .. } => "conflict",
///         InMemoryOutboxError::NotFound { .. } => "not found",
///         InMemoryOutboxError::LeaseMismatch { .. } => "lease mismatch",
///         InMemoryOutboxError::Poisoned => "poisoned",
///         InMemoryOutboxError::InjectedFailure => "injected failure",
///     }
/// }
/// assert_eq!(label(&InMemoryOutboxError::InvalidLeaseDuration), "invalid lease duration");
/// ```
#[derive(Debug)]
pub enum InMemoryOutboxError {
    /// `lease_for` is zero or its expiry is not
    /// representable; raised before any record is mutated.
    InvalidLeaseDuration,
    Conflict {
        id: OutboxId,
    },
    NotFound {
        id: OutboxId,
    },
    LeaseMismatch {
        id: OutboxId,
    },
    Poisoned,
    InjectedFailure,
}

impl fmt::Display for InMemoryOutboxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidLeaseDuration => {
                f.write_str("outbox lease_for must be positive with a representable expiry")
            }
            Self::Conflict { id } => {
                write!(f, "idempotency key conflicts with outbox record {}", id.get())
            }
            Self::NotFound { id } => write!(f, "outbox record {} was not found", id.get()),
            Self::LeaseMismatch { id } => {
                write!(f, "outbox lease mismatch for record {}", id.get())
            }
            Self::Poisoned => f.write_str("in-memory outbox mutex is poisoned"),
            Self::InjectedFailure => f.write_str("injected in-memory outbox failure"),
        }
    }
}

impl Error for InMemoryOutboxError {}

impl InMemoryOutboxStore {
    pub fn new() -> Self {
        Self::default()
    }

    /// Makes the next `complete` fail, leaving the record claimed until its
    /// lease expires. This models a crash or database outage after the remote
    /// side effect succeeded and is useful for at-least-once tests.
    pub fn fail_next_complete(&self) -> Result<(), InMemoryOutboxError> {
        let mut state = self.inner.lock().map_err(|_| InMemoryOutboxError::Poisoned)?;
        state.fail_next_complete = true;
        Ok(())
    }

    #[cfg(test)]
    fn delay_next_complete(&self, delay: Duration) -> Result<(), InMemoryOutboxError> {
        let mut state = self.inner.lock().map_err(|_| InMemoryOutboxError::Poisoned)?;
        state.delay_next_complete = Some(delay);
        Ok(())
    }

    #[cfg(test)]
    fn take_complete_delay(&self) -> Result<Option<Duration>, InMemoryOutboxError> {
        let mut state = self.inner.lock().map_err(|_| InMemoryOutboxError::Poisoned)?;
        Ok(state.delay_next_complete.take())
    }

    pub fn get(&self, id: OutboxId) -> Result<Option<OutboxSnapshot>, InMemoryOutboxError> {
        let state = self.inner.lock().map_err(|_| InMemoryOutboxError::Poisoned)?;
        Ok(state.records.get(&id).map(|record| snapshot(id, record)))
    }

    pub fn pending_count(&self) -> Result<usize, InMemoryOutboxError> {
        let state = self.inner.lock().map_err(|_| InMemoryOutboxError::Poisoned)?;
        Ok(state
            .records
            .values()
            .filter(|record| matches!(record.status, InMemoryStatus::Pending))
            .count())
    }

    fn lock(&self) -> Result<std::sync::MutexGuard<'_, InMemoryState>, InMemoryOutboxError> {
        self.inner.lock().map_err(|_| InMemoryOutboxError::Poisoned)
    }
}

fn snapshot(id: OutboxId, record: &InMemoryRecord) -> OutboxSnapshot {
    let status = match &record.status {
        InMemoryStatus::Pending => OutboxStatus::Pending,
        InMemoryStatus::Claimed(_) => OutboxStatus::Claimed,
        InMemoryStatus::Completed => OutboxStatus::Completed,
        InMemoryStatus::Failed(kind) => OutboxStatus::Failed(*kind),
    };
    OutboxSnapshot {
        id,
        idempotency_key: record.request.idempotency_key.clone(),
        status,
        attempt: record.attempt,
        claim_count: record.claim_count,
        max_attempts: record.request.max_attempts,
        available_at: record.request.available_at,
        payload_version: record.request.payload_version,
        metadata: record.request.metadata.clone(),
        lease: match &record.status {
            InMemoryStatus::Claimed(lease) => Some(*lease),
            _ => None,
        },
        last_failure: record.last_failure,
    }
}

fn same_request(left: &NewOutboxRequest, right: &NewOutboxRequest) -> bool {
    left.payload == right.payload
        && left.payload_version == right.payload_version
        && left.metadata == right.metadata
        && left.max_attempts == right.max_attempts
}

fn lease_is_current(status: &InMemoryStatus, lease: OutboxLease, clock: LeaseClock) -> bool {
    matches!(
        status,
        InMemoryStatus::Claimed(current)
            if current.worker == lease.worker
                && current.token == lease.token
                && current.until > clock.now()
    )
}

impl OutboxStore for InMemoryOutboxStore {
    type Error = InMemoryOutboxError;

    fn enqueue(
        &self,
        request: NewOutboxRequest,
    ) -> BoxFuture<'_, Result<OutboxEnqueueResult, Self::Error>> {
        Box::pin(async move {
            let mut state = self.lock()?;
            if let Some(&id) = state.by_key.get(&request.idempotency_key) {
                let record = state.records.get(&id).expect("idempotency index is consistent");
                if same_request(&record.request, &request) {
                    return Ok(OutboxEnqueueResult::Existing(id));
                }
                return Err(InMemoryOutboxError::Conflict { id });
            }
            let id = OutboxId(state.next_id);
            state.next_id += 1;
            state.by_key.insert(request.idempotency_key.clone(), id);
            let available_at = request.available_at;
            state.records.insert(
                id,
                InMemoryRecord {
                    request,
                    attempt: 0,
                    claim_count: 0,
                    status: InMemoryStatus::Pending,
                    last_failure: None,
                },
            );
            state.ready.insert((available_at, id));
            Ok(OutboxEnqueueResult::Inserted(id))
        })
    }

    fn claim_due(
        &self,
        worker: OutboxWorkerId,
        now: SystemTime,
        lease_for: Duration,
        limit: NonZeroUsize,
    ) -> BoxFuture<'_, Result<Vec<ClaimedOutboxRequest>, Self::Error>> {
        Box::pin(async move {
            let mut state = self.lock()?;
            // Validate the timing domain before mutating any record
            // (including the expired-claim sweep below), and compute
            // the lease expiry once for the whole batch (#329).
            if lease_for.is_zero() {
                return Err(InMemoryOutboxError::InvalidLeaseDuration);
            }
            let lease_until =
                now.checked_add(lease_for).ok_or(InMemoryOutboxError::InvalidLeaseDuration)?;
            // Expire leases via the ordered expiry index instead of
            // scanning every retained record.
            while let Some(&(until, id)) = state.expiring.first() {
                if until > now {
                    break;
                }
                state.expiring.remove(&(until, id));
                let Some(record) = state.records.get_mut(&id) else { continue };
                if matches!(&record.status, InMemoryStatus::Claimed(lease) if lease.until <= now) {
                    record.status = InMemoryStatus::Pending;
                    let available_at = record.request.available_at;
                    state.ready.insert((available_at, id));
                }
            }

            let mut claimed = Vec::new();
            loop {
                if claimed.len() == limit.get() {
                    break;
                }
                let Some(&(available_at, id)) = state.ready.first() else { break };
                if available_at > now {
                    break;
                }
                state.ready.remove(&(available_at, id));
                state.next_lease_token += 1;
                let lease_token = state.next_lease_token;
                let record = state.records.get_mut(&id).expect("ready index id exists");
                if record.attempt >= record.request.max_attempts.get() {
                    record.status = InMemoryStatus::Failed(OutboxFailureKind::Exhausted);
                    continue;
                }
                record.claim_count = record.claim_count.saturating_add(1);
                let lease = OutboxLease { worker, token: lease_token, until: lease_until };
                record.status = InMemoryStatus::Claimed(lease);
                let request = ClaimedOutboxRequest {
                    id,
                    idempotency_key: record.request.idempotency_key.clone(),
                    payload: record.request.payload.clone(),
                    payload_version: record.request.payload_version,
                    metadata: record.request.metadata.clone(),
                    available_at: record.request.available_at,
                    attempt: record.attempt,
                    claim_count: record.claim_count,
                    max_attempts: record.request.max_attempts,
                    lease,
                };
                state.expiring.insert((lease_until, id));
                claimed.push(request);
            }
            Ok(claimed)
        })
    }

    fn renew_lease(
        &self,
        id: OutboxId,
        lease: OutboxLease,
        until: SystemTime,
    ) -> BoxFuture<'_, Result<OutboxLease, Self::Error>> {
        Box::pin(async move {
            let mut state = self.lock()?;
            let clock = state.clock;
            let current = {
                let record = state.records.get(&id).ok_or(InMemoryOutboxError::NotFound { id })?;
                if !lease_is_current(&record.status, lease, clock) {
                    return Err(InMemoryOutboxError::LeaseMismatch { id });
                }
                match &record.status {
                    InMemoryStatus::Claimed(current) => *current,
                    _ => unreachable!("current lease exists"),
                }
            };
            if until <= current.until {
                return Ok(current);
            }
            let renewed = OutboxLease { until, ..current };
            state.records.get_mut(&id).expect("record exists").status =
                InMemoryStatus::Claimed(renewed);
            state.expiring.remove(&(current.until, id));
            state.expiring.insert((until, id));
            Ok(renewed)
        })
    }

    fn begin_attempt(
        &self,
        id: OutboxId,
        lease: OutboxLease,
    ) -> BoxFuture<'_, Result<OutboxAttemptStart, Self::Error>> {
        Box::pin(async move {
            let mut state = self.lock()?;
            let clock = state.clock;
            let record = state.records.get_mut(&id).ok_or(InMemoryOutboxError::NotFound { id })?;
            if !lease_is_current(&record.status, lease, clock) {
                return Err(InMemoryOutboxError::LeaseMismatch { id });
            }
            if record.attempt >= record.request.max_attempts.get() {
                return Ok(OutboxAttemptStart::Exhausted);
            }
            record.attempt += 1;
            Ok(OutboxAttemptStart::Started { attempt: record.attempt })
        })
    }

    fn complete(
        &self,
        id: OutboxId,
        lease: OutboxLease,
        _completed_at: SystemTime,
    ) -> BoxFuture<'_, Result<(), Self::Error>> {
        Box::pin(async move {
            #[cfg(test)]
            if let Some(delay) = self.take_complete_delay()? {
                tokio::time::sleep(delay).await;
            }

            let mut state = self.lock()?;
            let clock = state.clock;
            if state.fail_next_complete {
                state.fail_next_complete = false;
                return Err(InMemoryOutboxError::InjectedFailure);
            }
            let old_until = {
                let record = state.records.get(&id).ok_or(InMemoryOutboxError::NotFound { id })?;
                if !lease_is_current(&record.status, lease, clock) {
                    return Err(InMemoryOutboxError::LeaseMismatch { id });
                }
                match &record.status {
                    InMemoryStatus::Claimed(current) => current.until,
                    _ => unreachable!("current lease exists"),
                }
            };
            state.records.get_mut(&id).expect("record exists").status = InMemoryStatus::Completed;
            state.expiring.remove(&(old_until, id));
            Ok(())
        })
    }

    fn reschedule(
        &self,
        id: OutboxId,
        lease: OutboxLease,
        retry: OutboxRetry,
    ) -> BoxFuture<'_, Result<(), Self::Error>> {
        Box::pin(async move {
            let mut state = self.lock()?;
            let clock = state.clock;
            let old_until = {
                let record = state.records.get(&id).ok_or(InMemoryOutboxError::NotFound { id })?;
                if !lease_is_current(&record.status, lease, clock) {
                    return Err(InMemoryOutboxError::LeaseMismatch { id });
                }
                match &record.status {
                    InMemoryStatus::Claimed(current) => current.until,
                    _ => unreachable!("current lease exists"),
                }
            };
            {
                let record = state.records.get_mut(&id).expect("record exists");
                record.request.available_at = retry.available_at;
                record.last_failure = Some(retry.failure.kind);
                record.status = InMemoryStatus::Pending;
            }
            state.expiring.remove(&(old_until, id));
            state.ready.insert((retry.available_at, id));
            Ok(())
        })
    }

    fn fail(
        &self,
        id: OutboxId,
        lease: OutboxLease,
        failure: OutboxFailure,
    ) -> BoxFuture<'_, Result<(), Self::Error>> {
        Box::pin(async move {
            let mut state = self.lock()?;
            let clock = state.clock;
            let old_until = {
                let record = state.records.get(&id).ok_or(InMemoryOutboxError::NotFound { id })?;
                if !lease_is_current(&record.status, lease, clock) {
                    return Err(InMemoryOutboxError::LeaseMismatch { id });
                }
                match &record.status {
                    InMemoryStatus::Claimed(current) => current.until,
                    _ => unreachable!("current lease exists"),
                }
            };
            {
                let record = state.records.get_mut(&id).expect("record exists");
                record.last_failure = Some(failure.kind);
                record.status = InMemoryStatus::Failed(failure.kind);
            }
            state.expiring.remove(&(old_until, id));
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    mod lease_progress;
    mod lifecycle_classes;

    use super::*;
    use crate::outbound::{
        AgingPolicy, OutboundClass, OutboundPriority, OutboundSettings, WindowLimit,
    };
    use std::{
        collections::VecDeque,
        sync::atomic::{AtomicUsize, Ordering},
        time::Duration,
    };

    // Only the three heartbeat tests and the missed-renewal control use
    // this clock, on their own current-thread paused Tokio runtimes.
    struct PausedOutboxWallClock;

    impl PausedOutboxWallClock {
        fn start() -> Self {
            PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                assert!(clock.get().is_none());
                clock.set(Some((
                    SystemTime::UNIX_EPOCH + Duration::from_secs(100),
                    tokio::time::Instant::now(),
                )));
            });
            Self
        }
    }

    impl Drop for PausedOutboxWallClock {
        fn drop(&mut self) {
            PAUSED_OUTBOX_WALL_CLOCK.with(|clock| clock.set(None));
        }
    }

    fn metadata() -> OutboundMetadata {
        OutboundMetadata {
            scope: OutboundScope::Global,
            class: OutboundClass::new(1),
            priority: OutboundPriority::NORMAL,
            weight: NonZeroU32::new(1).unwrap(),
        }
    }

    fn request(key: &str) -> NewOutboxRequest {
        NewOutboxRequest::new(key, vec![1, 2, 3], metadata())
            .with_available_at(SystemTime::UNIX_EPOCH)
            .with_max_attempts(NonZeroU32::new(3).unwrap())
    }

    fn queue() -> OutboundQueue {
        OutboundQueue::new_spawn(OutboundSettings {
            queue_capacity: 32,
            limits: crate::outbound::OutboundLimits {
                global: vec![WindowLimit::new(100, Duration::from_secs(60))],
                chat: Vec::new(),
            },
            aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
        })
        .unwrap()
    }

    #[tokio::test]
    async fn dedup_same_key_and_reject_conflict() {
        let store = InMemoryOutboxStore::new();
        let first = store.enqueue(request("same")).await.unwrap();
        assert!(matches!(first, OutboxEnqueueResult::Inserted(_)));
        let second = store.enqueue(request("same")).await.unwrap();
        assert_eq!(
            second,
            OutboxEnqueueResult::Existing(match first {
                OutboxEnqueueResult::Inserted(id) => id,
                OutboxEnqueueResult::Existing(id) => id,
            })
        );
        let conflict = store.enqueue(NewOutboxRequest::new("same", vec![9], metadata())).await;
        assert!(matches!(conflict, Err(InMemoryOutboxError::Conflict { .. })));
    }

    #[tokio::test]
    async fn lease_fencing_and_expired_lease_reclaim() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("lease")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let now = SystemTime::now();
        let first = store
            .claim_due(
                OutboxWorkerId::new(1),
                now,
                Duration::from_secs(1),
                NonZeroUsize::new(1).unwrap(),
            )
            .await
            .unwrap()
            .pop()
            .unwrap();
        let stale = store
            .complete(
                id,
                OutboxLease { token: first.lease.token + 1, ..first.lease },
                SystemTime::UNIX_EPOCH,
            )
            .await;
        assert!(matches!(stale, Err(InMemoryOutboxError::LeaseMismatch { .. })));
        let second = store
            .claim_due(
                OutboxWorkerId::new(2),
                now.checked_add(Duration::from_secs(2)).unwrap(),
                Duration::from_secs(30),
                NonZeroUsize::new(1).unwrap(),
            )
            .await
            .unwrap()
            .pop()
            .unwrap();
        assert_ne!(first.lease.token, second.lease.token);
        store.complete(id, second.lease, SystemTime::now()).await.unwrap();
    }

    #[tokio::test]
    async fn expired_lease_before_begin_attempt_does_not_consume_delivery_attempt() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("expired-before-attempt")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let claimed = store
            .claim_due(
                OutboxWorkerId::new(1),
                SystemTime::now(),
                Duration::from_millis(1),
                NonZeroUsize::new(1).unwrap(),
            )
            .await
            .unwrap()
            .pop()
            .unwrap();
        tokio::time::sleep(Duration::from_millis(10)).await;

        let result = store.begin_attempt(id, claimed.lease).await;
        assert!(matches!(result, Err(InMemoryOutboxError::LeaseMismatch { .. })));
        let snapshot = store.get(id).unwrap().unwrap();
        assert_eq!(snapshot.attempt, 0);
        assert_eq!(snapshot.claim_count, 1);
    }

    struct RecordingExecutor {
        started: Arc<Mutex<Vec<OutboxId>>>,
        result: Mutex<VecDeque<Result<(), OutboxExecutionError>>>,
    }

    impl OutboxExecutor for RecordingExecutor {
        fn execute(
            &self,
            request: ClaimedOutboxRequest,
        ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
            let id = request.id;
            let started = self.started.clone();
            let result = self.result.lock().unwrap().pop_front().unwrap_or(Ok(()));
            Box::pin(async move {
                started.lock().unwrap().push(id);
                result
            })
        }
    }

    struct DelayedExecutor {
        delay: Duration,
    }

    impl OutboxExecutor for DelayedExecutor {
        fn execute(
            &self,
            _request: ClaimedOutboxRequest,
        ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
            let delay = self.delay;
            Box::pin(async move {
                tokio::time::sleep(delay).await;
                Ok(())
            })
        }
    }

    struct BlockingExecutor {
        started: Arc<tokio::sync::Notify>,
        release: Arc<tokio::sync::Notify>,
    }

    impl OutboxExecutor for BlockingExecutor {
        fn execute(
            &self,
            _request: ClaimedOutboxRequest,
        ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
            let started = self.started.clone();
            let release = self.release.clone();
            Box::pin(async move {
                started.notify_one();
                release.notified().await;
                Ok(())
            })
        }
    }

    #[tokio::test]
    async fn scheduler_permit_is_acquired_before_executor_and_success_completes() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("success")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let started = Arc::new(Mutex::new(Vec::new()));
        let executor =
            RecordingExecutor { started: started.clone(), result: Mutex::new(VecDeque::new()) };
        let worker =
            OutboundOutbox::new(store.clone(), executor, queue(), OutboxWorkerSettings::default());
        assert_eq!(worker.run_once().await.unwrap(), 1);
        assert_eq!(*started.lock().unwrap(), vec![id]);
        assert_eq!(store.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
    }

    #[test]
    fn lease_heartbeat_policy_retains_only_an_admitted_deadline() {
        let start = tokio::time::Instant::now();
        for (lease, period) in [
            (Duration::from_secs(60), Duration::from_secs(20)),
            (Duration::from_millis(30), Duration::from_millis(10)),
            (Duration::from_nanos(10), Duration::from_nanos(5)),
        ] {
            assert_eq!(heartbeat_period(lease), period);
            let deadline = heartbeat_deadline(start, period).unwrap();
            assert_eq!(deadline.duration_since(start), period);
            assert_eq!(heartbeat_policy::admit_timer_deadline(Some(deadline), false), None);
            assert_eq!(
                heartbeat_policy::admit_timer_deadline(None::<tokio::time::Instant>, true),
                None
            );
        }
    }

    #[tokio::test(start_paused = true)]
    async fn lease_heartbeat_renews_during_slow_executor() {
        let _clock = PausedOutboxWallClock::start();
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("slow-executor")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let settings = OutboxWorkerSettings {
            lease_for: Duration::from_millis(30),
            ..OutboxWorkerSettings::default()
        };
        let executor = DelayedExecutor { delay: Duration::from_millis(120) };
        let worker = OutboundOutbox::new(store.clone(), executor, queue(), settings);

        let started_at = tokio::time::Instant::now();
        assert_eq!(
            tokio::time::timeout(Duration::from_secs(2), worker.run_once()).await.unwrap().unwrap(),
            1
        );
        assert!(started_at.elapsed() >= Duration::from_millis(120));
        let snapshot = store.get(id).unwrap().unwrap();
        assert_eq!(snapshot.status, OutboxStatus::Completed);
        assert_eq!(snapshot.attempt, 1);
    }

    #[tokio::test(start_paused = true)]
    async fn lease_heartbeat_does_not_fence_slow_store_mutation() {
        let _clock = PausedOutboxWallClock::start();
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("slow-store")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        store.delay_next_complete(Duration::from_millis(120)).unwrap();
        let settings = OutboxWorkerSettings {
            lease_for: Duration::from_millis(30),
            ..OutboxWorkerSettings::default()
        };
        let executor = RecordingExecutor {
            started: Arc::new(Mutex::new(Vec::new())),
            result: Mutex::new(VecDeque::new()),
        };
        let worker = OutboundOutbox::new(store.clone(), executor, queue(), settings);

        let started_at = tokio::time::Instant::now();
        assert_eq!(
            tokio::time::timeout(Duration::from_secs(2), worker.run_once()).await.unwrap().unwrap(),
            1
        );
        assert!(started_at.elapsed() >= Duration::from_millis(120));
        assert_eq!(store.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
    }

    #[tokio::test(start_paused = true)]
    async fn lease_heartbeat_renews_during_scheduler_wait() {
        let _clock = PausedOutboxWallClock::start();
        let queue = OutboundQueue::new_spawn(OutboundSettings {
            queue_capacity: 8,
            limits: crate::outbound::OutboundLimits {
                global: vec![WindowLimit::new(1, Duration::from_millis(120))],
                chat: Vec::new(),
            },
            aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
        })
        .unwrap();
        let holder = queue.handle().acquire(metadata()).await.unwrap();
        holder.complete(OutboundCompletion::RetryAfter {
            scope: OutboundScope::Global,
            duration: Duration::from_millis(120),
        });
        assert!(queue.handle().limits().await.is_some());

        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("slow-scheduler")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let settings = OutboxWorkerSettings {
            lease_for: Duration::from_millis(30),
            ..OutboxWorkerSettings::default()
        };
        let executor = RecordingExecutor {
            started: Arc::new(Mutex::new(Vec::new())),
            result: Mutex::new(VecDeque::new()),
        };
        let worker = OutboundOutbox::new(store.clone(), executor, queue, settings);

        let started_at = tokio::time::Instant::now();
        assert_eq!(
            tokio::time::timeout(Duration::from_secs(2), worker.run_once()).await.unwrap().unwrap(),
            1
        );
        assert!(started_at.elapsed() >= Duration::from_millis(120));
        assert_eq!(store.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
    }

    #[tokio::test(start_paused = true)]
    async fn paused_wall_clock_fences_completion_without_renewal() {
        let _clock = PausedOutboxWallClock::start();
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("no-heartbeat")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let lease = store
            .claim_due(
                OutboxWorkerId::new(1),
                outbox_wall_now(),
                Duration::from_millis(30),
                NonZeroUsize::new(1).unwrap(),
            )
            .await
            .unwrap()[0]
            .lease;
        let before = store.get(id).unwrap();
        tokio::time::sleep(Duration::from_millis(120)).await;
        assert!(outbox_wall_now() > lease.until);
        assert!(matches!(
            store.complete(id, lease, outbox_wall_now()).await,
            Err(InMemoryOutboxError::LeaseMismatch { .. })
        ));
        assert_eq!(store.get(id).unwrap(), before);
        assert_indexes(&store);
    }

    struct OrderedExecutor {
        started: Arc<Mutex<Vec<OutboxId>>>,
        first_started: Arc<tokio::sync::Notify>,
        release_first: Arc<tokio::sync::Notify>,
    }

    impl OutboxExecutor for OrderedExecutor {
        fn execute(
            &self,
            request: ClaimedOutboxRequest,
        ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
            let id = request.id;
            let started = self.started.clone();
            let first_started = self.first_started.clone();
            let release_first = self.release_first.clone();
            Box::pin(async move {
                started.lock().unwrap().push(id);
                if id == OutboxId::new(0) {
                    first_started.notify_one();
                    release_first.notified().await;
                }
                Ok(())
            })
        }
    }

    #[tokio::test]
    async fn ordered_start_lane_reaches_the_next_executor_before_first_finishes() {
        let store = InMemoryOutboxStore::new();
        store.enqueue(request("ordered-first")).await.unwrap();
        store.enqueue(request("ordered-second")).await.unwrap();
        let started = Arc::new(Mutex::new(Vec::new()));
        let first_started = Arc::new(tokio::sync::Notify::new());
        let release_first = Arc::new(tokio::sync::Notify::new());
        let executor = OrderedExecutor {
            started: started.clone(),
            first_started: first_started.clone(),
            release_first: release_first.clone(),
        };
        let queue = queue();
        let lane = queue.handle().ordered_start_lane();
        let settings = OutboxWorkerSettings {
            max_in_flight: NonZeroUsize::new(2).unwrap(),
            lane: Some(lane),
            ..OutboxWorkerSettings::default()
        };
        let worker = OutboundOutbox::new(store, executor, queue, settings);
        let task = tokio::spawn(async move { worker.run_once().await });
        first_started.notified().await;
        tokio::time::timeout(Duration::from_secs(1), async {
            loop {
                if started.lock().unwrap().len() == 2 {
                    break;
                }
                tokio::task::yield_now().await;
            }
        })
        .await
        .unwrap();
        assert_eq!(*started.lock().unwrap(), vec![OutboxId::new(0), OutboxId::new(1)]);
        release_first.notify_one();
        assert_eq!(task.await.unwrap().unwrap(), 2);
    }

    #[tokio::test]
    async fn retry_after_penalizes_scheduler_and_reschedules() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("retry-after")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let executor = RecordingExecutor {
            started: Arc::new(Mutex::new(Vec::new())),
            result: Mutex::new(VecDeque::from([Err(OutboxExecutionError::RetryAfter {
                scope: OutboundScope::Global,
                duration: Duration::from_secs(30),
            })])),
        };
        let worker =
            OutboundOutbox::new(store.clone(), executor, queue(), OutboxWorkerSettings::default());
        worker.run_once().await.unwrap();
        let snapshot = store.get(id).unwrap().unwrap();
        assert_eq!(snapshot.status, OutboxStatus::Pending);
        assert_eq!(snapshot.last_failure, Some(OutboxFailureKind::RetryAfter));
    }

    #[tokio::test]
    async fn transient_backoff_preserves_immediate_retry_and_caps_positive_delays() {
        for (base, cap, attempt, expected) in [
            (0, 7, 1, 0),
            (0, 7, u32::MAX, 0),
            (0, 0, u32::MAX, 0),
            (2, 0, u32::MAX, 0),
            (2, 7, 1, 2),
            (2, 7, 2, 4),
            (2, 7, 3, 7),
            (2, 7, u32::MAX, 7),
        ] {
            let settings = OutboxWorkerSettings {
                transient_backoff_base: Duration::from_nanos(base),
                transient_backoff_max: Duration::from_nanos(cap),
                ..OutboxWorkerSettings::default()
            };
            let executor = RecordingExecutor {
                started: Arc::new(Mutex::new(Vec::new())),
                result: Mutex::new(VecDeque::new()),
            };
            let worker =
                OutboundOutbox::new(InMemoryOutboxStore::new(), executor, queue(), settings);
            assert_eq!(
                worker.transient_backoff(attempt),
                Duration::from_nanos(expected),
                "base={base}, cap={cap}, attempt={attempt}"
            );
        }
    }

    #[tokio::test]
    async fn transient_retry_is_capped_and_exhaustion_is_terminal() {
        let store = InMemoryOutboxStore::new();
        let id = match store
            .enqueue(request("transient").with_max_attempts(NonZeroU32::new(2).unwrap()))
            .await
            .unwrap()
        {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let executor = RecordingExecutor {
            started: Arc::new(Mutex::new(Vec::new())),
            result: Mutex::new(VecDeque::from([
                Err(OutboxExecutionError::Transient),
                Err(OutboxExecutionError::Transient),
            ])),
        };
        let settings = OutboxWorkerSettings {
            transient_backoff_base: Duration::ZERO,
            transient_backoff_max: Duration::from_secs(1),
            ..OutboxWorkerSettings::default()
        };
        let worker = OutboundOutbox::new(store.clone(), executor, queue(), settings);
        worker.run_once().await.unwrap();
        worker.run_once().await.unwrap();
        assert_eq!(
            store.get(id).unwrap().unwrap().status,
            OutboxStatus::Failed(OutboxFailureKind::Exhausted)
        );
    }

    #[tokio::test]
    async fn queue_closed_preserves_durable_record() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("closed")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let queue = queue();
        queue.handle().shutdown();
        let executor = RecordingExecutor {
            started: Arc::new(Mutex::new(Vec::new())),
            result: Mutex::new(VecDeque::new()),
        };
        let settings = OutboxWorkerSettings {
            scheduler_retry_delay: Duration::ZERO,
            ..OutboxWorkerSettings::default()
        };
        let worker = OutboundOutbox::new(store.clone(), executor, queue, settings);
        worker.run_once().await.unwrap();
        let snapshot = store.get(id).unwrap().unwrap();
        assert_eq!(snapshot.status, OutboxStatus::Pending);
        assert_eq!(snapshot.attempt, 0);
        assert_eq!(snapshot.claim_count, 1);
    }

    #[tokio::test]
    async fn scheduler_queue_full_does_not_consume_delivery_attempt() {
        let queue = OutboundQueue::new_spawn(OutboundSettings {
            queue_capacity: 1,
            limits: crate::outbound::OutboundLimits {
                global: vec![WindowLimit::new(1, Duration::from_secs(1))],
                chat: Vec::new(),
            },
            aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
        })
        .unwrap();
        let handle = queue.handle().clone();
        let holder = handle.acquire(metadata()).await.unwrap();
        let blocked = handle.acquire(metadata());
        tokio::pin!(blocked);
        tokio::task::yield_now().await;
        assert!(futures::poll!(blocked.as_mut()).is_pending());

        let store = InMemoryOutboxStore::new();
        let id = match store
            .enqueue(request("queue-full").with_max_attempts(NonZeroU32::new(1).unwrap()))
            .await
            .unwrap()
        {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let settings = OutboxWorkerSettings {
            scheduler_retry_delay: Duration::ZERO,
            ..OutboxWorkerSettings::default()
        };
        let executor = RecordingExecutor {
            started: Arc::new(Mutex::new(Vec::new())),
            result: Mutex::new(VecDeque::new()),
        };
        let worker = OutboundOutbox::new(store.clone(), executor, queue, settings);
        worker.run_once().await.unwrap();

        let snapshot = store.get(id).unwrap().unwrap();
        assert_eq!(snapshot.status, OutboxStatus::Pending);
        assert_eq!(snapshot.attempt, 0);
        assert_eq!(snapshot.claim_count, 1);
        holder.complete(OutboundCompletion::Success);
    }

    #[tokio::test]
    async fn graceful_shutdown_drains_current_batch_without_a_second_claim() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("graceful-shutdown")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let started = Arc::new(tokio::sync::Notify::new());
        let release = Arc::new(tokio::sync::Notify::new());
        let executor = BlockingExecutor { started: started.clone(), release: release.clone() };
        let worker =
            OutboundOutbox::new(store.clone(), executor, queue(), OutboxWorkerSettings::default());
        let shutdown = Arc::new(tokio::sync::Notify::new());
        let shutdown_signal = shutdown.clone();
        let mut task =
            tokio::spawn(async move { worker.run_until(shutdown_signal.notified()).await });

        started.notified().await;
        shutdown.notify_one();
        assert!(
            tokio::time::timeout(Duration::from_millis(50), &mut task).await.is_err(),
            "shutdown must not cancel the active batch"
        );
        release.notify_one();
        let result = task.await.unwrap();
        assert!(result.is_ok());
        let snapshot = store.get(id).unwrap().unwrap();
        assert_eq!(snapshot.status, OutboxStatus::Completed);
        assert_eq!(snapshot.claim_count, 1);
    }

    #[tokio::test]
    async fn failed_store_completion_leaves_claim_for_replay_after_lease() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("at-least-once")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        store.fail_next_complete().unwrap();
        let executor = RecordingExecutor {
            started: Arc::new(Mutex::new(Vec::new())),
            result: Mutex::new(VecDeque::new()),
        };
        let settings = OutboxWorkerSettings {
            lease_for: Duration::from_secs(1),
            ..OutboxWorkerSettings::default()
        };
        let worker = OutboundOutbox::new(store.clone(), executor, queue(), settings);
        assert!(matches!(
            worker.run_once().await,
            Err(OutboxWorkerError::Store(InMemoryOutboxError::InjectedFailure))
        ));
        assert_eq!(store.get(id).unwrap().unwrap().status, OutboxStatus::Claimed);
    }

    #[tokio::test]
    async fn batch_drains_siblings_after_store_error() {
        let store = InMemoryOutboxStore::new();
        let first_id = match store.enqueue(request("batch-first")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let second_id = match store.enqueue(request("batch-second")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        store.fail_next_complete().unwrap();
        let started = Arc::new(Mutex::new(Vec::new()));
        let executor =
            RecordingExecutor { started: started.clone(), result: Mutex::new(VecDeque::new()) };
        let settings = OutboxWorkerSettings {
            max_in_flight: NonZeroUsize::new(2).unwrap(),
            ..OutboxWorkerSettings::default()
        };
        let worker = OutboundOutbox::new(store.clone(), executor, queue(), settings);

        assert!(matches!(
            worker.run_once().await,
            Err(OutboxWorkerError::Store(InMemoryOutboxError::InjectedFailure))
        ));
        assert_eq!(started.lock().unwrap().len(), 2);
        let statuses = [
            store.get(first_id).unwrap().unwrap().status,
            store.get(second_id).unwrap().unwrap().status,
        ];
        assert_eq!(statuses.iter().filter(|status| **status == OutboxStatus::Completed).count(), 1);
        assert_eq!(statuses.iter().filter(|status| **status == OutboxStatus::Claimed).count(), 1);
    }

    struct CountingExecutor {
        active: Arc<AtomicUsize>,
        peak: Arc<AtomicUsize>,
    }

    impl OutboxExecutor for CountingExecutor {
        fn execute(
            &self,
            _request: ClaimedOutboxRequest,
        ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
            let active = self.active.clone();
            let peak = self.peak.clone();
            Box::pin(async move {
                let current = active.fetch_add(1, Ordering::SeqCst) + 1;
                peak.fetch_max(current, Ordering::SeqCst);
                tokio::task::yield_now().await;
                active.fetch_sub(1, Ordering::SeqCst);
                Ok(())
            })
        }
    }

    #[tokio::test]
    async fn worker_concurrency_is_bounded() {
        let store = InMemoryOutboxStore::new();
        for index in 0..8 {
            store.enqueue(request(&format!("bounded-{index}"))).await.unwrap();
        }
        let active = Arc::new(AtomicUsize::new(0));
        let peak = Arc::new(AtomicUsize::new(0));
        let executor = CountingExecutor { active: active.clone(), peak: peak.clone() };
        let settings = OutboxWorkerSettings {
            max_in_flight: NonZeroUsize::new(2).unwrap(),
            ..OutboxWorkerSettings::default()
        };
        let worker = OutboundOutbox::new(store, executor, queue(), settings);
        assert_eq!(worker.run_once().await.unwrap(), 2);
        assert!(peak.load(Ordering::SeqCst) <= 2);
    }

    // ------------------------------------------------------------------
    // Bounded lease model (#374 slice, queue item 6): one job, two
    // workers, lease expiry + reclaim, stale-token completion, and
    // exhaustion — compared against an independent oracle after every
    // step (owner, eligibility, attempt vs claim accounting).
    //
    // Clock assumption, pinned deliberately: claim eligibility uses
    // the `now` supplied to `claim_due`, while fencing validity in
    // `InMemoryOutboxStore` checks the lease expiry against the wall
    // clock (`SystemTime::now()`). Production passes
    // `SystemTime::now()` as the claim `now`, so the two agree; these
    // traces anchor the logical timeline at the real `now` and keep
    // every issued lease wall-valid, exercising expiry through
    // supplied-`now` reclaim (token mismatch then fences the stale
    // holder). No exactly-once delivery is asserted anywhere: a
    // started attempt may have produced a remote effect even when the
    // lease is later lost.
    // ------------------------------------------------------------------

    #[derive(Clone, Debug, PartialEq)]
    enum ModelStatus {
        Pending,
        Claimed(OutboxLease),
        Completed,
        Failed(OutboxFailureKind),
    }

    struct LeaseModel {
        status: ModelStatus,
        attempt: u32,
        claim_count: u32,
        max_attempts: u32,
        available_at: SystemTime,
        last_failure: Option<OutboxFailureKind>,
        next_token: u64,
    }

    impl LeaseModel {
        fn new(max_attempts: u32, available_at: SystemTime) -> Self {
            Self {
                status: ModelStatus::Pending,
                attempt: 0,
                claim_count: 0,
                max_attempts,
                available_at,
                last_failure: None,
                next_token: 0,
            }
        }

        fn fenced(&self, lease: OutboxLease) -> bool {
            matches!(&self.status, ModelStatus::Claimed(cur)
                if cur.worker == lease.worker && cur.token == lease.token)
        }

        fn claim(
            &mut self,
            worker: OutboxWorkerId,
            now: SystemTime,
            lease_for: Duration,
        ) -> Option<OutboxLease> {
            if matches!(&self.status, ModelStatus::Claimed(cur) if cur.until <= now) {
                self.status = ModelStatus::Pending;
            }
            if self.status != ModelStatus::Pending || self.available_at > now {
                return None;
            }
            if self.attempt >= self.max_attempts {
                self.status = ModelStatus::Failed(OutboxFailureKind::Exhausted);
                return None;
            }
            self.claim_count += 1;
            self.next_token += 1;
            let lease = OutboxLease {
                worker,
                token: self.next_token,
                until: now.checked_add(lease_for).unwrap_or(now),
            };
            self.status = ModelStatus::Claimed(lease);
            Some(lease)
        }

        fn begin_attempt(&mut self, lease: OutboxLease) -> Result<OutboxAttemptStart, ()> {
            if !self.fenced(lease) {
                return Err(());
            }
            if self.attempt >= self.max_attempts {
                return Ok(OutboxAttemptStart::Exhausted);
            }
            self.attempt += 1;
            Ok(OutboxAttemptStart::Started { attempt: self.attempt })
        }

        fn renew(&mut self, lease: OutboxLease, until: SystemTime) -> Result<OutboxLease, ()> {
            if !self.fenced(lease) {
                return Err(());
            }
            let current = match self.status {
                ModelStatus::Claimed(current) => current,
                _ => unreachable!("fenced model lease exists"),
            };
            let expiry = std::cmp::max(current.until, until);
            let renewed = OutboxLease { until: expiry, ..current };
            self.status = ModelStatus::Claimed(renewed);
            Ok(renewed)
        }

        fn complete(&mut self, lease: OutboxLease) -> Result<(), ()> {
            if !self.fenced(lease) {
                return Err(());
            }
            self.status = ModelStatus::Completed;
            Ok(())
        }

        fn reschedule(
            &mut self,
            lease: OutboxLease,
            available_at: SystemTime,
            kind: OutboxFailureKind,
        ) -> Result<(), ()> {
            if !self.fenced(lease) {
                return Err(());
            }
            self.available_at = available_at;
            self.last_failure = Some(kind);
            self.status = ModelStatus::Pending;
            Ok(())
        }

        fn snapshot_status(&self) -> (OutboxStatus, Option<OutboxLease>) {
            match self.status {
                ModelStatus::Pending => (OutboxStatus::Pending, None),
                ModelStatus::Claimed(lease) => (OutboxStatus::Claimed, Some(lease)),
                ModelStatus::Completed => (OutboxStatus::Completed, None),
                ModelStatus::Failed(kind) => (OutboxStatus::Failed(kind), None),
            }
        }
    }

    struct ModelDriver {
        store: InMemoryOutboxStore,
        model: LeaseModel,
        id: OutboxId,
        t0: SystemTime,
    }

    impl ModelDriver {
        async fn new(key: &str, max_attempts: u32) -> Self {
            let t0 = SystemTime::now();
            let store = InMemoryOutboxStore::new();
            let request = NewOutboxRequest::new(key, vec![1, 2, 3], metadata())
                .with_available_at(t0)
                .with_max_attempts(NonZeroU32::new(max_attempts).unwrap());
            let id = match store.enqueue(request).await.unwrap() {
                OutboxEnqueueResult::Inserted(id) => id,
                OutboxEnqueueResult::Existing(_) => unreachable!("fresh store"),
            };
            let driver = Self { store, model: LeaseModel::new(max_attempts, t0), id, t0 };
            driver.assert_matches("enqueue").await;
            driver
        }

        fn at(&self, offset_secs: u64) -> SystemTime {
            self.t0 + Duration::from_secs(offset_secs)
        }

        async fn assert_matches(&self, step: &str) {
            let snap = self.store.get(self.id).unwrap().expect("record exists");
            let (status, lease) = self.model.snapshot_status();
            assert_eq!(snap.status, status, "{step}: status");
            assert_eq!(snap.lease, lease, "{step}: lease/owner");
            assert_eq!(snap.attempt, self.model.attempt, "{step}: attempt");
            assert_eq!(snap.claim_count, self.model.claim_count, "{step}: claim_count");
            assert_eq!(snap.available_at, self.model.available_at, "{step}: available_at");
            assert_eq!(snap.last_failure, self.model.last_failure, "{step}: last_failure");
        }

        async fn claim(&mut self, step: &str, worker: u64, offset_secs: u64, lease_for: Duration) {
            let claimed = self
                .store
                .claim_due(
                    OutboxWorkerId::new(worker),
                    self.at(offset_secs),
                    lease_for,
                    NonZeroUsize::new(1).unwrap(),
                )
                .await
                .unwrap();
            let expected =
                self.model.claim(OutboxWorkerId::new(worker), self.at(offset_secs), lease_for);
            match (claimed.into_iter().next(), expected) {
                (None, None) => {}
                (Some(got), Some(lease)) => {
                    assert_eq!(got.lease, lease, "{step}: lease");
                    assert_eq!(got.attempt, self.model.attempt, "{step}: claimed attempt");
                    assert_eq!(got.claim_count, self.model.claim_count, "{step}: claimed count");
                }
                (got, expected) => {
                    panic!("{step}: claim mismatch got={got:?} expected_lease={expected:?}")
                }
            }
            self.assert_matches(step).await;
        }

        fn model_lease(&self) -> OutboxLease {
            match self.model.status {
                ModelStatus::Claimed(lease) => lease,
                _ => panic!("model is not claimed"),
            }
        }

        async fn begin(&mut self, step: &str, lease: OutboxLease) {
            let before = self.store.get(self.id).unwrap();
            let got = self.store.begin_attempt(self.id, lease).await;
            let expected = self.model.begin_attempt(lease);
            match (got, expected) {
                (Ok(g), Ok(e)) => assert_eq!(g, e, "{step}: begin_attempt"),
                (Err(InMemoryOutboxError::LeaseMismatch { .. }), Err(())) => {
                    assert_eq!(self.store.get(self.id).unwrap(), before, "{step}: unchanged");
                }
                (got, expected) => panic!("{step}: begin mismatch got={got:?} exp={expected:?}"),
            }
            self.assert_matches(step).await;
        }

        async fn renew(&mut self, step: &str, lease: OutboxLease, until_offset: u64) {
            let before = self.store.get(self.id).unwrap();
            let got = self.store.renew_lease(self.id, lease, self.at(until_offset)).await;
            let expected = self.model.renew(lease, self.at(until_offset));
            match (got, expected) {
                (Ok(g), Ok(e)) => assert_eq!(g, e, "{step}: renew"),
                (Err(InMemoryOutboxError::LeaseMismatch { .. }), Err(())) => {
                    assert_eq!(self.store.get(self.id).unwrap(), before, "{step}: unchanged");
                }
                (got, expected) => panic!("{step}: renew mismatch got={got:?} exp={expected:?}"),
            }
            self.assert_matches(step).await;
        }

        async fn complete(&mut self, step: &str, lease: OutboxLease) {
            let before = self.store.get(self.id).unwrap();
            let got = self.store.complete(self.id, lease, self.at(0)).await;
            let expected = self.model.complete(lease);
            match (got, expected) {
                (Ok(()), Ok(())) => {}
                (Err(InMemoryOutboxError::LeaseMismatch { .. }), Err(())) => {
                    assert_eq!(self.store.get(self.id).unwrap(), before, "{step}: unchanged");
                }
                (got, expected) => panic!("{step}: complete mismatch got={got:?} exp={expected:?}"),
            }
            self.assert_matches(step).await;
        }

        async fn reschedule(&mut self, step: &str, lease: OutboxLease, offset_secs: u64) {
            let before = self.store.get(self.id).unwrap();
            let retry = OutboxRetry {
                available_at: self.at(offset_secs),
                failure: OutboxFailure::new(OutboxFailureKind::Transient),
            };
            let got = self.store.reschedule(self.id, lease, retry).await;
            let expected =
                self.model.reschedule(lease, self.at(offset_secs), OutboxFailureKind::Transient);
            match (got, expected) {
                (Ok(()), Ok(())) => {}
                (Err(InMemoryOutboxError::LeaseMismatch { .. }), Err(())) => {
                    assert_eq!(self.store.get(self.id).unwrap(), before, "{step}: unchanged");
                }
                (got, expected) => {
                    panic!("{step}: reschedule mismatch got={got:?} exp={expected:?}")
                }
            }
            self.assert_matches(step).await;
        }
    }

    #[tokio::test]
    async fn lease_model_reclaim_stale_token_and_exhaustion() {
        let lease_for = Duration::from_secs(10);
        let mut d = ModelDriver::new("model-reclaim", 2).await;

        d.claim("w1 claims", 1, 0, lease_for).await;
        let l1 = d.model_lease();
        d.claim("w2 blocked while claimed", 2, 0, lease_for).await;
        d.begin("w1 begins attempt 1", l1).await;
        d.complete(
            "complete with wrong token rejected",
            OutboxLease { token: l1.token + 999, ..l1 },
        )
        .await;
        d.complete(
            "complete with wrong worker rejected",
            OutboxLease { worker: OutboxWorkerId::new(2), ..l1 },
        )
        .await;
        d.reschedule("w1 reschedules to +5s", l1, 5).await;
        d.claim("w2 before available_at", 2, 4, lease_for).await;
        d.claim("w1 reclaims own rescheduled job", 1, 5, lease_for).await;
        let l2 = d.model_lease();
        // Supplied-now eligibility: at +16s the +15s lease is expired
        // for claiming purposes and w2 reclaims it (its wall-clock
        // validity is irrelevant once the token changes).
        d.claim("w2 reclaims expired lease", 2, 16, lease_for).await;
        let l3 = d.model_lease();
        d.begin("stale holder begin rejected", l2).await;
        d.renew("stale holder renew rejected", l2, 30).await;
        d.complete("stale holder complete rejected", l2).await;
        d.begin("w2 begins attempt 2", l3).await;
        d.reschedule("w2 reschedules to +20s", l3, 20).await;
        // attempt == max_attempts: next claim exhausts terminally and
        // does not count as a claim.
        d.claim("claim at exhaustion fails the job", 1, 20, lease_for).await;
        d.claim("terminal job never claimable again", 2, 30, lease_for).await;
        d.complete("complete after terminal rejected", l3).await;
        d.begin("begin after terminal rejected", l3).await;
    }

    #[tokio::test]
    async fn lease_model_renewal_delays_reclaim_until_completion() {
        let lease_for = Duration::from_secs(10);
        let mut d = ModelDriver::new("model-renew", 3).await;

        d.claim("w1 claims", 1, 0, lease_for).await;
        let l1 = d.model_lease();
        d.renew("w1 renews to +20s", l1, 20).await;
        let renewed = d.model_lease();
        assert_eq!(renewed.worker, l1.worker);
        assert_eq!(renewed.token, l1.token, "renewal keeps fencing identity");
        d.claim("w2 cannot reclaim renewed lease at +15s", 2, 15, lease_for).await;
        d.begin("w1 begins attempt", renewed).await;
        d.complete("w1 completes", renewed).await;
        d.claim("completed job never claimable", 1, 16, lease_for).await;
        d.reschedule("reschedule after completion rejected", renewed, 20).await;
    }

    #[tokio::test]
    async fn in_memory_claim_count_saturates_independently_of_attempts_and_fencing() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("claim-count")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        store.lock().unwrap().records.get_mut(&id).unwrap().claim_count = u32::MAX - 2;
        let worker = OutboxWorkerId::new(1);
        let now = SystemTime::now();
        let lease_for = Duration::from_secs(60);
        let limit = NonZeroUsize::new(1).unwrap();
        let mut previous: Option<OutboxLease> = None;

        for (index, expected) in [(0, u32::MAX - 1), (1, u32::MAX), (2, u32::MAX)] {
            let at = now + lease_for * index;
            let claimed = store.claim_due(worker, at, lease_for, limit).await.unwrap();
            assert_eq!(claimed.len(), 1);
            let current = &claimed[0];
            assert_eq!(current.id, id);
            assert_eq!((current.claim_count, current.attempt), (expected, 0));
            let snapshot = store.get(id).unwrap().unwrap();
            assert_eq!((snapshot.claim_count, snapshot.attempt), (expected, 0));
            assert_eq!(snapshot.lease, Some(current.lease));
            if let Some(stale) = previous {
                // Same worker; only a new token can fence the earlier claim.
                assert_ne!(stale.token, current.lease.token);
                assert!(matches!(
                    store.begin_attempt(id, stale).await,
                    Err(InMemoryOutboxError::LeaseMismatch { .. })
                ));
                assert_eq!(store.get(id).unwrap().unwrap(), snapshot);
            }
            previous = Some(current.lease);
            assert_indexes(&store);
        }
        assert!(matches!(
            store.begin_attempt(id, previous.unwrap()).await,
            Ok(OutboxAttemptStart::Started { attempt: 1 })
        ));
        assert_eq!(store.get(id).unwrap().unwrap().claim_count, u32::MAX);
    }

    #[tokio::test]
    async fn fixed_wall_clock_enforces_current_lease_boundary() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("fixed-clock")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let now = SystemTime::UNIX_EPOCH + Duration::from_secs(100);
        let duration = Duration::from_secs(30);
        let limit = NonZeroUsize::new(1).unwrap();
        let w1 = OutboxWorkerId::new(1);
        let w2 = OutboxWorkerId::new(2);
        store.lock().unwrap().clock.fixed = Some(now);

        let first = store.claim_due(w1, now, duration, limit).await.unwrap()[0].lease;
        let renewed = store.renew_lease(id, first, now + duration * 2).await.unwrap();
        // A backward adjustment must not shorten a renewal already stored.
        store.lock().unwrap().clock.fixed = Some(now - Duration::from_secs(1));
        assert_eq!(store.renew_lease(id, first, now + duration).await.unwrap(), renewed);
        // An older lease snapshot with the same fencing token remains
        // valid before the *stored* expiry, even if its own expiry passed.
        store.lock().unwrap().clock.fixed = Some(renewed.until - Duration::from_nanos(1));
        assert_eq!(store.renew_lease(id, first, first.until).await.unwrap(), renewed);
        let before = store.get(id).unwrap();
        assert_eq!(before.as_ref().unwrap().attempt, 0);

        // Equality with the authoritative stored expiry excludes in-place
        // mutations. They leave the previous durable state untouched.
        store.lock().unwrap().clock.fixed = Some(renewed.until);
        let failure = OutboxFailure::new(OutboxFailureKind::Transient);
        assert!(matches!(
            store.renew_lease(id, renewed, renewed.until + duration).await,
            Err(InMemoryOutboxError::LeaseMismatch { .. })
        ));
        assert!(matches!(
            store.begin_attempt(id, renewed).await,
            Err(InMemoryOutboxError::LeaseMismatch { .. })
        ));
        assert!(matches!(
            store.complete(id, renewed, renewed.until).await,
            Err(InMemoryOutboxError::LeaseMismatch { .. })
        ));
        assert!(matches!(
            store
                .reschedule(id, renewed, OutboxRetry { available_at: renewed.until, failure })
                .await,
            Err(InMemoryOutboxError::LeaseMismatch { .. })
        ));
        assert!(matches!(
            store.fail(id, renewed, failure).await,
            Err(InMemoryOutboxError::LeaseMismatch { .. })
        ));
        assert_eq!(store.get(id).unwrap(), before);
        assert_indexes(&store);

        let next = store.claim_due(w2, renewed.until, duration, limit).await.unwrap();
        assert_eq!(next.len(), 1);
        assert_eq!((next[0].claim_count, next[0].attempt), (2, 0));
        assert_ne!(next[0].lease.token, first.token);
        assert!(matches!(
            store.begin_attempt(id, next[0].lease).await,
            Ok(OutboxAttemptStart::Started { attempt: 1 })
        ));
        assert_indexes(&store);
    }

    #[tokio::test]
    async fn lease_renewal_never_shortens_current_expiry() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("renewal-order")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let now = SystemTime::now();
        let at = |seconds| now + Duration::from_secs(seconds);
        let duration = Duration::from_secs(60);
        let limit = NonZeroUsize::new(1).unwrap();
        let w1 = OutboxWorkerId::new(1);
        let w2 = OutboxWorkerId::new(2);
        let first = store.claim_due(w1, now, duration, limit).await.unwrap()[0].lease;
        assert_eq!(first.until, at(60));

        // Use the original snapshot throughout; its expiry is not a fence.
        let mut current = first;
        for (requested, expected) in [(60, 60), (45, 60), (90, 90), (75, 90), (90, 90)] {
            let actual = store.renew_lease(id, first, at(requested)).await.unwrap();
            assert_eq!(actual, OutboxLease { until: at(expected), ..first });
            let snapshot = store.get(id).unwrap().unwrap();
            assert_eq!(snapshot.lease, Some(actual));
            assert_eq!((snapshot.claim_count, snapshot.attempt), (1, 0));
            assert_indexes(&store);
            current = actual;
        }
        // The second worker sees the current expiry, not a shorter request
        // or the expiry from the original holder's stale snapshot.
        let immediately_before = current.until - Duration::from_nanos(1);
        assert!(store.claim_due(w2, immediately_before, duration, limit).await.unwrap().is_empty());
        let next = store.claim_due(w2, current.until, duration, limit).await.unwrap();
        assert_eq!(next.len(), 1);
        assert_eq!(next[0].lease.worker, w2);
        assert_ne!(next[0].lease.token, first.token);
        assert_eq!((next[0].claim_count, next[0].attempt), (2, 0));
        let before = store.get(id).unwrap();
        assert!(matches!(
            store.renew_lease(id, first, at(120)).await,
            Err(InMemoryOutboxError::LeaseMismatch { .. })
        ));
        assert_eq!(store.get(id).unwrap(), before);
        assert_indexes(&store);
    }

    #[tokio::test]
    async fn lease_renewal_does_not_revive_expired_owner() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("renewal-expired")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let now = SystemTime::now();
        let duration = Duration::from_secs(60);
        let claimed = store
            .claim_due(
                OutboxWorkerId::new(1),
                now - duration * 2,
                duration,
                NonZeroUsize::new(1).unwrap(),
            )
            .await
            .unwrap();
        let before = store.get(id).unwrap();
        assert!(matches!(
            store.renew_lease(id, claimed[0].lease, now + duration).await,
            Err(InMemoryOutboxError::LeaseMismatch { .. })
        ));
        assert_eq!(store.get(id).unwrap(), before);
        assert_indexes(&store);
    }

    #[tokio::test]
    async fn invalid_lease_is_rejected_before_any_claim() {
        for lease_for in [Duration::ZERO, Duration::MAX] {
            let store = InMemoryOutboxStore::new();
            let id = match store.enqueue(request("bad-lease")).await.unwrap() {
                OutboxEnqueueResult::Inserted(id) => id,
                OutboxEnqueueResult::Existing(_) => unreachable!(),
            };
            let executor = RecordingExecutor {
                started: Arc::new(Mutex::new(Vec::new())),
                result: Mutex::new(VecDeque::new()),
            };
            let settings = OutboxWorkerSettings { lease_for, ..OutboxWorkerSettings::default() };
            let worker = OutboundOutbox::new(store.clone(), executor, queue(), settings);
            assert!(
                matches!(worker.run_once().await, Err(OutboxWorkerError::InvalidLeaseDuration)),
                "lease_for={lease_for:?}"
            );
            let snapshot = store.get(id).unwrap().unwrap();
            assert_eq!(snapshot.status, OutboxStatus::Pending, "lease_for={lease_for:?}");
            assert_eq!(snapshot.claim_count, 0, "lease_for={lease_for:?}");
            assert_eq!(snapshot.attempt, 0, "lease_for={lease_for:?}");
        }
    }

    #[tokio::test]
    async fn unrepresentable_retry_delay_setting_is_rejected_before_any_claim() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("bad-retry")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let executor = RecordingExecutor {
            started: Arc::new(Mutex::new(Vec::new())),
            result: Mutex::new(VecDeque::new()),
        };
        let settings = OutboxWorkerSettings {
            scheduler_retry_delay: Duration::MAX,
            ..OutboxWorkerSettings::default()
        };
        let worker = OutboundOutbox::new(store.clone(), executor, queue(), settings);
        assert!(matches!(worker.run_once().await, Err(OutboxWorkerError::InvalidRetryDelay)));
        let snapshot = store.get(id).unwrap().unwrap();
        assert_eq!(snapshot.status, OutboxStatus::Pending);
        assert_eq!(snapshot.claim_count, 0);
    }

    #[tokio::test]
    async fn in_memory_claim_rejects_invalid_lease_without_mutation() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("direct-claim")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        for lease_for in [Duration::ZERO, Duration::MAX] {
            assert!(matches!(
                store
                    .claim_due(
                        OutboxWorkerId::new(1),
                        SystemTime::now(),
                        lease_for,
                        NonZeroUsize::new(1).unwrap()
                    )
                    .await,
                Err(InMemoryOutboxError::InvalidLeaseDuration)
            ));
            let snapshot = store.get(id).unwrap().unwrap();
            assert_eq!(snapshot.status, OutboxStatus::Pending, "lease_for={lease_for:?}");
            assert_eq!(snapshot.claim_count, 0, "lease_for={lease_for:?}");
        }
        // A supported lease still claims normally afterwards.
        let now = SystemTime::now();
        let short = Duration::from_micros(500);
        let claimed = store
            .claim_due(OutboxWorkerId::new(1), now, short, NonZeroUsize::new(1).unwrap())
            .await
            .unwrap();
        assert_eq!(claimed.len(), 1);
        assert_eq!(claimed[0].id, id);
        assert_eq!(claimed[0].lease.until, now + short);
    }

    #[tokio::test]
    async fn unrepresentable_retry_after_is_not_silently_shortened_to_now() {
        let store = InMemoryOutboxStore::new();
        let id = match store.enqueue(request("huge-retry-after")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let executor = RecordingExecutor {
            started: Arc::new(Mutex::new(Vec::new())),
            result: Mutex::new(VecDeque::from([Err(OutboxExecutionError::RetryAfter {
                scope: OutboundScope::Global,
                duration: Duration::MAX,
            })])),
        };
        let worker =
            OutboundOutbox::new(store.clone(), executor, queue(), OutboxWorkerSettings::default());
        assert!(matches!(worker.run_once().await, Err(OutboxWorkerError::InvalidRetryDelay)));
        // No reschedule mutation happened: the record was not silently
        // made immediately due, nor marked failed; it stays claimed
        // under its lease (reclaimable at expiry).
        let snapshot = store.get(id).unwrap().unwrap();
        assert_eq!(snapshot.status, OutboxStatus::Claimed);
        assert!(snapshot.lease.is_some());
        assert_eq!(snapshot.last_failure, None);
    }

    fn assert_indexes(store: &InMemoryOutboxStore) {
        store.inner.lock().unwrap().assert_index_consistent();
    }

    #[tokio::test]
    async fn ready_and_expiry_indexes_track_every_transition() {
        let store = InMemoryOutboxStore::new();
        let worker = OutboxWorkerId::new(1);
        let now = SystemTime::now();
        let mut ids = Vec::new();
        for key in ["a", "b", "c"] {
            match store.enqueue(request(key)).await.unwrap() {
                OutboxEnqueueResult::Inserted(id) => ids.push(id),
                OutboxEnqueueResult::Existing(_) => unreachable!(),
            }
        }
        assert_indexes(&store);

        let claimed = store
            .claim_due(worker, now, Duration::from_secs(30), NonZeroUsize::new(2).unwrap())
            .await
            .unwrap();
        assert_eq!(claimed.len(), 2);
        assert_indexes(&store);

        // Renew re-keys the expiry index.
        let renewed = store
            .renew_lease(claimed[0].id, claimed[0].lease, now + Duration::from_secs(90))
            .await
            .unwrap();
        assert_eq!(renewed.until, now + Duration::from_secs(90));
        assert_indexes(&store);

        // Reschedule moves the record back to the ready index.
        store
            .reschedule(
                claimed[1].id,
                claimed[1].lease,
                OutboxRetry {
                    available_at: SystemTime::UNIX_EPOCH,
                    failure: OutboxFailure::new(OutboxFailureKind::Transient),
                },
            )
            .await
            .unwrap();
        assert_indexes(&store);

        // Re-claim the rescheduled record, begin, and fail it terminally.
        let reclaimed = store
            .claim_due(worker, now, Duration::from_secs(30), NonZeroUsize::new(1).unwrap())
            .await
            .unwrap();
        let target = reclaimed
            .iter()
            .find(|c| c.id == claimed[1].id)
            .expect("rescheduled record is reclaimable")
            .clone();
        store.begin_attempt(target.id, target.lease).await.unwrap();
        store
            .fail(target.id, target.lease, OutboxFailure::new(OutboxFailureKind::Permanent))
            .await
            .unwrap();
        assert_indexes(&store);

        // Complete the renewed record.
        store.complete(claimed[0].id, renewed, now).await.unwrap();
        assert_indexes(&store);

        // Expire the third record's lease by time travel: claim with a
        // short lease, then claim again past its expiry.
        let third = store
            .claim_due(worker, now, Duration::from_secs(5), NonZeroUsize::new(1).unwrap())
            .await
            .unwrap();
        assert_eq!(third[0].id, ids[2]);
        assert_indexes(&store);
        let after_expiry = third[0].lease.until + Duration::from_secs(1);
        let reclaimed_third = store
            .claim_due(worker, after_expiry, Duration::from_secs(30), NonZeroUsize::new(1).unwrap())
            .await
            .unwrap();
        assert_eq!(reclaimed_third.len(), 1);
        assert_eq!(reclaimed_third[0].id, ids[2]);
        assert!(reclaimed_third[0].lease.token > third[0].lease.token);
        assert_indexes(&store);
    }

    #[tokio::test]
    async fn claim_order_and_limit_follow_ready_index_not_insertion_order() {
        let store = InMemoryOutboxStore::new();
        let worker = OutboxWorkerId::new(1);
        let epoch = SystemTime::UNIX_EPOCH;
        // Insert out of available-time order; one record is not yet due.
        let future = match store
            .enqueue(request("future").with_available_at(epoch + Duration::from_secs(10_000)))
            .await
            .unwrap()
        {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let mut ids = vec![future];
        for (key, secs) in [("late", 30_u64), ("early", 10), ("mid", 20)] {
            match store
                .enqueue(request(key).with_available_at(epoch + Duration::from_secs(secs)))
                .await
                .unwrap()
            {
                OutboxEnqueueResult::Inserted(id) => ids.push(id),
                OutboxEnqueueResult::Existing(_) => unreachable!(),
            }
        }
        let now = epoch + Duration::from_secs(100);
        let claimed = store
            .claim_due(worker, now, Duration::from_secs(30), NonZeroUsize::new(2).unwrap())
            .await
            .unwrap();
        // (available_at, id) order, limited to 2; ids[2]=early, ids[1]=late
        // was inserted second but sorts last among due records.
        assert_eq!(claimed.iter().map(|c| c.id).collect::<Vec<_>>(), vec![ids[2], ids[3]]);
        assert_indexes(&store);

        // With a larger limit the rest follows, and the future record is
        // only claimed once due.
        let rest = store
            .claim_due(worker, now, Duration::from_secs(30), NonZeroUsize::new(8).unwrap())
            .await
            .unwrap();
        assert_eq!(rest.iter().map(|c| c.id).collect::<Vec<_>>(), vec![ids[1]]);
        let future_claimed = store
            .claim_due(
                worker,
                epoch + Duration::from_secs(20_000),
                Duration::from_secs(30),
                NonZeroUsize::new(8).unwrap(),
            )
            .await
            .unwrap();
        // The earlier leases (until epoch+130s) have expired by then, so
        // the sweep makes them reclaimable again ahead of the future
        // record, in the same (available_at, id) order.
        assert_eq!(
            future_claimed.iter().map(|c| c.id).collect::<Vec<_>>(),
            vec![ids[2], ids[3], ids[1], future]
        );
        assert_indexes(&store);
    }

    #[tokio::test]
    async fn exhausted_ready_record_is_failed_by_claim_without_blocking_others() {
        let store = InMemoryOutboxStore::new();
        let worker = OutboxWorkerId::new(1);
        let now = SystemTime::now();
        let exhausted = match store
            .enqueue(request("once").with_max_attempts(NonZeroU32::new(1).unwrap()))
            .await
            .unwrap()
        {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let other = match store.enqueue(request("other")).await.unwrap() {
            OutboxEnqueueResult::Inserted(id) => id,
            OutboxEnqueueResult::Existing(_) => unreachable!(),
        };
        let first = store
            .claim_due(worker, now, Duration::from_secs(30), NonZeroUsize::new(1).unwrap())
            .await
            .unwrap();
        assert_eq!(first[0].id, exhausted);
        store.begin_attempt(first[0].id, first[0].lease).await.unwrap();
        store
            .reschedule(
                first[0].id,
                first[0].lease,
                OutboxRetry {
                    available_at: SystemTime::UNIX_EPOCH,
                    failure: OutboxFailure::new(OutboxFailureKind::Transient),
                },
            )
            .await
            .unwrap();
        // Next claim marks the exhausted record Failed and proceeds to
        // the other due record within the same call.
        let second = store
            .claim_due(worker, now, Duration::from_secs(30), NonZeroUsize::new(1).unwrap())
            .await
            .unwrap();
        assert_eq!(second.iter().map(|c| c.id).collect::<Vec<_>>(), vec![other]);
        assert_eq!(
            store.get(exhausted).unwrap().unwrap().status,
            OutboxStatus::Failed(OutboxFailureKind::Exhausted)
        );
        assert_indexes(&store);
    }
    #[test]
    fn store_error_source_is_preserved() {
        let error = OutboxWorkerError::Store(std::io::Error::other("backend down"));
        let source = std::error::Error::source(&error).expect("store error must remain reachable");
        assert_eq!(source.to_string(), "backend down");
        assert!(source.downcast_ref::<std::io::Error>().is_some());
        assert!(std::error::Error::source(
            &OutboxWorkerError::<std::io::Error>::InvalidLeaseDuration
        )
        .is_none());
        assert!(std::error::Error::source(&OutboxWorkerError::<std::io::Error>::InvalidRetryDelay)
            .is_none());
    }

    #[tokio::test]
    async fn foreign_lane_does_not_claim_or_spend_an_attempt() {
        let store = InMemoryOutboxStore::new();
        let OutboxEnqueueResult::Inserted(id) = store.enqueue(request("foreign")).await.unwrap()
        else {
            unreachable!()
        };
        let before = store.get(id).unwrap().unwrap();
        let started = Arc::new(Mutex::new(Vec::new()));
        let executor =
            RecordingExecutor { started: started.clone(), result: Mutex::new(VecDeque::new()) };
        let other = queue();
        let settings = OutboxWorkerSettings {
            lane: Some(other.handle().ordered_start_lane()),
            ..Default::default()
        };
        let worker = OutboundOutbox::new(store.clone(), executor, queue(), settings);
        assert_eq!(worker.run_once().await.unwrap(), 0);
        assert!(started.lock().unwrap().is_empty());
        assert_eq!(store.get(id).unwrap().unwrap(), before);
    }
}
