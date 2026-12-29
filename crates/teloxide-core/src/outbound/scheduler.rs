//! Deterministic outbound scheduling model.
//!
//! This module contains the pure state machine: time is passed as a parameter,
//! with no Tokio actor or transport dependency. The actor and public permits
//! drive this model from the surrounding outbound runtime.
//!
//! Invariants:
//!
//! - one enqueue yields at most one permit;
//! - FIFO within the same effective priority; ordering lanes are strictly FIFO
//!   in enqueue order regardless of priority or `not_before`;
//! - only the lane head can be granted; `Serial` lanes keep their lock until
//!   completion, while `OrderedStart` lanes release it at start;
//! - cancelling a waiting job removes it without a phantom lock;
//! - rolling-window budget is debited at grant time; it is refunded only for an
//!   explicit `NoRequest` completion when no outbound request started;
//! - `RetryAfter` penalties carry an explicit scope and are never derived from
//!   the request scope;
//! - the scheduler never retries requests on its own;
//! - pending jobs of the same latest-wins slot are replaced (the replacement
//!   inherits the queue position and the scheduling age of the superseded job),
//!   and incompatible metadata is rejected instead of silently creating a
//!   second pending job;
//! - a job whose weight fits no positive applicable window is rejected at
//!   enqueue; a zero-capacity window instead blocks it until `set_limits`;
//! - a top-aged candidate blocked by window capacity reserves the window: later
//!   jobs consuming the same window are held back until the blocked candidate
//!   can be granted, so a heavy job cannot starve behind a stream of lighter
//!   ones;
//! - arbitration is event-driven: a persistent candidate heap is popped
//!   incrementally, failed candidates sleep in a blocked deadline heap, and a
//!   full collect+sort pass never happens per tick.

use std::{
    cmp::{Ordering, Reverse},
    collections::{BTreeSet, BinaryHeap, HashMap, HashSet},
    num::NonZeroU32,
    time::{Duration, Instant},
};

const BLOCKED_FOREVER_DELAY: Duration = Duration::from_secs(365 * 24 * 3600);

use super::types::{
    AgingPolicy, EnqueueError, EnqueueOutcome, Grant, JobId, OutboundChatKey, OutboundClass,
    OutboundClassLimits, OutboundClassWindowLimit, OutboundCompletion, OutboundCorrelationId,
    OutboundEnqueueMode, OutboundLaneKey, OutboundLaneMode, OutboundLimits, OutboundMeta,
    OutboundPriority, OutboundResourceKey, OutboundScope, OutboundSnapshot, SchedulerConfigError,
    SchedulerWakeup, WindowChatKind, WindowLimit,
};

/// A granted job whose permit is still in flight. Its lane may already be
/// released for an `OrderedStart` request; the penalty scope is carried by
/// the completion itself, so it is not stored here.
struct InFlight {
    lane: Option<OutboundLaneKey>,
    scope: OutboundScope,
    class: super::types::OutboundClass,
    weight: u32,
}

/// A live job that has not been granted yet.
pub(crate) struct EnqueueOptions {
    pub(crate) lane_mode: OutboundLaneMode,
    pub(crate) mode: OutboundEnqueueMode,
    pub(crate) queue_capacity: usize,
    pub(crate) not_before: Option<Instant>,
    pub(crate) now: Instant,
    pub(crate) correlation_id: Option<OutboundCorrelationId>,
}

struct Job {
    meta: OutboundMeta,
    correlation_id: Option<OutboundCorrelationId>,
    sequence: u64,
    /// The moment the job became ready; aging is measured from this instant.
    ready_at: Instant,
    /// The delay deadline, if the job is still waiting for time. Cleared when
    /// the job becomes ready.
    not_before: Option<Instant>,
    /// The latest-wins slot this job belongs to, if any. Used to clean up
    /// the coalesce map when the job is granted or cancelled.
    coalesce_key: Option<InternalCoalesceKey>,
    /// The job's position inside its ordering lane, assigned from the
    /// lane's own counter at enqueue (and inherited by a replacement).
    /// The lane counter is independent of the global sequence, so lane
    /// FIFO survives the global sequence wraparound. `None` for unlaned
    /// jobs.
    lane_order: Option<u64>,
    /// Whether the job's freshest candidate entry is still in the
    /// candidate heap (cleared when it pops, granted, parked or blocked).
    in_candidate_heap: bool,
    /// The effective priority of the freshest candidate entry for this
    /// job; entries with a lower effective are stale and skipped on pop.
    candidate_effective: u8,
    /// Whether the job currently sleeps in the blocked heap. Its entry is
    /// dropped lazily when it surfaces and counted in `stale_blocked`, so
    /// the accounting never underflows and the heap can be compacted.
    in_blocked_heap: bool,
    /// Exact blocked node identity across refund and subsequent re-blocking.
    blocked_generation: u64,
    /// The reservation queue this job is parked in, if any. The parked
    /// rank and aging deadline are removed eagerly when this changes.
    parked_in: Option<WindowRef>,
    // Exact rank of the live parked ticket; used for O(log n) removal
    // and re-keying, even when its original lane is reused.
    parked_effective: u8,
    /// The window this job's block reserved (the job is the reservation
    /// owner). When the owner dies the hold is released and the parked
    /// queue is woken immediately.
    reservation_owner: Option<WindowRef>,
}

/// An ordering lane: strictly FIFO in sequence order. The lane head is the
/// only job that can be granted while the lane is locked; `Serial` keeps the
/// lock until completion and `OrderedStart` releases it at explicit start.
/// The head can still be delayed, which blocks the whole lane until ready.
///
/// Pending jobs are keyed by `(lane order, job id)` for O(log N) insertion
/// and head removal. The order comes from the lane's own counter, so lane
/// FIFO is immune to the global sequence wraparound. Cancelled or
/// superseded entries are dropped lazily when they reach the head and
/// counted in `stale` for periodic compaction.
struct LaneState {
    /// The first job to create this state, stable until the lane is retired.
    origin: JobId,
    pending: BTreeSet<(u64, JobId)>,
    mode: OutboundLaneMode,
    in_flight: Option<JobId>,
    /// Active permit count for bounded concurrent lanes. Serial and
    /// explicit-start lanes use `in_flight` as their lock owner.
    in_flight_count: usize,
    /// Order counter of the next enqueued job; wraps after 2^64 enqueues
    /// to this lane (unobservable in practice).
    next_order: u64,
    /// Lane-pending entries whose job is gone; compacted when they
    /// dominate the pending set.
    stale: usize,
    /// Whether the current head is already represented in the candidate
    /// heap; prevents duplicate lane entries.
    in_candidate_heap: bool,
    /// Whether the lane's blocked-heap entry is still pending. Tracked so
    /// that cancelling the lane head can account the stale blocked entry.
    in_blocked_heap: bool,
    /// Generation of the lane's current blocked node; a node with a lower
    /// generation is stale and ignored when it surfaces.
    blocked_generation: u64,
    /// The effective priority of the freshest candidate entry for this
    /// lane; entries with a lower effective are stale and skipped on pop.
    candidate_effective: u8,
}

impl LaneState {
    fn has_capacity(&self) -> bool {
        self.mode.has_capacity(self.in_flight_count)
    }

    fn is_idle(&self) -> bool {
        let active_permits = match self.mode {
            OutboundLaneMode::BoundedOrderedStart(_) => self.in_flight_count,
            OutboundLaneMode::Serial | OutboundLaneMode::OrderedStart => {
                usize::from(self.in_flight.is_some())
            }
        };
        policy::retire_lane(self.pending.is_empty(), active_permits)
    }
}

struct DelayedJob {
    not_before: Instant,
    sequence: u64,
    job: JobId,
}

impl Ord for DelayedJob {
    fn cmp(&self, other: &Self) -> Ordering {
        self.not_before
            .cmp(&other.not_before)
            .then_with(|| self.sequence.cmp(&other.sequence))
            .then_with(|| self.job.cmp(&other.job))
    }
}

impl PartialOrd for DelayedJob {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for DelayedJob {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for DelayedJob {}

/// Identity of a latest-wins slot, derived by the scheduler from the request
/// metadata. The caller only supplies the `user_key`; scope, lane and class
/// always come from the `OutboundMeta`, so a replacement can never change
/// them. The accounting weight is deliberately not part of the key: a weight
/// change on an existing slot is rejected with an explicit error.
#[derive(Clone, PartialEq, Eq, Hash)]
struct InternalCoalesceKey {
    scope: OutboundScope,
    lane: Option<OutboundLaneKey>,
    class: OutboundClass,
    user_key: u64,
}

pub(super) mod policy;
mod window;
use window::{chat_window_applies, WindowSet};

#[derive(Clone, PartialEq, Eq, Hash)]
enum PenaltyKey {
    Global,
    Chat(OutboundChatKey),
    Resource(OutboundResourceKey),
}

/// A job that is ready to be granted: either an unlaned job or the head of
/// a free ordering lane.
#[derive(Clone)]
struct Candidate {
    job: JobId,
    weight: NonZeroU32,
    scope: OutboundScope,
}

/// What a candidate-heap entry refers to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CandidateRef {
    Job(JobId),
    Lane(OutboundLaneKey),
}

/// Persistent candidate key: highest effective priority first, FIFO by
/// sequence within one level. The key is validated lazily on pop (aging may
/// have raised the effective priority, the lane head may have changed).
#[derive(Clone, Copy, PartialEq, Eq)]
struct CandidateKey {
    effective: u8,
    sequence: u64,
    reference: CandidateRef,
    // A lane reference describes where to wake a ticket, not the
    // identity of the ticket whose rank was keyed.
    job: JobId,
}

impl Ord for CandidateKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.effective
            .cmp(&other.effective)
            .then_with(|| other.sequence.cmp(&self.sequence))
            .then_with(|| self.reference.cmp(&other.reference))
            .then_with(|| self.job.cmp(&other.job))
    }
}

impl PartialOrd for CandidateKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn class_window_sets(
    limits: &[OutboundClassWindowLimit],
) -> HashMap<super::types::OutboundClass, WindowSet> {
    let mut grouped: HashMap<super::types::OutboundClass, Vec<OutboundClassWindowLimit>> =
        HashMap::new();
    for limit in limits {
        grouped.entry(limit.class).or_default().push(*limit);
    }
    grouped
        .into_iter()
        .map(|(class, limits)| (class, WindowSet::new_class(&limits, class)))
        .collect()
}

/// A candidate that failed admission: it sleeps until `until` and is then
/// re-inserted into the candidate heap. The exact ticket and lane
/// lifetime are re-validated before a wake can affect blocked state.
#[derive(Clone, Copy, PartialEq, Eq)]
struct BlockedJob {
    until: Instant,
    /// A permanent block is lifted only by a settings update. Its deadline is
    /// intentionally not exposed as a timer wake-up.
    permanent: bool,
    /// Ownership token of the node. Each job or lane node carries its
    /// current blocked generation. A superseded node never touches the
    /// live blocked state when it surfaces.
    generation: u64,
    reference: CandidateRef,
    // Lane keys can be reused after retirement, and a lifetime can
    // change heads. Neither event transfers an old wake token.
    lane_origin: Option<JobId>,
    job: JobId,
}

impl Ord for BlockedJob {
    fn cmp(&self, other: &Self) -> Ordering {
        // `blocked` is a min-heap through `Reverse`: finite deadlines must
        // always precede permanent nodes, regardless of the sentinel
        // deadline used by a permanent node.
        self.permanent
            .cmp(&other.permanent)
            .then_with(|| self.until.cmp(&other.until))
            .then_with(|| self.generation.cmp(&other.generation))
            .then_with(|| self.reference.cmp(&other.reference))
            .then_with(|| self.lane_origin.cmp(&other.lane_origin))
            .then_with(|| self.job.cmp(&other.job))
    }
}

impl PartialOrd for BlockedJob {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// The moment a candidate's effective priority rises by one level, so that
/// the candidate heap can be re-keyed by event instead of by a full
/// recomputation per tick.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct AgingEvent {
    at: Instant,
    reference: CandidateRef,
    job: JobId,
}

/// A window that a top-aged candidate could not fit: it is held back until
/// `until`, and the candidates that consume it are parked in `queue` so
/// that lighter traffic cannot starve the blocked candidate.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum WindowRef {
    Global,
    ClassGlobal(OutboundClass),
    Chat(OutboundChatKey),
    ClassChat(OutboundChatKey, OutboundClass),
}

/// A live candidate identity, scoped to a lane lifetime rather than just its
/// key. A parked queue can outlive the candidate/lane that created its hold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ReservationOwner {
    Job(JobId),
    Lane(OutboundLaneKey, JobId),
}

impl ReservationOwner {
    fn reference(self) -> CandidateRef {
        match self {
            Self::Job(job) => CandidateRef::Job(job),
            Self::Lane(lane, _) => CandidateRef::Lane(lane),
        }
    }
}

// Parked candidates use the same rank as the ordinary heap, but with
// ascending BTree order so first/pop_first select the best current key.
type ParkedRank = (Reverse<u8>, u64, JobId);

#[derive(Default)]
struct ParkedQueue(BTreeSet<ParkedRank>);

impl ParkedQueue {
    fn insert(&mut self, rank: ParkedRank) {
        assert!(self.0.insert(rank), "a waiting ticket has one parked rank");
    }

    fn remove(&mut self, rank: ParkedRank) {
        assert!(self.0.remove(&rank), "live parked rank exists");
    }

    fn pop_front(&mut self) -> Option<JobId> {
        self.0.pop_first().map(|rank| rank.2)
    }

    fn iter(&self) -> impl Iterator<Item = &JobId> {
        self.0.iter().map(|rank| &rank.2)
    }

    fn len(&self) -> usize {
        self.0.len()
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[cfg(test)]
    fn contains(&self, id: &JobId) -> bool {
        self.iter().any(|entry| entry == id)
    }
}

// Read-only observation of the exact parked order in existing tests.
#[cfg(test)]
impl<'a> IntoIterator for &'a ParkedQueue {
    type Item = &'a JobId;
    type IntoIter = std::iter::Map<
        std::collections::btree_set::Iter<'a, ParkedRank>,
        fn(&'a ParkedRank) -> &'a JobId,
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map((|rank: &'a ParkedRank| &rank.2) as fn(&'a ParkedRank) -> &'a JobId)
    }
}

/// A window held back for a blocked top-aged candidate. `until` is the
/// moment the hold ends (re-armed when the head is granted or a candidate
/// is re-blocked); while the hold is active every consumer of the window is
/// parked in `queue`. Its current rank selects the best eligible peer on
/// expiry or same-pass rearm; insertion, promotion and re-keying are
/// logarithmic.
///
/// `owner` identifies the job or lane lifetime for wakeups. `owner_job`
/// is the exact waiting ticket that created or last extended the hold;
/// a successor in the same live lane never inherits its admission exemption.
/// After its grant the hold only serves the ranked parked peers.
struct Reservation {
    owner: Option<ReservationOwner>,
    owner_job: Option<JobId>,
    until: Instant,
    queue: ParkedQueue,
}

/// The verdict of the admission check for one candidate.
#[derive(Clone)]
enum Admission {
    /// The candidate can be granted right now.
    Pass,
    /// Recheck the candidate at `until`; `reserve` is the
    /// window (if any) that must be held back until `until` so that the
    /// candidate is not starved by lighter traffic.
    Blocked { until: Instant, reserve: Option<WindowRef> },
    /// The candidate is blocked by a zero-capacity window. It is re-armed
    /// only by a settings update; no timer deadline can make it grantable.
    BlockedForever,
    /// The candidate consumes a window that is already reserved for an
    /// older blocked candidate; it is parked without further processing.
    Reserved,
}

/// The aging quantum in nanoseconds, in `u128` so quanta above
/// `u64::MAX` nanoseconds (~584 years) are not silently truncated.
fn quantum_nanos(quantum: Duration) -> u128 {
    quantum.as_nanos().max(1)
}

/// Priority levels gained after `waited`, capped at `max_boost`. This is
/// the single aging policy shared by [`effective_priority`] and the
/// wake-up scheduling in `schedule_aging`, so the two can never disagree
/// by narrowing the quantum (#324).
fn boost_levels(waited: Duration, quantum: Duration, max_boost: u8) -> u64 {
    (waited.as_nanos() / quantum_nanos(quantum)).min(u128::from(max_boost)) as u64
}

/// The delay after which `steps` aging quanta have elapsed, computed in
/// checked `u128` nanosecond arithmetic. Returns `None` when the delay
/// is not representable as a [`Duration`]; callers treat that (and an
/// unrepresentable wake-up instant) as "no wake-up scheduled" rather
/// than silently wrapping to a near-instant promotion.
fn aging_delay(steps: u64, quantum: Duration) -> Option<Duration> {
    let nanos = u128::from(steps).checked_mul(quantum_nanos(quantum))?;
    let secs = u64::try_from(nanos / 1_000_000_000).ok()?;
    let subsec_nanos = (nanos % 1_000_000_000) as u32;
    Some(Duration::new(secs, subsec_nanos))
}

/// Adds `duration` to `at`, saturating to the largest representable
/// instant when the exact sum overflows (#325). Used for penalty
/// deadlines: an absurd `RetryAfter` duration must neither panic nor
/// silently become an immediate deadline — the saturated result is the
/// farthest representable deadline, so the penalty effectively never
/// expires within any realistic horizon. The result is maximal and
/// monotonic in `duration`: binary search narrows to the largest
/// representable offset ≤ `duration` (repeated halving is neither,
/// and could penalize a larger RetryAfter for less time than a
/// smaller one).
pub(crate) fn saturating_add_instant(at: Instant, duration: Duration) -> Instant {
    saturating_add(at, duration, |at, d| at.checked_add(d))
}

/// Generic saturating addition over an instant type with checked
/// addition. Binary-searches the largest representable offset not
/// exceeding `duration`.
pub(crate) fn saturating_add<T: Copy>(
    at: T,
    duration: Duration,
    checked_add: impl Fn(T, Duration) -> Option<T>,
) -> T {
    if let Some(v) = checked_add(at, duration) {
        return v;
    }
    // Invariant: `lo` is representable, `hi` is not, `lo < hi`.
    let (mut lo, mut hi) = (Duration::ZERO, duration);
    while hi > lo + Duration::from_nanos(1) {
        let mid = lo + (hi - lo) / 2;
        if checked_add(at, mid).is_some() {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    checked_add(at, lo).expect("lo is representable by construction")
}

/// Validates rolling-window durations against the representability
/// policy (#325): positive, and `base + window` must be representable.
/// Validation runs before any state is committed, so a rejected update
/// leaves the previous limits in effect.
fn validate_window_durations(
    windows: impl Iterator<Item = Duration>,
    base: Instant,
) -> Result<(), SchedulerConfigError> {
    for window in windows {
        if window.is_zero() {
            return Err(SchedulerConfigError::ZeroWindowDuration);
        }
        if base.checked_add(window).is_none() {
            return Err(SchedulerConfigError::UnrepresentableWindowDuration);
        }
    }
    Ok(())
}

/// Effective priority: base priority raised by aging, capped at the highest
/// level. Aging is measured from the moment the job became ready.
fn effective_priority(job: &Job, aging: &AgingPolicy, now: Instant) -> u8 {
    let base = u64::from(job.meta.priority.get());
    let waited = now.saturating_duration_since(job.ready_at);
    let boost = boost_levels(waited, aging.quantum, aging.max_boost);
    (base + boost).min(u64::from(OutboundPriority::HIGHEST.get())) as u8
}

/// Deterministic outbound scheduling state machine.
pub(crate) struct SchedulerState {
    jobs: HashMap<JobId, Job>,
    /// Persistent candidate heap: unlaned ready jobs and free lane heads,
    /// ordered by (effective priority desc, sequence asc). Entries are
    /// validated lazily on pop; dead entries are counted and compacted.
    candidates: BinaryHeap<CandidateKey>,
    /// Candidates that failed admission, ordered by their earliest
    /// eligibility.
    blocked: BinaryHeap<Reverse<BlockedJob>>,
    /// Aging deadlines: when a candidate's effective priority rises, its
    /// heap entry is re-keyed by event.
    aging_events: BinaryHeap<Reverse<AgingEvent>>,
    // One exact deadline per unsaturated parked job. Eager removal on
    // cancel, replacement and promotion prevents age-event churn.
    parked_aging: BTreeSet<(Instant, JobId)>,
    /// Windows held back for a top-aged candidate that could not fit; the
    /// consumers of a reserved window sleep in its queue.
    reservations: HashMap<WindowRef, Reservation>,
    delayed: BinaryHeap<Reverse<DelayedJob>>,
    lanes: HashMap<OutboundLaneKey, LaneState>,
    coalesce: HashMap<InternalCoalesceKey, JobId>,
    global_windows: WindowSet,
    chat_window_sets: HashMap<OutboundChatKey, WindowSet>,
    /// Lower bound on when any chat ledger can become idle. Refunds
    /// prune the touched ledger directly; limit changes reset the bound.
    next_chat_prune: Option<Instant>,
    /// Earliest expiry of retired debit history, even when no work is
    /// waiting. Active chat-window cleanup keeps its existing cadence.
    next_retained_prune: Option<Instant>,
    class_global_windows: HashMap<super::types::OutboundClass, WindowSet>,
    class_chat_window_sets: HashMap<(OutboundChatKey, super::types::OutboundClass), WindowSet>,
    class_limits: OutboundClassLimits,
    penalties: HashMap<PenaltyKey, Instant>,
    in_flight: HashMap<JobId, InFlight>,
    /// Trigger counter for candidate-heap compaction (#341): counts
    /// candidate invalidation events since the last rebuild
    /// (cancellation of a job with an outstanding entry via
    /// `had_candidate_entry`, superseded keys dropped at pop). It is
    /// a heuristic only and must never be used for admission
    /// decisions. Lane-head cancellations are NOT counted here (their
    /// orphaned lane entry is accounted in `lane_state.stale` and
    /// dropped via the lane drain), and compaction resets this counter
    /// to zero rather than recounting retained-but-obsolete keys of
    /// live references: counting those could keep the trigger
    /// condition true after a rebuild and make every enqueue pay a
    /// full rebuild with no progress (see
    /// `compact_candidate_heap_if_needed`).
    stale_candidates: usize,
    /// Blocked-heap entries whose job/lane is gone; dropped lazily on pop.
    stale_blocked: usize,
    /// Number of delayed-heap entries whose job is gone; compacted
    /// opportunistically so that a hot latest-wins key cannot grow the heap.
    stale_delayed: usize,
    next_sequence: u64,
    next_job_id: u64,
    aging: AgingPolicy,
    chat_limits: Vec<WindowLimit>,
    global_limits: Vec<WindowLimit>,
}

/// Canonical weight-fit policy (#353): the capacity of the first
/// positive-capacity *applicable* window that cannot fit `weight`, in
/// the established family order global → class-global → chat →
/// class-chat; `None` when the weight fits everywhere or only
/// zero-capacity (pause) windows apply. Zero capacity is an explicit
/// pause, never a fit failure. Used identically by enqueue admission
/// and by settings-update preflight (with the unchecked families
/// passed as empty slices), so the two policies cannot drift; runtime
/// applicability additionally goes through the same
/// `chat_window_applies` predicate used to build window sets.
fn first_unfittable_capacity(
    global: &[WindowLimit],
    class_global: &[OutboundClassWindowLimit],
    chat: &[WindowLimit],
    class_chat: &[OutboundClassWindowLimit],
    scope: &OutboundScope,
    class: OutboundClass,
    weight: u32,
) -> Option<u32> {
    if let Some(window) = global.iter().find(|w| w.capacity != 0 && weight > w.capacity) {
        return Some(window.capacity);
    }
    if let Some(window) = class_global
        .iter()
        .filter(|window| window.class == class && window.capacity != 0)
        .find(|window| weight > window.capacity)
    {
        return Some(window.capacity);
    }
    if let Some(chat_key) = scope.chat_key() {
        let kind = chat_key.window_chat_kind();
        if let Some(window) = chat
            .iter()
            .filter(|w| chat_window_applies(w.kind, kind))
            .find(|w| w.capacity != 0 && weight > w.capacity)
        {
            return Some(window.capacity);
        }
        if let Some(window) = class_chat
            .iter()
            .filter(|window| window.class == class && window.capacity != 0)
            .find(|window| weight > window.capacity)
        {
            return Some(window.capacity);
        }
    }
    None
}

impl SchedulerState {
    #[cfg(test)]
    pub(crate) fn new(
        limits: OutboundLimits,
        aging: AgingPolicy,
    ) -> Result<Self, SchedulerConfigError> {
        Self::new_with_class_limits(limits, OutboundClassLimits::default(), aging)
    }

    pub(crate) fn new_with_class_limits(
        limits: OutboundLimits,
        class_limits: OutboundClassLimits,
        aging: AgingPolicy,
    ) -> Result<Self, SchedulerConfigError> {
        validate_window_durations(
            limits.global.iter().chain(limits.chat.iter()).map(|window| window.window),
            Instant::now(),
        )?;
        // Global windows apply to every request regardless of its chat
        // kind; a kind-specific global window would be silently filtered
        // out for one kind, so it is a configuration error.
        if limits.global.iter().any(|w| w.kind != WindowChatKind::Any) {
            return Err(SchedulerConfigError::KindSpecificGlobalWindow);
        }
        validate_window_durations(
            class_limits.global.iter().chain(class_limits.chat.iter()).map(|window| window.window),
            Instant::now(),
        )?;
        if aging.quantum.is_zero() {
            return Err(SchedulerConfigError::ZeroAgingQuantum);
        }
        // Anti-starvation is a guarantee only if aging can lift a LOWEST
        // job all the way to HIGHEST; otherwise an endless stream of
        // higher-priority jobs could starve it forever.
        if u16::from(aging.max_boost)
            < u16::from(OutboundPriority::HIGHEST.get() - OutboundPriority::LOWEST.get())
        {
            return Err(SchedulerConfigError::AgingCannotReachHighest {
                max_boost: aging.max_boost,
            });
        }
        let global_limits = limits.global;
        let chat_limits = limits.chat;
        let global_windows = WindowSet::new(&global_limits, WindowChatKind::Any);
        let class_global_windows = class_window_sets(&class_limits.global);
        Ok(Self {
            jobs: HashMap::new(),
            candidates: BinaryHeap::new(),
            blocked: BinaryHeap::new(),
            aging_events: BinaryHeap::new(),
            parked_aging: BTreeSet::new(),
            reservations: HashMap::new(),
            delayed: BinaryHeap::new(),
            lanes: HashMap::new(),
            coalesce: HashMap::new(),
            global_windows,
            chat_window_sets: HashMap::new(),
            next_chat_prune: None,
            next_retained_prune: None,
            class_global_windows,
            class_chat_window_sets: HashMap::new(),
            class_limits,
            penalties: HashMap::new(),
            in_flight: HashMap::new(),
            stale_candidates: 0,
            stale_blocked: 0,
            stale_delayed: 0,
            next_sequence: 0,
            next_job_id: 0,
            aging,
            chat_limits,
            global_limits,
        })
    }

    /// Enqueues a job. With [`OutboundEnqueueMode::ReplacePending`] a still
    /// pending job of the same latest-wins slot is superseded: the new job
    /// inherits its queue position and scheduling age, the old job id is
    /// invalidated, and the superseded id is reported in the outcome. A
    /// weight change on an existing slot is rejected, as is a weight that
    /// never fits an applicable window.
    #[cfg(test)]
    pub(crate) fn enqueue(
        &mut self,
        meta: OutboundMeta,
        mode: OutboundEnqueueMode,
        queue_capacity: usize,
        not_before: Option<Instant>,
        now: Instant,
    ) -> Result<EnqueueOutcome, EnqueueError> {
        self.enqueue_with_lane_mode_and_correlation(
            meta,
            EnqueueOptions {
                lane_mode: OutboundLaneMode::Serial,
                mode,
                queue_capacity,
                not_before,
                now,
                correlation_id: None,
            },
        )
    }

    #[cfg(test)]
    pub(crate) fn enqueue_with_lane_mode(
        &mut self,
        meta: OutboundMeta,
        lane_mode: OutboundLaneMode,
        mode: OutboundEnqueueMode,
        queue_capacity: usize,
        not_before: Option<Instant>,
        now: Instant,
    ) -> Result<EnqueueOutcome, EnqueueError> {
        self.enqueue_with_lane_mode_and_correlation(
            meta,
            EnqueueOptions {
                lane_mode,
                mode,
                queue_capacity,
                not_before,
                now,
                correlation_id: None,
            },
        )
    }

    pub(crate) fn enqueue_with_correlation(
        &mut self,
        meta: OutboundMeta,
        mode: OutboundEnqueueMode,
        queue_capacity: usize,
        not_before: Option<Instant>,
        now: Instant,
        correlation_id: Option<OutboundCorrelationId>,
    ) -> Result<EnqueueOutcome, EnqueueError> {
        self.enqueue_with_lane_mode_and_correlation(
            meta,
            EnqueueOptions {
                lane_mode: OutboundLaneMode::Serial,
                mode,
                queue_capacity,
                not_before,
                now,
                correlation_id,
            },
        )
    }

    pub(crate) fn enqueue_with_lane_mode_and_correlation(
        &mut self,
        meta: OutboundMeta,
        options: EnqueueOptions,
    ) -> Result<EnqueueOutcome, EnqueueError> {
        let EnqueueOptions { lane_mode, mode, queue_capacity, not_before, now, correlation_id } =
            options;
        // A job that exceeds a positive-capacity applicable window could
        // never be granted; reject it at enqueue time instead of parking it
        // forever. A zero-capacity window is an explicit pause.
        if let Some(capacity) = first_unfittable_capacity(
            &self.global_limits,
            &self.class_limits.global,
            &self.chat_limits,
            &self.class_limits.chat,
            &meta.scope,
            meta.class,
            meta.weight.get(),
        ) {
            return Err(EnqueueError::WeightExceedsWindow {
                scope: meta.scope,
                weight: meta.weight,
                capacity,
            });
        }

        // Job identities are never reused: old timer nodes, permit
        // completions and window debits may outlive their waiting entry.
        // Fail before looking up or removing any latest-wins predecessor.
        let next_job_id = self.next_job_id.checked_add(1).ok_or(EnqueueError::IdentityExhausted)?;

        let coalesce_key = match mode {
            OutboundEnqueueMode::Fifo => None,
            OutboundEnqueueMode::ReplacePending { user_key } => Some(InternalCoalesceKey {
                scope: meta.scope.clone(),
                lane: meta.lane,
                class: meta.class,
                user_key,
            }),
        };

        let mut superseded = None;
        let mut inherited_ready_at = None;
        let mut inherited_ticket = None;
        let mut inherited_lane_order = None;
        let sequence = match coalesce_key.as_ref() {
            Some(key) => match self.coalesce.get(key).copied() {
                Some(old) if self.jobs.contains_key(&old) && !self.in_flight.contains_key(&old) => {
                    if self.jobs[&old].meta.weight != meta.weight {
                        return Err(EnqueueError::IncompatibleCoalesceMetadata);
                    }
                    let old_job = &self.jobs[&old];
                    let sequence = old_job.sequence;
                    // Age is inherited only for ready -> ready replacements:
                    // a delayed job's age has not started yet, so the
                    // replacement starts aging when it actually becomes
                    // ready.
                    inherited_ready_at = old_job.not_before.is_none().then_some(old_job.ready_at);
                    inherited_lane_order = old_job.lane_order;
                    if let Some(window) = old_job.parked_in.clone() {
                        if policy::reuse_ticket(
                            not_before.is_some(),
                            old_job.meta.priority == meta.priority,
                        ) {
                            // Remove the exact old rank/deadline without
                            // releasing the lane or hold; the replacement
                            // inherits original sequence and ready_at below.
                            self.remove_parked_rank(&window, old);
                            inherited_ticket =
                                self.jobs.get_mut(&old).expect("old job exists").parked_in.take();
                        }
                    }
                    // Replacement is one scheduling transition. Do not
                    // offer the temporary successor between removing the
                    // old ticket and inserting its inherited slot.
                    self.remove_waiting(old, now, false);
                    superseded = Some(old);
                    sequence
                }
                _ => self.take_sequence(),
            },
            None => self.take_sequence(),
        };

        // Backlog bound. A latest-wins replacement removed the superseded
        // job already and does not grow the backlog, so it is admitted even
        // at capacity; a brand-new job is rejected when the backlog is
        // full.
        if superseded.is_none() && self.jobs.len() >= queue_capacity {
            return Err(EnqueueError::QueueFull);
        }

        let job = JobId(self.next_job_id);
        self.next_job_id = next_job_id;
        // A replacement of a ready job keeps its scheduling age, so a hot
        // latest-wins slot cannot starve by resetting its own aging. A
        // delayed job restarts aging when it becomes ready (at promotion).
        let ready_at = match (not_before, inherited_ready_at) {
            (None, Some(ready_at)) => ready_at,
            _ => now,
        };
        // A replacement of a laned job inherits the lane order, keeping
        // its position in the lane FIFO.
        let lane = meta.lane;
        let lane_order = match (lane, inherited_lane_order) {
            (Some(_), Some(order)) => Some(order),
            _ => None,
        };
        self.jobs.insert(
            job,
            Job {
                meta,
                correlation_id,
                sequence,
                ready_at,
                not_before,
                coalesce_key: coalesce_key.clone(),
                lane_order,
                in_candidate_heap: false,
                candidate_effective: 0,
                in_blocked_heap: false,
                blocked_generation: 0,
                parked_in: None,
                parked_effective: 0,
                reservation_owner: None,
            },
        );
        if let Some(window) = inherited_ticket.clone() {
            if self.park_job(window.clone(), job, now) {
                self.rearm_retired_peer(&window, now, &HashMap::new());
            }
        }
        if let Some(until) = not_before {
            self.delayed.push(Reverse(DelayedJob { not_before: until, sequence, job }));
        }
        match lane {
            Some(lane) => {
                let order = self.insert_lane_pending(lane, job, lane_order, lane_mode);
                self.jobs.get_mut(&job).expect("job exists").lane_order = Some(order);
                // Removal invalidates the old representative. Offer the
                // actual inherited head now, never a transient successor.
                self.push_lane_head_candidate(lane, now);
            }
            None if not_before.is_none() && inherited_ticket.is_none() => {
                self.push_job_candidate(job, now)
            }
            None => {} // delayed or still parked
        }
        if let Some(key) = coalesce_key {
            self.coalesce.insert(key, job);
        }

        self.compact_delayed_if_needed();
        self.compact_candidate_heap_if_needed();
        self.compact_blocked_if_needed();
        Ok(EnqueueOutcome { job, superseded })
    }

    /// Issues the next global sequence number. Before the counter wraps,
    /// all live sequences are rebased so that no data structure holds
    /// values from both sides of the wrap.
    fn take_sequence(&mut self) -> u64 {
        if self.next_sequence == u64::MAX {
            self.rebase_sequences();
        }
        let sequence = self.next_sequence;
        self.next_sequence = self.next_sequence.wrapping_add(1);
        sequence
    }

    fn rebase_sequences(&mut self) {
        let Some(min) = self.jobs.values().map(|job| job.sequence).min() else {
            self.next_sequence = 0; // no live jobs: the counter restarts
            return;
        };
        if min == 0 {
            // A live job holds sequence 0 while the counter is about to
            // wrap: renumber all live sequences densely in their current
            // (FIFO) order, so that newly issued sequences continue after
            // them instead of colliding with sequence 0.
            let mut ordered: Vec<u64> = self.jobs.values().map(|job| job.sequence).collect();
            ordered.sort_unstable();
            let mut renumbered: HashMap<u64, u64> = HashMap::with_capacity(ordered.len());
            for (new, &old) in ordered.iter().enumerate() {
                renumbered.insert(old, new as u64);
            }
            for job in self.jobs.values_mut() {
                job.sequence = renumbered[&job.sequence];
            }
        } else {
            for job in self.jobs.values_mut() {
                job.sequence = policy::shifted_sequence(job.sequence, min)
                    .expect("live sequence is at least the live minimum");
            }
        }
        // Both branches rebuild the sequence-keyed heaps from live jobs
        // only. Stale entries (cancelled jobs, superseded replacements)
        // can carry sequences below the live minimum — lazy cancellation
        // retains them — so subtracting `min` from every stored key
        // would underflow (debug) or wrap (release) and corrupt the heap
        // order (#330). Filtering by sequence alone is also wrong: a
        // stale entry can share its sequence with a latest-wins
        // replacement, which would keep the dead entry and break the
        // stale counter. Re-key each surviving entry from its live job
        // (lane entries from their current head).
        self.delayed = self
            .delayed
            .drain()
            .filter_map(|Reverse(mut delayed)| {
                let job = self.jobs.get(&delayed.job)?;
                delayed.sequence = job.sequence;
                Some(Reverse(delayed))
            })
            .collect();
        self.stale_delayed = 0; // the rebuild dropped the stale entries
        self.stale_candidates = 0; // ditto for the candidate rebuild below
        let mut rebuilt = BinaryHeap::new();
        for mut key in self.candidates.drain() {
            match key.reference {
                CandidateRef::Job(job_id) => {
                    if let Some(job) = self.jobs.get(&job_id) {
                        key.sequence = job.sequence;
                        rebuilt.push(key);
                    }
                }
                CandidateRef::Lane(lane) => {
                    let Some(state) = self.lanes.get(&lane) else { continue };
                    if !state.in_candidate_heap {
                        continue;
                    }
                    // Sequence rebasing must not turn a dead or replaced
                    // ticket's key into the current lane head's key.
                    if let Some(job) = self.jobs.get(&key.job) {
                        if state.pending.first().is_some_and(|&(_, id)| id == key.job) {
                            key.sequence = job.sequence;
                            rebuilt.push(key);
                        }
                    }
                }
            }
        }
        self.candidates = rebuilt;
        // Exact parked keys also contain sequence; the rare wrap rebuild
        // preserves live rank and updates only its sequence component.
        for reservation in self.reservations.values_mut() {
            reservation.queue.0 = reservation
                .queue
                .0
                .iter()
                .map(|&(_, _, id)| {
                    let job = &self.jobs[&id];
                    (Reverse(job.parked_effective), job.sequence, id)
                })
                .collect();
        }
        self.next_sequence = self.jobs.values().map(|job| job.sequence).max().unwrap() + 1;
    }
    /// Releases a reservation owned by `owner` and wakes its parked FIFO.
    ///
    /// A job may own at most one reservation. This helper is also used when
    /// an owner is re-evaluated and its blocking window changes, so an old
    /// hold cannot become a phantom lock after the job moves to another
    /// window.
    fn release_reservation(
        &mut self,
        window: &WindowRef,
        owner: CandidateRef,
        job: JobId,
        now: Instant,
    ) {
        let Some(owner) = self.reservation_identity(owner) else { return };
        if self.reservations.get(window).is_none_or(|reservation| {
            !policy::owns_reservation(
                reservation.owner == Some(owner),
                reservation.owner_job == Some(job),
            )
        }) {
            return;
        }
        let Some(mut reservation) = self.reservations.remove(window) else { return };
        while let Some(job) = reservation.queue.pop_front() {
            if let Some(reference) = self.take_parked_job(window, job) {
                self.push_reference(reference, now);
            }
        }
    }

    /// Take a specific job's reservation ticket. A later lane head must
    /// become a fresh candidate instead of inheriting this FIFO position.
    fn take_parked_job(&mut self, window: &WindowRef, id: JobId) -> Option<CandidateRef> {
        let job = self.jobs.get_mut(&id)?;
        if job.parked_in.as_ref() != Some(window) {
            return None;
        }
        job.parked_in = None;
        if let Some(at) = Self::parked_age_deadline(job, &self.aging) {
            self.parked_aging.remove(&(at, id));
        }
        Some(job.meta.lane.map_or(CandidateRef::Job(id), CandidateRef::Lane))
    }

    /// Removes a job that has not been granted yet. All removal is lazy:
    /// the delayed-heap, blocked-heap and candidate-heap entries are
    /// skipped when they surface, the lane-pending entry is dropped when it
    /// reaches the head, and the coalesce entry is removed eagerly because
    /// a stale slot must never be reused.
    ///
    /// Stale accounting (#341, see `stale_candidates`): a cancelled
    /// non-lane job with an outstanding candidate entry counts there;
    /// lane-head cancellation also invalidates its exact candidate key
    /// if represented; superseded keys are counted when dropped at pop time. If
    /// the job was the owner of a window
    /// hold, the hold is released and every parked job is woken
    /// immediately.
    fn remove_waiting(&mut self, job: JobId, now: Instant, wake_lane: bool) {
        let Some(job_struct) = self.jobs.get(&job) else { return };
        let coalesce_key = job_struct.coalesce_key.clone();
        let was_delayed = job_struct.not_before.is_some();
        let had_candidate_entry = job_struct.in_candidate_heap;
        let lane = job_struct.meta.lane;
        // Drain dead lane heads only once. This makes head detection
        // exact without scanning a live tail or chasing a removed slot.
        let was_lane_head = lane.and_then(|lane| self.lanes.get_mut(&lane)).is_some_and(|state| {
            while let Some(&(_, id)) = state.pending.first() {
                if self.jobs.contains_key(&id) {
                    break;
                }
                state.pending.pop_first();
                state.stale -= 1;
            }
            state.pending.first().is_some_and(|&(_, id)| id == job)
        });
        let owner_window = job_struct.reservation_owner.clone();
        let parked_window = job_struct.parked_in.clone();
        let mut removed_head = false;
        if was_delayed {
            self.stale_delayed += 1;
        }
        if job_struct.in_blocked_heap {
            self.stale_blocked += 1;
        }
        if let Some(window) = parked_window.as_ref() {
            removed_head =
                self.reservations.get(window).and_then(|r| r.queue.iter().next()).copied()
                    == Some(job);
            self.remove_parked_rank(window, job);
            if let Some(reservation) = self.reservations.get_mut(window) {
                // A retired owner cannot hold an empty queue until expiry.
                if reservation.queue.is_empty()
                    && reservation
                        .owner_job
                        .is_none_or(|id| id == job || !self.jobs.contains_key(&id))
                {
                    self.reservations.remove(window);
                }
            }
        }
        if let Some(window) = owner_window {
            let owner = match lane {
                Some(lane) => CandidateRef::Lane(lane),
                None => CandidateRef::Job(job),
            };
            // The candidate the window was held back for is gone: release
            // the hold and wake every parked job now — the window state
            // may admit them immediately.
            self.release_reservation(&window, owner, job, now);
        }
        self.remove_coalesce_entry(job, coalesce_key);
        self.jobs.remove(&job);
        if removed_head {
            if let Some(window) = parked_window.as_ref() {
                self.rearm_retired_peer(window, now, &HashMap::new());
            }
        }
        // Count the entry that stays behind in the candidate heap or lane
        // queue; it is dropped when it surfaces.
        match lane {
            Some(lane) => {
                if let Some(lane_state) = self.lanes.get_mut(&lane) {
                    lane_state.stale += 1;
                    if was_lane_head && lane_state.in_candidate_heap {
                        lane_state.in_candidate_heap = false;
                        lane_state.candidate_effective = 0;
                        self.stale_candidates += 1;
                    }
                    if was_lane_head && lane_state.in_blocked_heap {
                        // The old head's node is now stale, regardless of
                        // whether the lane has a successor or is retired.
                        lane_state.blocked_generation =
                            lane_state.blocked_generation.wrapping_add(1);
                        self.stale_blocked += 1;
                        lane_state.in_blocked_heap = false;
                        if wake_lane {
                            // Ordinary cancellation can give the exact
                            // next head an immediate wake. Replacement
                            // cannot: its inherited slot is inserted only
                            // after removal, and must be offered directly.
                            while let Some(&(_, id)) = lane_state.pending.first() {
                                if self.jobs.contains_key(&id) {
                                    break;
                                }
                                lane_state.pending.pop_first();
                                lane_state.stale -= 1;
                            }
                            if let Some(&(_, successor)) = lane_state.pending.first() {
                                lane_state.in_blocked_heap = true;
                                self.blocked.push(Reverse(BlockedJob {
                                    until: now,
                                    permanent: false,
                                    generation: lane_state.blocked_generation,
                                    reference: CandidateRef::Lane(lane),
                                    lane_origin: Some(lane_state.origin),
                                    job: successor,
                                }));
                            }
                        }
                    }
                }
            }
            // Only an outstanding candidate entry can go stale: delayed
            // (still in the delayed heap), blocked or parked jobs have
            // none, and counting them would inflate the trigger.
            None if had_candidate_entry => self.stale_candidates += 1,
            None => {}
        }
        if wake_lane && was_lane_head {
            if let Some(lane) = lane {
                self.push_lane_head_candidate(lane, now);
            }
        }
    }

    /// Cancels a job that has not been granted yet. Granted jobs are
    /// cancelled through their permit completion instead.
    pub(crate) fn cancel(&mut self, job: JobId, now: Instant) {
        self.remove_waiting(job, now, true);
        // A cancel-only churn must not leave a bloated delayed or blocked
        // heap behind.
        self.compact_delayed_if_needed();
        self.compact_blocked_if_needed();
    }

    fn remove_coalesce_entry(&mut self, job: JobId, key: Option<InternalCoalesceKey>) {
        if let Some(key) = key {
            if self.coalesce.get(&key) == Some(&job) {
                self.coalesce.remove(&key);
            }
        }
    }

    /// Pushes an unlaned job into the candidate heap and schedules its
    /// next aging deadline.
    fn push_job_candidate(&mut self, job_id: JobId, now: Instant) {
        let Some(job) = self.jobs.get(&job_id) else { return };
        let effective = effective_priority(job, &self.aging, now);
        let sequence = job.sequence;
        let base = job.meta.priority.get();
        let ready_at = job.ready_at;
        let job_struct = self.jobs.get_mut(&job_id).expect("job exists");
        job_struct.in_candidate_heap = true;
        job_struct.candidate_effective = effective;
        self.candidates.push(CandidateKey {
            effective,
            sequence,
            reference: CandidateRef::Job(job_id),
            job: job_id,
        });
        self.schedule_aging(CandidateRef::Job(job_id), effective, base, ready_at);
    }

    /// Schedules the moment the candidate's effective priority rises above
    /// `keyed_effective` (one aging quantum later), unless it is already at
    /// the highest level.
    fn schedule_aging(
        &mut self,
        reference: CandidateRef,
        keyed_effective: u8,
        base: u8,
        ready_at: Instant,
    ) {
        if keyed_effective >= OutboundPriority::HIGHEST.get() {
            return;
        }
        let target = u64::from(keyed_effective) + 1;
        let base = u64::from(base);
        if target <= base {
            return; // defensive: effective can never drop below base
        }
        // Checked u128 arithmetic shared with `effective_priority`:
        // a quantum (or step multiple) that is not representable as a
        // delay, or whose wake-up instant overflows `Instant`, simply
        // schedules no wake-up instead of wrapping to a premature
        // promotion. Such quanta are centuries-scale; ordinary policies
        // are unaffected.
        let Some(delay) = aging_delay(target - base, self.aging.quantum) else {
            return;
        };
        let Some(at) = ready_at.checked_add(delay) else {
            return;
        };
        let job = match reference {
            CandidateRef::Job(job) => job,
            CandidateRef::Lane(lane) => {
                let Some(&(_, job)) = self.lanes.get(&lane).and_then(|state| state.pending.first())
                else {
                    return;
                };
                job
            }
        };
        self.aging_events.push(Reverse(AgingEvent { at, reference, job }));
    }

    /// Re-keys candidates whose aging deadline has passed, so that the
    /// candidate heap stays ordered without recomputing every job on every
    /// tick.
    fn promote_aging(&mut self, now: Instant) {
        while let Some(top) = self.aging_events.peek() {
            if top.0.at > now {
                break;
            }
            let AgingEvent { reference, job: ticket, .. } = self.aging_events.pop().unwrap().0;
            match reference {
                CandidateRef::Job(job_id) => {
                    let Some(job) = self.jobs.get(&job_id) else { continue };
                    if !job.in_candidate_heap {
                        continue; // granted, blocked or parked; its wake-up
                                  // is managed by its current structure
                    }
                    let effective = effective_priority(job, &self.aging, now);
                    if effective <= job.candidate_effective {
                        continue; // the event fired early (timing slop)
                    }
                    let sequence = job.sequence;
                    let base = job.meta.priority.get();
                    let ready_at = job.ready_at;
                    let job_struct = self.jobs.get_mut(&job_id).expect("job exists");
                    job_struct.candidate_effective = effective;
                    self.candidates.push(CandidateKey {
                        effective,
                        sequence,
                        reference: CandidateRef::Job(job_id),
                        job: job_id,
                    });
                    self.schedule_aging(reference, effective, base, ready_at);
                }
                CandidateRef::Lane(lane) => {
                    let Some(lane_state) = self.lanes.get_mut(&lane) else { continue };
                    if !lane_state.in_candidate_heap {
                        continue;
                    }
                    let Some(&(_, job_id)) = lane_state.pending.first() else { continue };
                    if ticket != job_id {
                        continue; // event from an earlier head, not this ticket
                    }
                    let Some(job) = self.jobs.get(&job_id) else { continue };
                    if job.not_before.is_some_and(|not_before| not_before > now) {
                        continue;
                    }
                    let effective = effective_priority(job, &self.aging, now);
                    if effective <= lane_state.candidate_effective {
                        // A newer key already schedules its next rise.
                        continue;
                    }
                    lane_state.candidate_effective = effective;
                    self.candidates.push(CandidateKey {
                        effective,
                        sequence: job.sequence,
                        reference: CandidateRef::Lane(lane),
                        job: job_id,
                    });
                    self.schedule_aging(
                        reference,
                        effective,
                        job.meta.priority.get(),
                        job.ready_at,
                    );
                }
            }
        }
    }

    /// Pushes the head of a free ordering lane into the candidate heap,
    /// unless it is already represented, delayed, or the lane is in flight.
    /// Stale heads are drained first; a lane left without pending jobs is
    /// removed.
    fn push_lane_head_candidate(&mut self, lane: OutboundLaneKey, now: Instant) {
        let (head_id, delayed, already_queued) = {
            let Some(lane_state) = self.lanes.get_mut(&lane) else { return };
            if !lane_state.has_capacity() {
                return;
            }
            if lane_state.in_blocked_heap {
                // The lane is already represented by a blocked-heap node;
                // pushing a candidate entry too would duplicate the lane
                // and double-account its cancellation. The blocked node
                // wakes the current head when it surfaces.
                return;
            }
            while let Some(&(_, job_id)) = lane_state.pending.first() {
                if self.jobs.contains_key(&job_id) {
                    break;
                }
                lane_state.pending.pop_first();
                lane_state.stale -= 1;
            }
            match lane_state.pending.first() {
                Some(&(_, job_id)) => {
                    let delayed = self.jobs.get(&job_id).is_some_and(|job| {
                        job.parked_in.is_some() || job.not_before.is_some_and(|nb| nb > now)
                    });
                    (Some(job_id), delayed, lane_state.in_candidate_heap)
                }
                None => (None, false, lane_state.in_candidate_heap),
            }
        };
        let Some(job_id) = head_id else {
            // No live pending head: remove the lane only when genuinely
            // idle. A bounded lane may still hold active permits whose
            // count must survive until their completions arrive (#346);
            // removing it would forget the bound and reset FIFO order.
            if self.lanes.get(&lane).is_some_and(LaneState::is_idle) {
                self.lanes.remove(&lane);
            }
            return;
        };
        if delayed || already_queued {
            return; // delayed head (promotion will push) or already queued
        }
        let Some(job) = self.jobs.get(&job_id) else {
            if self.lanes.get(&lane).is_some_and(LaneState::is_idle) {
                self.lanes.remove(&lane);
            }
            return;
        };
        let effective = effective_priority(job, &self.aging, now);
        let sequence = job.sequence;
        let base = job.meta.priority.get();
        let ready_at = job.ready_at;
        let lane_state = self.lanes.get_mut(&lane).expect("lane exists");
        lane_state.in_candidate_heap = true;
        lane_state.candidate_effective = effective;
        self.candidates.push(CandidateKey {
            effective,
            sequence,
            reference: CandidateRef::Lane(lane),
            job: job_id,
        });
        self.schedule_aging(CandidateRef::Lane(lane), effective, base, ready_at);
    }

    fn insert_lane_pending(
        &mut self,
        lane: OutboundLaneKey,
        job: JobId,
        inherited_order: Option<u64>,
        mode: OutboundLaneMode,
    ) -> u64 {
        let lane_state = self.lanes.entry(lane).or_insert_with(|| LaneState {
            origin: job,
            pending: BTreeSet::new(),
            mode,
            in_flight: None,
            in_flight_count: 0,
            next_order: 0,
            stale: 0,
            in_candidate_heap: false,
            in_blocked_heap: false,
            blocked_generation: 0,
            candidate_effective: 0,
        });
        debug_assert_eq!(lane_state.mode, mode, "a lane cannot change ordering mode");
        let order = match inherited_order {
            Some(order) => order,
            None => {
                // The per-lane counter wraps after 2^64 enqueues; rebase
                // the pending window densely to 0..len so that numeric key
                // order stays equal to FIFO order across the wrap. The
                // dense form cannot overflow (unlike a window shift by the
                // head order, which wraps when the head order is 0).
                if lane_state.next_order == 0 && !lane_state.pending.is_empty() {
                    let mut rebuilt = BTreeSet::new();
                    for (new_order, &(_, job_id)) in lane_state.pending.iter().enumerate() {
                        let new_order = new_order as u64;
                        rebuilt.insert((new_order, job_id));
                        if let Some(job_struct) = self.jobs.get_mut(&job_id) {
                            job_struct.lane_order = Some(new_order);
                        }
                    }
                    lane_state.pending = rebuilt;
                    lane_state.next_order = lane_state.pending.len() as u64;
                }
                let order = lane_state.next_order;
                lane_state.next_order = lane_state.next_order.wrapping_add(1);
                order
            }
        };
        lane_state.pending.insert((order, job));
        order
    }

    fn promote_delayed(&mut self, now: Instant) {
        while let Some(top) = self.delayed.peek() {
            if top.0.not_before > now {
                break;
            }
            let DelayedJob { job, .. } = self.delayed.pop().unwrap().0;
            let Some(meta) = self.jobs.get(&job).map(|job| job.meta.clone()) else {
                self.stale_delayed -= 1; // cancelled or superseded while delayed
                continue;
            };
            let job_struct = self.jobs.get_mut(&job).expect("job exists");
            job_struct.ready_at = now;
            job_struct.not_before = None;
            match meta.lane {
                Some(lane) => self.push_lane_head_candidate(lane, now),
                None => self.push_job_candidate(job, now),
            }
        }
    }

    /// Re-arms only the owner of a reservation affected by a refund. The
    /// reservation and its parked FIFO remain intact, so newer consumers
    /// cannot overtake a heavy owner merely because one debit disappeared.
    fn rearm_reservation_owner(&mut self, window: &WindowRef, now: Instant) {
        let Some((owner, ticket)) = self
            .reservations
            .get(window)
            .and_then(|reservation| reservation.owner.zip(reservation.owner_job))
        else {
            return;
        };
        // A dead owner must not wake a blocked successor on its old lane.
        if !self.jobs.contains_key(&ticket)
            || self.reservation_identity(owner.reference()) != Some(owner)
        {
            return;
        }
        match owner.reference() {
            CandidateRef::Job(job_id) => {
                let rearm = self.jobs.get_mut(&job_id).is_some_and(|job| {
                    if job.in_blocked_heap {
                        job.in_blocked_heap = false;
                        true
                    } else {
                        false
                    }
                });
                if rearm {
                    self.stale_blocked += 1;
                    self.push_job_candidate(job_id, now);
                }
            }
            CandidateRef::Lane(lane) => {
                let rearm = self.lanes.get_mut(&lane).is_some_and(|lane_state| {
                    let exact_head = lane_state
                        .pending
                        .iter()
                        .find(|(_, id)| self.jobs.contains_key(id))
                        .is_some_and(|(_, id)| *id == ticket);
                    if exact_head && lane_state.in_blocked_heap {
                        lane_state.in_blocked_heap = false;
                        lane_state.blocked_generation =
                            lane_state.blocked_generation.wrapping_add(1);
                        true
                    } else {
                        false
                    }
                });
                if rearm {
                    self.stale_blocked += 1;
                    self.push_lane_head_candidate(lane, now);
                }
            }
        }
    }

    /// Rechecks owners whose primary reservation is earlier in admission
    /// order than the refunded window. Recompute all constraints when
    /// a refund changes the candidate's available budget.
    fn rearm_foreign_reservation_owners(&mut self, refunded: &WindowRef, now: Instant) {
        let affected = |window: &WindowRef| {
            let Some(job) = self
                .reservations
                .get(window)
                .and_then(|reservation| reservation.owner_job)
                .and_then(|job| self.jobs.get(&job))
            else {
                return false;
            };
            job.reservation_owner.as_ref() == Some(window)
                && match refunded {
                    WindowRef::Global => false,
                    WindowRef::ClassGlobal(class) => job.meta.class == *class,
                    WindowRef::Chat(chat) => job.meta.scope.chat_key() == Some(chat),
                    WindowRef::ClassChat(chat, class) => {
                        job.meta.scope.chat_key() == Some(chat) && job.meta.class == *class
                    }
                }
        };
        let mut rearm = Vec::new();
        if !matches!(refunded, WindowRef::Global) && affected(&WindowRef::Global) {
            rearm.push(WindowRef::Global);
        }
        match refunded {
            WindowRef::Global | WindowRef::ClassGlobal(_) => {}
            WindowRef::Chat(_) => {
                // A chat debit is shared across classes. Only configured
                // class-global keys can hold a foreign owner here; there is
                // no backlog, blocked-heap or per-chat reservation scan.
                rearm.extend(
                    self.class_global_windows
                        .keys()
                        .copied()
                        .map(WindowRef::ClassGlobal)
                        .filter(affected),
                );
            }
            WindowRef::ClassChat(chat, class) => {
                rearm.extend(
                    [WindowRef::ClassGlobal(*class), WindowRef::Chat(chat.clone())]
                        .into_iter()
                        .filter(affected),
                );
            }
        }
        for window in rearm {
            self.rearm_reservation_owner(&window, now);
        }
    }

    /// Rebuilds the blocked heap when stale entries dominate, so that a
    /// hot latest-wins slot cannot grow the heap without bound while a
    /// long penalty or window keeps the slot blocked.
    fn compact_blocked_if_needed(&mut self) {
        if self.stale_blocked == 0 || self.stale_blocked * 2 < self.blocked.len() {
            return;
        }
        self.blocked = self
            .blocked
            .drain()
            .filter(|entry| blocked_node_alive(entry.0, &self.jobs, &self.lanes))
            .collect();
        self.stale_blocked = 0;
    }

    /// Whether a blocked node owns the exact current waiting state:
    /// job identity, blocked generation and, for lanes, origin and head.
    fn blocked_node_alive(&self, node: BlockedJob) -> bool {
        blocked_node_alive(node, &self.jobs, &self.lanes)
    }

    /// Wakes candidates whose blocked deadline has passed and re-inserts
    /// them (re-validating the reference: a lane entry wakes its current
    /// head, a dead job is skipped).
    fn promote_blocked(&mut self, now: Instant) {
        while let Some(top) = self.blocked.peek() {
            if top.0.permanent || top.0.until > now {
                break;
            }
            let node = self.blocked.pop().unwrap().0;
            // Use the same exact check as deadline selection, compaction
            // and rebuild. A stale node may not clear another ticket's flag.
            if !self.blocked_node_alive(node) {
                self.stale_blocked = self.stale_blocked.saturating_sub(1);
                continue;
            }
            match node.reference {
                CandidateRef::Job(job_id) => {
                    let job = self.jobs.get_mut(&job_id).expect("live blocked job exists");
                    job.in_blocked_heap = false;
                    self.push_job_candidate(job_id, now);
                }
                CandidateRef::Lane(lane) => {
                    self.lanes.get_mut(&lane).expect("live blocked lane exists").in_blocked_heap =
                        false;
                    self.push_lane_head_candidate(lane, now);
                }
            }
        }
    }

    /// Reinsert one live parked head if a due hold has no live
    /// promoted representative. This also runs after dispositions:
    /// consuming a debit can rearm a hold at the current instant.
    fn promote_due_reservation(
        &mut self,
        window: &WindowRef,
        now: Instant,
        promoted: &mut HashMap<WindowRef, (CandidateRef, JobId)>,
    ) {
        if self.reservation_active(window.clone(), now) {
            return;
        }
        // At natural expiry the active owner's entitlement has ended.
        // An exact owner parked behind another window cannot compete in
        // this pass. Retire only that expired owner link, preserving its
        // independent parked rank/age. The hold thereafter paces current
        // ranked peers, including head changes caused by aging or cancellation.
        let foreign_owner = self.reservations.get(window).and_then(|r| {
            let owner = r.owner?;
            let id = r.owner_job?;
            let job = self.jobs.get(&id)?;
            let foreign = job.parked_in.as_ref().is_some_and(|parked| parked != window);
            (foreign
                && job.reservation_owner.as_ref() == Some(window)
                && self.reservation_identity(owner.reference()) == Some(owner))
            .then_some(id)
        });
        if let Some(id) = foreign_owner {
            let reservation = self.reservations.get_mut(window).expect("expired hold exists");
            reservation.owner = None;
            reservation.owner_job = None;
            self.jobs.get_mut(&id).expect("live owner exists").reservation_owner = None;
        }
        if self.promoted_weight(window, promoted).is_some() {
            return;
        }
        promoted.remove(window);
        while let Some(reservation) = self.reservations.get_mut(window) {
            let Some(id) = reservation.queue.pop_front() else {
                self.reservations.remove(window);
                break;
            };
            if let Some(reference) = self.take_parked_job(window, id) {
                self.push_reference(reference, now);
                promoted.insert(window.clone(), (reference, id));
                if self.promoted_weight(window, promoted).is_some() {
                    break;
                }
                // A no-longer-eligible lane retains its ordinary wake-up,
                // but cannot obstruct other live parked tickets.
                promoted.remove(window);
            }
        }
    }

    fn promote_reservations(&mut self, now: Instant) -> HashMap<WindowRef, (CandidateRef, JobId)> {
        let mut promoted = HashMap::new();
        let expired: Vec<WindowRef> = self
            .reservations
            .iter()
            .filter(|(_, reservation)| reservation.until <= now)
            .map(|(window, _)| window.clone())
            .collect();
        for window in expired {
            self.promote_due_reservation(&window, now, &mut promoted);
        }
        promoted
    }

    fn parked_age_deadline(job: &Job, aging: &AgingPolicy) -> Option<Instant> {
        if job.parked_effective == OutboundPriority::HIGHEST.get() {
            return None;
        }
        let steps = u64::from(job.parked_effective) + 1 - u64::from(job.meta.priority.get());
        job.ready_at.checked_add(aging_delay(steps, aging.quantum)?)
    }

    fn park_job(&mut self, window: WindowRef, id: JobId, now: Instant) -> bool {
        let job = self.jobs.get_mut(&id).expect("parked job exists");
        let effective = effective_priority(job, &self.aging, now);
        job.parked_effective = effective;
        job.parked_in = Some(window.clone());
        let queue = &mut self.reservations.get_mut(&window).expect("hold exists").queue;
        let old_head = queue.iter().next().copied();
        queue.insert((Reverse(effective), job.sequence, id));
        let changed = old_head != queue.iter().next().copied();
        if let Some(at) = Self::parked_age_deadline(job, &self.aging) {
            self.parked_aging.insert((at, id));
        }
        changed
    }

    fn remove_parked_rank(&mut self, window: &WindowRef, id: JobId) {
        let job = &self.jobs[&id];
        self.reservations.get_mut(window).expect("hold exists").queue.remove((
            Reverse(job.parked_effective),
            job.sequence,
            id,
        ));
        if let Some(at) = Self::parked_age_deadline(job, &self.aging) {
            self.parked_aging.remove(&(at, id));
        }
    }

    fn parked_age_node_alive(&self, at: Instant, id: JobId) -> bool {
        self.jobs.get(&id).is_some_and(|job| {
            job.parked_in.is_some() && Self::parked_age_deadline(job, &self.aging) == Some(at)
        })
    }

    // Re-key only tickets with a due rise, not every parked peer or
    // every reservation on each grant. The clock may skip many quanta;
    // one event then computes the current effective priority directly.
    fn promote_parked_aging(&mut self, now: Instant) {
        let mut changed = HashSet::new();
        while let Some(&(at, id)) = self.parked_aging.first() {
            if at > now {
                break;
            }
            self.parked_aging.pop_first();
            if !self.parked_age_node_alive(at, id) {
                continue;
            }
            let Some(job) = self.jobs.get(&id) else { continue };
            let Some(window) = job.parked_in.clone() else { continue };
            let old = job.parked_effective;
            let effective = effective_priority(job, &self.aging, now);
            let sequence = job.sequence;
            let queue = &mut self.reservations.get_mut(&window).expect("parked hold exists").queue;
            let previous = queue.iter().next().copied();
            queue.remove((Reverse(old), sequence, id));
            queue.insert((Reverse(effective), sequence, id));
            if previous != queue.iter().next().copied() {
                changed.insert(window);
            }
            let job = self.jobs.get_mut(&id).expect("parked job exists");
            job.parked_effective = effective;
            if let Some(at) = Self::parked_age_deadline(job, &self.aging) {
                debug_assert!(at > now);
                self.parked_aging.insert((at, id));
            }
        }
        // Only a retired owner's hold follows its ranked peer. A live
        // reservation owner keeps its already-established capacity claim.
        for window in changed {
            self.rearm_retired_peer(&window, now, &HashMap::new());
        }
    }

    fn rearm_retired_peer(
        &mut self,
        window: &WindowRef,
        now: Instant,
        promoted: &HashMap<WindowRef, (CandidateRef, JobId)>,
    ) {
        if self
            .reservations
            .get(window)
            .is_some_and(|r| r.owner_job.is_none_or(|id| !self.jobs.contains_key(&id)))
            && self.promoted_weight(window, promoted).is_none()
        {
            self.rearm_reservations(std::slice::from_ref(window), now, promoted);
        }
    }

    /// Re-inserts a reference into the candidate heap: a lane reference
    /// wakes its current head (a cancelled head falls through to the next
    /// pending job of the lane).
    fn push_reference(&mut self, reference: CandidateRef, now: Instant) {
        match reference {
            CandidateRef::Job(job_id) => self.push_job_candidate(job_id, now),
            CandidateRef::Lane(lane) => self.push_lane_head_candidate(lane, now),
        }
    }

    /// Returns every ordinary and class-specific window applicable to a
    /// candidate. Keeping this list in one place prevents class windows from
    /// being accidentally skipped by reservations or re-arming.
    fn applicable_windows(&self, candidate: &Candidate) -> Vec<WindowRef> {
        let Some(job) = self.jobs.get(&candidate.job) else { return vec![WindowRef::Global] };
        let class = job.meta.class;
        match &candidate.scope {
            OutboundScope::Global | OutboundScope::Resource(_) => {
                vec![WindowRef::Global, WindowRef::ClassGlobal(class)]
            }
            OutboundScope::Chat(chat) | OutboundScope::ResourceInChat { chat, .. } => vec![
                WindowRef::Global,
                WindowRef::ClassGlobal(class),
                WindowRef::Chat(chat.clone()),
                WindowRef::ClassChat(chat.clone(), class),
            ],
        }
    }

    /// A promoted ticket still competes before the parked tail. A lane
    /// identity alone is insufficient: the pending head must be the exact
    /// ticket promoted in this pass.
    fn promoted_weight(
        &self,
        window: &WindowRef,
        promoted: &HashMap<WindowRef, (CandidateRef, JobId)>,
    ) -> Option<u32> {
        let &(reference, id) = promoted.get(window)?;
        let job = self.jobs.get(&id)?;
        let parked = job.parked_in.is_some();
        let (in_heap, can_start, exact_identity) = if parked {
            (false, false, false)
        } else {
            match reference {
                CandidateRef::Job(job_id) => (job.in_candidate_heap, true, job_id == id),
                CandidateRef::Lane(lane) => {
                    self.lanes.get(&lane).map_or((false, false, false), |state| {
                        let in_heap = state.in_candidate_heap;
                        // Preserve the short-circuit lookup of the live lane head.
                        let can_start = in_heap && state.has_capacity();
                        let exact_identity = can_start
                            && state
                                .pending
                                .iter()
                                .find(|(_, head)| self.jobs.contains_key(head))
                                .is_some_and(|(_, head)| *head == id);
                        (in_heap, can_start, exact_identity)
                    })
                }
            }
        };
        policy::live_promoted_weight(
            parked,
            in_heap,
            can_start,
            exact_identity,
            job.meta.weight.get(),
        )
    }

    /// After a grant consumed a window, extends the window's hold (if any)
    /// (or recomputes it after a refund) to when the next parked candidate
    /// fits, so the parked queue paces itself instead of being re-pushed.
    fn rearm_reservations(
        &mut self,
        windows: &[WindowRef],
        now: Instant,
        promoted: &HashMap<WindowRef, (CandidateRef, JobId)>,
    ) {
        for window in windows {
            let window = window.clone();
            let promoted_weight = self.promoted_weight(&window, promoted);
            let until = {
                let Some(reservation) = self.reservations.get(&window) else { continue };
                // A foreign refund can let the selected owner leave before
                // the old hold expires. If nobody remains to protect, retire
                // the hold rather than trapping the next new arrival.
                // Promotion is only a rearm input for a reservation that
                // independently remains live. An empty hold with no waiting
                // owner must retire, so the promoted candidate rechecks
                // every constraint rather than parking behind a dead owner.
                let queued = reservation.queue.len();
                // Preserve the old owner's lazy lookup for an empty queue.
                let owner_missing = queued == 0
                    && reservation.owner_job.is_none_or(|id| !self.jobs.contains_key(&id));
                if policy::retire_reservation(0, queued, owner_missing) {
                    self.reservations.remove(&window);
                    continue;
                }
                // Do not scan the parked queue while a live promotion wins.
                let parked_weight = if promoted_weight.is_none() {
                    reservation.queue.iter().find_map(|id| {
                        let job = self.jobs.get(id)?;
                        (job.parked_in.as_ref() == Some(&window)).then_some(job.meta.weight.get())
                    })
                } else {
                    None
                };
                let Some(weight) = policy::reservation_weight(promoted_weight, parked_weight)
                else {
                    continue; // stale entries are accounted for on promotion or
                              // compaction
                };
                match &window {
                    WindowRef::Global => self.global_windows.earliest_for(now, weight),
                    WindowRef::ClassGlobal(class) => self
                        .class_global_windows
                        .get(class)
                        .map_or(Some(now), |set| set.earliest_for(now, weight)),
                    WindowRef::Chat(chat) => self
                        .chat_window_sets
                        .get(chat)
                        .map_or(Some(now), |set| set.earliest_for(now, weight)),
                    WindowRef::ClassChat(chat, class) => self
                        .class_chat_window_sets
                        .get(&(chat.clone(), *class))
                        .map_or(Some(now), |set| set.earliest_for(now, weight)),
                }
            };
            let Some(until) = until else { continue };
            if let Some(reservation) = self.reservations.get_mut(&window) {
                reservation.until = until.max(now);
            }
        }
    }

    /// Rebuilds the delayed heap when stale entries dominate, so that a hot
    /// latest-wins key cannot grow the heap without bound.
    fn compact_delayed_if_needed(&mut self) {
        if self.stale_delayed == 0 || self.stale_delayed * 2 <= self.delayed.len() {
            return;
        }
        self.delayed =
            self.delayed.drain().filter(|node| self.jobs.contains_key(&node.0.job)).collect();
        self.stale_delayed = 0;
    }

    /// Whether a candidate-heap key is still the current key for its
    /// reference: the job/lane exists, the entry is the represented one,
    /// and its effective priority/sequence match the freshest keyed
    /// state. Distinct from mere reference liveness used for retention
    /// during compaction (#341).
    #[cfg(test)]
    fn candidate_key_is_current(&self, key: &CandidateKey) -> bool {
        match key.reference {
            CandidateRef::Job(job_id) => self.jobs.get(&job_id).is_some_and(|job| {
                job.in_candidate_heap
                    && key.job == job_id
                    && key.effective == job.candidate_effective
                    && job.sequence == key.sequence
            }),
            CandidateRef::Lane(lane) => self.lanes.get(&lane).is_some_and(|state| {
                state.in_candidate_heap
                    && key.effective == state.candidate_effective
                    && state.pending.iter().find(|(_, id)| self.jobs.contains_key(id)).is_some_and(
                        |&(_, id)| id == key.job && self.jobs[&id].sequence == key.sequence,
                    )
            }),
        }
    }

    /// Rebuilds the candidate heap when stale entries dominate.
    /// Retention stays liveness-based (preserving heap ordering and
    /// never discarding the only entry for a live reference); obsolete
    /// keys of live references are retained and re-keyed lazily at pop.
    /// The trigger counter resets to zero afterwards: retained obsolete
    /// keys are deliberately not recounted, because an exact recount
    /// could keep `stale * 2 > len` true forever when most retained
    /// keys are obsolete-but-live, defeating compaction amortization
    /// (every enqueue would rebuild the whole heap).
    fn compact_candidate_heap_if_needed(&mut self) {
        if self.stale_candidates == 0 || self.stale_candidates * 2 <= self.candidates.len() {
            return;
        }
        let mut live = BinaryHeap::new();
        for key in self.candidates.drain() {
            let alive = match key.reference {
                CandidateRef::Job(job_id) => self.jobs.contains_key(&job_id),
                CandidateRef::Lane(lane) => self.lanes.get(&lane).is_some_and(|state| {
                    state.in_candidate_heap
                        && self.jobs.contains_key(&key.job)
                        && state.pending.first().is_some_and(|&(_, id)| id == key.job)
                }),
            };
            if alive {
                live.push(key);
            }
        }
        self.stale_candidates = 0;
        self.candidates = live;
    }

    /// Rebuilds the lane pending sets when stale entries dominate, so that
    /// churn behind a live lane head cannot grow them without bound.
    fn compact_lanes_if_needed(&mut self) {
        for lane_state in self.lanes.values_mut() {
            if lane_state.stale * 2 > lane_state.pending.len() {
                lane_state.pending.retain(|&(_, id)| self.jobs.contains_key(&id));
                lane_state.stale = 0;
            }
        }
    }

    /// Drops an owner reservation when the candidate is blocked by a
    /// different window (or forever). A job owns at most one reservation, so
    /// the old parked FIFO must be released before a new owner is assigned.
    fn release_previous_reservation_if_changed(
        &mut self,
        candidate: &Candidate,
        next_window: Option<&WindowRef>,
        now: Instant,
    ) {
        let reference = self.reference_of(candidate);
        let previous_window =
            self.jobs.get(&candidate.job).and_then(|job| job.reservation_owner.clone());
        if previous_window.as_ref() == next_window {
            return;
        }
        let Some(previous_window) = previous_window else { return };
        self.release_reservation(&previous_window, reference, candidate.job, now);
        if let Some(job) = self.jobs.get_mut(&candidate.job) {
            if job.reservation_owner.as_ref() == Some(&previous_window) {
                job.reservation_owner = None;
            }
        }
    }

    /// Adds the candidate to the blocked heap and marks its current job or
    /// lane node as live. `BLOCKED_FOREVER_DELAY` is used for zero-capacity
    /// windows and is ignored by `next_deadline`.
    fn block_candidate(&mut self, candidate: &Candidate, until: Instant, permanent: bool) {
        let Some(job) = self.jobs.get(&candidate.job) else { return };
        let (generation, lane_origin) = if let Some(lane) = job.meta.lane {
            let lane_state = self.lanes.get_mut(&lane).expect("lane exists");
            lane_state.in_blocked_heap = true;
            lane_state.blocked_generation = lane_state.blocked_generation.wrapping_add(1);
            (lane_state.blocked_generation, Some(lane_state.origin))
        } else {
            let job = self.jobs.get_mut(&candidate.job).expect("job exists");
            job.in_blocked_heap = true;
            job.blocked_generation = job.blocked_generation.wrapping_add(1);
            (job.blocked_generation, None)
        };
        self.blocked.push(Reverse(BlockedJob {
            until,
            permanent,
            generation,
            reference: self.reference_of(candidate),
            lane_origin,
            job: candidate.job,
        }));
    }

    /// Grants every job that can be admitted at `now`.
    ///
    /// Arbitration is event-driven: candidates are popped from the
    /// persistent heap one at a time and either granted, parked in the
    /// blocked deadline heap (failed admission), or parked in a reserved
    /// window's queue (the window is held back for an older candidate).
    /// No full collect+sort pass happens per tick, so a rate-limited
    /// gradual drain stays near O(N log N) overall.
    pub(crate) fn grant_ready(&mut self, now: Instant) -> Vec<Grant> {
        self.promote_aging(now);
        self.promote_parked_aging(now);
        self.promote_delayed(now);
        self.promote_blocked(now);
        let mut promoted = self.promote_reservations(now);
        self.compact_lanes_if_needed();

        let mut grants = Vec::new();
        while let Some(candidate) = self.pop_candidate(now) {
            let windows = self.applicable_windows(&candidate);
            match self.admission(&candidate, now) {
                Admission::Pass => {
                    // Rearm AFTER the grant consumed the window: the
                    // parked candidate's deadline must be computed against
                    // the fresh debit, otherwise the reservation hold
                    // expires early and lighter/newer traffic can overtake
                    // the blocked heavy candidate.
                    // Capture the applicable window identity BEFORE
                    // granting: `grant` removes the job, so a lookup
                    // afterwards can no longer tell which per-chat or
                    // class-specific windows applied (#343). The rearm
                    // deadlines themselves are computed after the debit.
                    let job = candidate.job;
                    let correlation_id = self.jobs.get(&job).and_then(|job| job.correlation_id);
                    self.grant(candidate, now);
                    self.rearm_reservations(&windows, now, &promoted);
                    grants.push(Grant { job, correlation_id });
                }
                Admission::Blocked { until, reserve } => {
                    self.release_previous_reservation_if_changed(&candidate, reserve.as_ref(), now);
                    let reference = self.reference_of(&candidate);
                    if let Some(window) = reserve {
                        let owner = self.reservation_identity(reference);
                        let reservation =
                            self.reservations.entry(window.clone()).or_insert_with(|| {
                                Reservation {
                                    owner: None,
                                    owner_job: None,
                                    until,
                                    queue: ParkedQueue::default(),
                                }
                            });
                        if until > reservation.until || reservation.owner.is_none() {
                            reservation.until = until;
                            reservation.owner = owner;
                            reservation.owner_job = Some(candidate.job);
                            if let Some(job) = self.jobs.get_mut(&candidate.job) {
                                job.reservation_owner = Some(window.clone());
                            }
                        }
                    }
                    self.block_candidate(&candidate, until, false);
                }
                Admission::BlockedForever => {
                    self.release_previous_reservation_if_changed(&candidate, None, now);
                    self.block_candidate(&candidate, now + BLOCKED_FOREVER_DELAY, true);
                }
                Admission::Reserved => {
                    let window = self.reservation_window(&candidate, now);
                    if self.reservations.contains_key(&window) {
                        if self.jobs[&candidate.job].parked_in.is_some() {
                            continue;
                        }
                        let was_promoted =
                            promoted.get(&window).is_some_and(|(_, id)| *id == candidate.job);
                        if self.park_job(window.clone(), candidate.job, now) || was_promoted {
                            self.rearm_retired_peer(&window, now, &promoted);
                        }
                    } else {
                        // Defensive: no reservation found, keep the
                        // candidate alive by re-inserting it.
                        self.push_candidate(candidate, now);
                    }
                }
            }
            // Only touched windows can lose a promoted ticket or
            // change debit here. Offer a newly due head before the
            // next arbitration, including when a head blocks elsewhere.
            // A live promotion or future hold remains intact.
            for window in &windows {
                self.promote_due_reservation(window, now, &mut promoted);
            }
        }
        self.prune_expired_penalties(now);
        self.prune_retained_history(now);
        self.prune_idle_chat_windows(now);
        grants
    }

    /// Pops the best live candidate from the persistent heap, re-keying
    /// entries whose effective priority grew or whose lane head changed.
    fn pop_candidate(&mut self, now: Instant) -> Option<Candidate> {
        loop {
            let key = self.candidates.pop()?;
            match key.reference {
                CandidateRef::Job(job_id) => {
                    let (weight, scope) = {
                        let Some(job) = self.jobs.get(&job_id) else {
                            self.stale_candidates += 1;
                            continue;
                        };
                        if !job.in_candidate_heap
                            || key.job != job_id
                            || key.effective != job.candidate_effective
                            || key.sequence != job.sequence
                        {
                            // No stale key can supply another representation.
                            self.stale_candidates += 1;
                            continue;
                        }
                        (job.meta.weight, job.meta.scope.clone())
                    };
                    self.jobs.get_mut(&job_id).expect("job exists").in_candidate_heap = false;
                    return Some(Candidate { job: job_id, weight, scope });
                }
                CandidateRef::Lane(lane) => {
                    let outcome = {
                        let Some(lane_state) = self.lanes.get_mut(&lane) else {
                            self.stale_candidates += 1;
                            continue;
                        };
                        if !lane_state.in_candidate_heap
                            || key.effective != lane_state.candidate_effective
                            || lane_state.pending.first().is_none_or(|&(_, id)| id != key.job)
                        {
                            // An obsolete rank or ticket cannot clear the
                            // current lane representative.
                            self.stale_candidates += 1;
                            continue;
                        }
                        lane_state.in_candidate_heap = false;
                        if !lane_state.has_capacity() {
                            continue;
                        }
                        while let Some(&(_, job_id)) = lane_state.pending.first() {
                            if self.jobs.contains_key(&job_id) {
                                break;
                            }
                            lane_state.pending.pop_first();
                            lane_state.stale -= 1;
                        }
                        match lane_state.pending.first() {
                            Some(&(_, job_id)) => match self.jobs.get(&job_id) {
                                Some(job)
                                    if job.parked_in.is_none() && job.not_before.is_none() =>
                                {
                                    let effective = effective_priority(job, &self.aging, now);
                                    // Re-key when the key does not match the
                                    // current head: the head may have been
                                    // replaced with a different priority
                                    // (effective) or a different sequence.
                                    let stale_key =
                                        effective != key.effective || job.sequence != key.sequence;
                                    (
                                        Some((job_id, job.meta.weight, job.meta.scope.clone())),
                                        stale_key,
                                    )
                                }
                                _ => (None, false), // dead or delayed head
                            },
                            None => (None, false), // empty lane: removed below
                        }
                    };
                    let Some((job_id, weight, scope)) = outcome.0 else {
                        // no grantable head: drop the lane if it is empty
                        // and free
                        if self.lanes.get(&lane).is_some_and(LaneState::is_idle) {
                            self.lanes.remove(&lane);
                        }
                        continue;
                    };
                    if outcome.1 {
                        // the head changed (replacement or cancellation):
                        // re-key with the fresh effective and sequence
                        self.push_lane_head_candidate(lane, now);
                        continue;
                    }
                    return Some(Candidate { job: job_id, weight, scope });
                }
            }
        }
    }

    /// Re-inserts a candidate into the persistent heap (used by the
    /// defensive reservation path).
    fn push_candidate(&mut self, candidate: Candidate, now: Instant) {
        let Some(job) = self.jobs.get(&candidate.job) else { return };
        match job.meta.lane {
            Some(lane) => self.push_lane_head_candidate(lane, now),
            None => self.push_job_candidate(candidate.job, now),
        }
    }

    /// The heap reference that represents this candidate.
    fn reference_of(&self, candidate: &Candidate) -> CandidateRef {
        self.jobs
            .get(&candidate.job)
            .and_then(|job| job.meta.lane)
            .map(CandidateRef::Lane)
            .unwrap_or(CandidateRef::Job(candidate.job))
    }

    /// The window whose *active* reservation parks this candidate. An
    /// expired-but-retained reservation (its queue is being drained) must
    /// not capture candidates: the `Reserved` verdict was produced by an
    /// active hold, and the candidate joins that hold.
    fn reservation_window(&self, candidate: &Candidate, now: Instant) -> WindowRef {
        // Mirror admission's verdict exactly (#343): the first active
        // reservation that is not this candidate's own. Selecting an
        // owned reservation here would park the owner in its own queue.
        self.applicable_windows(candidate)
            .into_iter()
            .find(|window| {
                self.reservation_active(window.clone(), now)
                    && !self.reservation_owner_is(candidate, window)
            })
            .expect("reserved candidate must have an active non-owned window")
    }

    /// Admission check: penalties, window capacity and reservations. A
    /// candidate that does not fit a window reserves that window so that
    /// lighter traffic cannot starve it; candidates of a reserved window
    /// are parked.
    fn reservation_active(&self, window: WindowRef, now: Instant) -> bool {
        self.reservations.get(&window).is_some_and(|reservation| reservation.until > now)
    }

    fn admission(&mut self, candidate: &Candidate, now: Instant) -> Admission {
        let weight = candidate.weight.get();
        for window in self.applicable_windows(candidate) {
            if self.reservation_active(window.clone(), now)
                && !self.reservation_owner_is(candidate, &window)
            {
                return Admission::Reserved;
            }
        }
        let class =
            self.jobs.get(&candidate.job).map(|job| job.meta.class).expect("candidate job exists");
        let mut until = now;
        let mut reserve = None;

        if self.penalty_active(PenaltyKey::Global, now) {
            until = until.max(self.penalties[&PenaltyKey::Global]);
        }
        if !self.global_windows.can_consume(now, weight) {
            let Some(window_until) = self.global_windows.earliest_for(now, weight) else {
                return Admission::BlockedForever;
            };
            reserve = Some((WindowRef::Global, window_until));
        }
        if let Some(windows) = self.class_global_windows.get_mut(&class) {
            if !windows.can_consume(now, weight) {
                let Some(window_until) = windows.earliest_for(now, weight) else {
                    return Admission::BlockedForever;
                };
                if reserve.is_none() {
                    reserve = Some((WindowRef::ClassGlobal(class), window_until));
                }
            }
        }
        if let OutboundScope::Resource(resource) | OutboundScope::ResourceInChat { resource, .. } =
            &candidate.scope
        {
            if let Some(&deadline) = self.penalties.get(&PenaltyKey::Resource(resource.clone())) {
                until = until.max(deadline);
            }
        }
        if let Some(chat) = candidate.scope.chat_key() {
            if self.penalty_active(PenaltyKey::Chat(chat.clone()), now) {
                until = until.max(self.penalties[&PenaltyKey::Chat(chat.clone())]);
            }
            // Allocate a ledger only on a grant. For an empty ledger
            // weight preflight has already checked all positive capacities.
            if let Some(windows) = self.chat_window_sets.get_mut(chat) {
                if !windows.can_consume(now, weight) {
                    let Some(release) = windows.earliest_for(now, weight) else {
                        return Admission::BlockedForever;
                    };
                    reserve.get_or_insert_with(|| (WindowRef::Chat(chat.clone()), release));
                }
            } else if self.chat_limits.iter().any(|limit| {
                limit.capacity == 0 && chat_window_applies(limit.kind, chat.window_chat_kind())
            }) {
                return Admission::BlockedForever;
            }
            if let Some(windows) = self.class_chat_window_sets.get_mut(&(chat.clone(), class)) {
                if !windows.can_consume(now, weight) {
                    let Some(release) = windows.earliest_for(now, weight) else {
                        return Admission::BlockedForever;
                    };
                    reserve.get_or_insert_with(|| {
                        (WindowRef::ClassChat(chat.clone(), class), release)
                    });
                }
            } else if self
                .class_limits
                .chat
                .iter()
                .any(|limit| limit.class == class && limit.capacity == 0)
            {
                return Admission::BlockedForever;
            }
        }
        // The first failing window owns only its own wait. On release,
        // recheck every constraint, including any longer scoped penalty.
        // Keeping the owner asleep past release would also leave it unable
        // to observe a refund of a narrower window.
        if let Some((window, release)) = reserve {
            Admission::Blocked { until: release, reserve: Some(window) }
        } else if until > now {
            Admission::Blocked { until, reserve: None }
        } else {
            Admission::Pass
        }
    }

    fn penalty_active(&self, key: PenaltyKey, now: Instant) -> bool {
        self.penalties.get(&key).is_some_and(|&until| now < until)
    }

    fn reservation_identity(&self, reference: CandidateRef) -> Option<ReservationOwner> {
        match reference {
            CandidateRef::Job(job) => Some(ReservationOwner::Job(job)),
            CandidateRef::Lane(lane) => {
                self.lanes.get(&lane).map(|state| ReservationOwner::Lane(lane, state.origin))
            }
        }
    }

    fn reservation_owner_is(&self, candidate: &Candidate, window: &WindowRef) -> bool {
        let Some(owner) = self.reservation_identity(self.reference_of(candidate)) else {
            return false;
        };
        self.reservations.get(window).is_some_and(|reservation| {
            policy::owns_reservation(
                reservation.owner == Some(owner),
                reservation.owner_job == Some(candidate.job),
            )
        })
    }

    fn grant(&mut self, candidate: Candidate, now: Instant) {
        let job = self.jobs.remove(&candidate.job).expect("candidate job exists");
        self.remove_coalesce_entry(candidate.job, job.coalesce_key);
        if let Some(lane) = job.meta.lane {
            let lane_state = self.lanes.get_mut(&lane).expect("lane exists");
            let head =
                lane_state.pending.pop_first().expect("the lane head is queued when granted");
            debug_assert_eq!(head.1, candidate.job, "only the lane head is granted");
            if matches!(lane_state.mode, OutboundLaneMode::BoundedOrderedStart(_)) {
                debug_assert!(lane_state.has_capacity(), "bounded lane is at capacity");
            } else {
                debug_assert!(lane_state.in_flight.is_none(), "a lane is admitted only when free");
                lane_state.in_flight = Some(candidate.job);
            }
            lane_state.in_flight_count += 1;
        }
        self.global_windows.consume(now, job.meta.weight.get(), candidate.job);
        if let Some(windows) = self.class_global_windows.get_mut(&job.meta.class) {
            windows.consume(now, job.meta.weight.get(), candidate.job);
        }
        if let Some(chat) = job.meta.scope.chat_key() {
            if self
                .chat_limits
                .iter()
                .any(|limit| chat_window_applies(limit.kind, chat.window_chat_kind()))
            {
                let windows = self
                    .chat_window_sets
                    .entry(chat.clone())
                    .or_insert_with(|| WindowSet::new(&self.chat_limits, chat.window_chat_kind()));
                windows.consume(now, job.meta.weight.get(), candidate.job);
                windows.note_cleanup(&mut self.next_chat_prune);
            }
            if self.class_limits.chat.iter().any(|limit| limit.class == job.meta.class) {
                let windows = self
                    .class_chat_window_sets
                    .entry((chat.clone(), job.meta.class))
                    .or_insert_with(|| {
                        WindowSet::new_class(&self.class_limits.chat, job.meta.class)
                    });
                windows.consume(now, job.meta.weight.get(), candidate.job);
                windows.note_cleanup(&mut self.next_chat_prune);
            }
        }
        self.in_flight.insert(
            candidate.job,
            InFlight {
                lane: job.meta.lane,
                scope: job.meta.scope,
                class: job.meta.class,
                weight: job.meta.weight.get(),
            },
        );
        if let Some(lane) = job.meta.lane {
            let should_rearm = self.lanes.get(&lane).is_some_and(|state| {
                matches!(state.mode, OutboundLaneMode::BoundedOrderedStart(_))
                    && state.has_capacity()
                    && !state.pending.is_empty()
            });
            if should_rearm {
                self.push_lane_head_candidate(lane, now);
            }
        }
    }

    /// Confirms that an ordered-start job has begun executing. This releases
    /// its lane, but keeps the job in the global in-flight map until completion
    /// so rate accounting and the permit lifecycle remain per-request.
    pub(crate) fn start(&mut self, job: JobId, now: Instant) {
        let Some(lane) = self.in_flight.get(&job).and_then(|in_flight| in_flight.lane) else {
            return;
        };
        let release = self.lanes.get_mut(&lane).is_some_and(|state| {
            if state.mode != OutboundLaneMode::OrderedStart || state.in_flight != Some(job) {
                return false;
            }
            state.in_flight = None;
            state.in_flight_count = 0;
            true
        });
        if !release {
            return;
        }
        let has_pending = self.lanes.get(&lane).is_some_and(|state| !state.pending.is_empty());
        if has_pending {
            self.push_lane_head_candidate(lane, now);
        } else {
            self.lanes.remove(&lane);
        }
    }

    /// Finishes a granted job and releases its lane exactly once (a repeated
    /// completion is a no-op). A `RetryAfter` completion penalizes the
    /// reported scope until `penalty_observed_at + duration`: the deadline
    /// is anchored at the moment the CALLER observed the error (the legacy
    /// worker freezes until the absolute `until` computed at the error
    /// site), so a completion processed late by the actor cannot extend a
    /// freeze — a freeze whose deadline already passed is a no-op.
    pub(crate) fn complete(
        &mut self,
        job: JobId,
        completion: OutboundCompletion,
        now: Instant,
        penalty_observed_at: Instant,
    ) {
        let Some(in_flight) = self.in_flight.remove(&job) else { return };
        let refund = matches!(&completion, OutboundCompletion::NoRequest);
        if let Some(lane) = in_flight.lane {
            let released = self.lanes.get_mut(&lane).is_some_and(|state| {
                if matches!(state.mode, OutboundLaneMode::BoundedOrderedStart(_)) {
                    if state.in_flight_count == 0 {
                        return false;
                    }
                    state.in_flight_count -= 1;
                } else {
                    if state.in_flight != Some(job) {
                        return false;
                    }
                    state.in_flight = None;
                    state.in_flight_count = 0;
                }
                true
            });
            if released {
                let has_pending =
                    self.lanes.get(&lane).is_some_and(|state| !state.pending.is_empty());
                if has_pending {
                    self.push_lane_head_candidate(lane, now);
                } else if self.lanes.get(&lane).is_some_and(LaneState::is_idle) {
                    self.lanes.remove(&lane);
                }
            } else if self.lanes.get(&lane).is_some_and(LaneState::is_idle) {
                // OrderedStart may have released the lane before this
                // completion; no future enqueue needs this empty state.
                self.lanes.remove(&lane);
            }
        }
        if refund {
            self.promote_parked_aging(now);
            let mut refunded_windows = Vec::new();
            if self.global_windows.refund(now, job, in_flight.weight) {
                refunded_windows.push(WindowRef::Global);
            }
            if self
                .class_global_windows
                .get_mut(&in_flight.class)
                .is_some_and(|windows| windows.refund(now, job, in_flight.weight))
            {
                refunded_windows.push(WindowRef::ClassGlobal(in_flight.class));
            }
            if let Some(chat) = in_flight.scope.chat_key() {
                let remove_chat_window =
                    self.chat_window_sets.get_mut(chat).is_some_and(|windows| {
                        let refunded = windows.refund(now, job, in_flight.weight);
                        if refunded {
                            refunded_windows.push(WindowRef::Chat(chat.clone()));
                        }
                        if refunded {
                            windows.note_cleanup(&mut self.next_chat_prune);
                        }
                        windows.is_idle(now)
                    });
                if remove_chat_window {
                    self.chat_window_sets.remove(chat);
                }
                let remove_class_chat_window = self
                    .class_chat_window_sets
                    .get_mut(&(chat.clone(), in_flight.class))
                    .is_some_and(|windows| {
                        let refunded = windows.refund(now, job, in_flight.weight);
                        if refunded {
                            refunded_windows
                                .push(WindowRef::ClassChat(chat.clone(), in_flight.class));
                        }
                        if refunded {
                            windows.note_cleanup(&mut self.next_chat_prune);
                        }
                        windows.is_idle(now)
                    });
                if remove_class_chat_window {
                    self.class_chat_window_sets.remove(&(chat.clone(), in_flight.class));
                }
            }
            for window in refunded_windows {
                // A refund invalidates only the deadline derived from this
                // window. Keep its reservation and parked FIFO intact, and
                // wake its owner ahead of newer consumers. Once that job
                // is no longer waiting, recalculate the first live ticket's
                // deadline without releasing or reshuffling its FIFO.
                self.rearm_reservation_owner(&window, now);
                self.rearm_foreign_reservation_owners(&window, now);
                if self.reservations.get(&window).is_some_and(|reservation| {
                    reservation.owner_job.is_none_or(|id| !self.jobs.contains_key(&id))
                }) {
                    self.rearm_reservations(std::slice::from_ref(&window), now, &HashMap::new());
                }
            }
        }
        if let OutboundCompletion::RetryAfter { scope, duration } = completion {
            if !duration.is_zero() {
                self.penalize(scope, saturating_add_instant(penalty_observed_at, duration));
            }
        }
    }

    /// Penalizes a scope until `until`, extending an existing penalty only
    /// when the new deadline is later (max(old, new)).
    pub(crate) fn global_limits(&self) -> &[WindowLimit] {
        &self.global_limits
    }

    pub(crate) fn chat_limits(&self) -> &[WindowLimit] {
        &self.chat_limits
    }

    pub(crate) fn class_limits(&self) -> &OutboundClassLimits {
        &self.class_limits
    }

    #[cfg(test)]
    pub(super) fn set_next_job_id_for_test(&mut self, next: u64) {
        self.next_job_id = next;
    }

    /// A point-in-time view of the queue state.
    pub(crate) fn snapshot(&self) -> OutboundSnapshot {
        OutboundSnapshot {
            pending: self.jobs.len(),
            in_flight: self.in_flight.len(),
            blocked: self.blocked.len(),
            delayed: self.delayed.len(),
            candidates: self.candidates.len(),
            reservations: self.reservations.len(),
        }
    }

    /// Replaces the rate windows, keeping the already debited grant
    /// history: `set_limits` changes the limits, it does not reset the
    /// rate budget (a grant is never refunded, so a same-value update must
    /// not enable a fresh burst). Every pending job must still fit the new
    /// windows, otherwise the update is rejected as a whole. Blocked and
    /// parked candidates are re-armed because their deadlines were derived
    /// from the old windows.
    pub(crate) fn set_limits(
        &mut self,
        limits: OutboundLimits,
        now: Instant,
    ) -> Result<(), SchedulerConfigError> {
        validate_window_durations(
            limits.global.iter().chain(limits.chat.iter()).map(|window| window.window),
            now,
        )?;
        // Global windows apply to every request regardless of its chat
        // kind (mirrors `SchedulerState::new`): a kind-specific global
        // window would be silently filtered out for one kind.
        if limits.global.iter().any(|window| window.kind != WindowChatKind::Any) {
            return Err(SchedulerConfigError::KindSpecificGlobalWindow);
        }
        // A pending job that does not fit any new window could never be
        // granted (weight > capacity): the admission pass would stall it
        // forever or trip the consume debug assertion. Reject the update
        // as a whole.
        for job in self.jobs.values() {
            if let Some(capacity) = first_unfittable_capacity(
                &limits.global,
                &[],
                &limits.chat,
                &[],
                &job.meta.scope,
                job.meta.class,
                job.meta.weight.get(),
            ) {
                return Err(SchedulerConfigError::PendingWeightExceedsWindow {
                    scope: job.meta.scope.clone(),
                    weight: job.meta.weight.get(),
                    capacity,
                });
            }
        }

        // Reconfigure in place so temporary removal cannot discard
        // unexpired debits. Empty sets retain history without imposing a
        // limit; no requests granted in their absence are charged to them.
        self.global_limits = limits.global;
        self.global_windows
            .reconfigure(WindowSet::new(&self.global_limits, WindowChatKind::Any), now);
        self.chat_limits = limits.chat;
        let chat_limits = &self.chat_limits;
        self.chat_window_sets.retain(|chat, set| {
            set.reconfigure(WindowSet::new(chat_limits, chat.window_chat_kind()), now);
            set.has_events()
        });
        self.next_chat_prune = Some(now);
        self.update_retained_prune();

        self.rearm_blocked_and_parked(now);
        Ok(())
    }

    /// Re-inserts every blocked and parked candidate into the candidate
    /// heap. Called when the limits change: the old `until` deadlines were
    /// computed from the previous windows and are meaningless now.
    fn rearm_blocked_and_parked(&mut self, now: Instant) {
        // Retire both sides before rearming. A reservation's owner may
        // now be a candidate rather than a live blocked/parked entry.
        let reservations = std::mem::take(&mut self.reservations);
        for (window, reservation) in &reservations {
            let live_reference = reservation.owner.and_then(|owner| {
                let reference = owner.reference();
                (self.reservation_identity(reference) == Some(owner)).then_some(reference)
            });
            let job = match live_reference {
                Some(CandidateRef::Job(job)) => Some(job),
                Some(CandidateRef::Lane(lane)) => self.lanes.get(&lane).and_then(|state| {
                    state.pending.iter().find_map(|&(_, job)| {
                        self.jobs
                            .get(&job)
                            .filter(|entry| entry.reservation_owner.as_ref() == Some(window))
                            .map(|_| job)
                    })
                }),
                None => None,
            };
            if let Some(entry) = job.and_then(|job| self.jobs.get_mut(&job)) {
                if entry.reservation_owner.as_ref() == Some(window) {
                    entry.reservation_owner = None;
                }
            }
        }
        let blocked = std::mem::take(&mut self.blocked);
        self.stale_blocked = 0;
        for entry in blocked {
            // Old wake nodes are not another location of a live ticket.
            // In particular, a refunded owner may now be parked elsewhere.
            if self.blocked_node_alive(entry.0) {
                self.rearm_reference(entry.0.reference, now);
            }
        }
        for (window, mut reservation) in reservations {
            while let Some(job) = reservation.queue.pop_front() {
                if let Some(reference) = self.take_parked_job(&window, job) {
                    self.rearm_reference(reference, now);
                }
            }
        }
        // Every reservation has been drained. No parked deadline survives
        // a limits rebuild; subsequent admission installs new exact ranks.
        self.parked_aging.clear();
    }

    /// Re-inserts one candidate reference after its live blocked node or
    /// exact parked ticket was removed.
    fn rearm_reference(&mut self, reference: CandidateRef, now: Instant) {
        match reference {
            CandidateRef::Job(job_id) => {
                if let Some(job) = self.jobs.get_mut(&job_id) {
                    debug_assert!(job.parked_in.is_none());
                    job.in_blocked_heap = false;
                    job.reservation_owner = None;
                    self.push_job_candidate(job_id, now);
                }
            }
            CandidateRef::Lane(lane) => {
                if let Some(lane_state) = self.lanes.get_mut(&lane) {
                    lane_state.in_blocked_heap = false;
                }
                self.push_lane_head_candidate(lane, now);
            }
        }
    }

    /// Replaces class-specific windows while carrying over their debited
    /// history and re-arming blocked candidates.
    pub(crate) fn set_class_limits(
        &mut self,
        limits: OutboundClassLimits,
        now: Instant,
    ) -> Result<(), SchedulerConfigError> {
        validate_window_durations(
            limits.global.iter().chain(limits.chat.iter()).map(|window| window.window),
            now,
        )?;
        for job in self.jobs.values() {
            if let Some(capacity) = first_unfittable_capacity(
                &[],
                &limits.global,
                &[],
                &limits.chat,
                &job.meta.scope,
                job.meta.class,
                job.meta.weight.get(),
            ) {
                return Err(SchedulerConfigError::PendingWeightExceedsWindow {
                    scope: job.meta.scope.clone(),
                    weight: job.meta.weight.get(),
                    capacity,
                });
            }
        }

        self.class_limits = limits.clone();
        let mut next = class_window_sets(&limits.global);
        for (class, mut set) in std::mem::take(&mut self.class_global_windows) {
            let active = next.remove(&class).unwrap_or_else(|| WindowSet::new_class(&[], class));
            set.reconfigure(active, now);
            if set.has_active_windows() || set.has_events() {
                next.insert(class, set);
            }
        }
        self.class_global_windows = next;
        self.class_chat_window_sets.retain(|(_, class), set| {
            set.reconfigure(WindowSet::new_class(&limits.chat, *class), now);
            set.has_events()
        });
        self.next_chat_prune = Some(now);
        self.update_retained_prune();
        self.rearm_blocked_and_parked(now);
        Ok(())
    }

    pub(crate) fn penalize(&mut self, scope: OutboundScope, until: Instant) {
        let key = match scope {
            OutboundScope::Global => PenaltyKey::Global,
            OutboundScope::Chat(chat) => PenaltyKey::Chat(chat),
            OutboundScope::Resource(resource) | OutboundScope::ResourceInChat { resource, .. } => {
                PenaltyKey::Resource(resource)
            }
        };
        let entry = self.penalties.entry(key).or_insert(until);
        if until > *entry {
            *entry = until;
        }
    }

    fn prune_expired_penalties(&mut self, now: Instant) {
        self.penalties.retain(|_, until| *until > now);
    }

    fn update_retained_prune(&mut self) {
        self.next_retained_prune = std::iter::once(&self.global_windows)
            .chain(self.class_global_windows.values())
            .chain(self.chat_window_sets.values())
            .chain(self.class_chat_window_sets.values())
            .filter_map(WindowSet::next_retained_expiry)
            .min();
    }

    fn prune_retained_history(&mut self, now: Instant) {
        if self.next_retained_prune.is_none_or(|at| at > now) {
            return;
        }
        self.global_windows.prune_retained(now);
        self.class_global_windows.retain(|_, set| {
            set.prune_retained(now);
            set.has_active_windows() || set.has_events()
        });
        self.chat_window_sets.retain(|_, set| !set.is_idle(now));
        self.class_chat_window_sets.retain(|_, set| !set.is_idle(now));
        self.update_retained_prune();
    }

    fn prune_idle_chat_windows(&mut self, now: Instant) {
        if self.next_chat_prune.is_none_or(|at| at > now) {
            return;
        }
        let mut next = None;
        let mut keep = |set: &mut WindowSet| {
            if set.is_idle(now) {
                return false;
            }
            set.note_cleanup(&mut next);
            true
        };
        self.chat_window_sets.retain(|_, set| keep(set));
        self.class_chat_window_sets.retain(|_, set| keep(set));
        self.next_chat_prune = next;
    }

    /// The earliest moment at which something may become grantable: the
    /// next delayed promotion, the next blocked candidate wake-up, or the
    /// next reservation release. Stale heap heads are dropped before the
    /// deadlines are read.
    pub(crate) fn next_deadline(&mut self, now: Instant) -> SchedulerWakeup {
        while let Some(top) = self.delayed.peek() {
            if self.jobs.contains_key(&top.0.job) {
                break;
            }
            self.delayed.pop();
            self.stale_delayed -= 1;
        }
        while let Some(top) = self.blocked.peek() {
            if self.blocked_node_alive(top.0) {
                break;
            }
            self.blocked.pop();
            self.stale_blocked = self.stale_blocked.saturating_sub(1);
        }
        // drop aging events whose reference is no longer a candidate (it
        // was granted, blocked or parked; its wake-up is managed elsewhere)
        while let Some(top) = self.aging_events.peek() {
            let active = match top.0.reference {
                CandidateRef::Job(job_id) => {
                    self.jobs.get(&job_id).is_some_and(|job| job.in_candidate_heap)
                }
                CandidateRef::Lane(lane) => self.lanes.get(&lane).is_some_and(|lane| {
                    lane.in_candidate_heap
                        && lane.pending.first().is_some_and(|&(_, id)| id == top.0.job)
                }),
            };
            if active {
                break;
            }
            self.aging_events.pop();
        }

        while let Some(&(at, id)) = self.parked_aging.first() {
            if self.parked_age_node_alive(at, id) {
                break;
            }
            self.parked_aging.pop_first();
        }

        let mut earliest: Option<Instant> = None;
        let mut consider = |candidate: Instant| {
            earliest = Some(match earliest {
                Some(current) => current.min(candidate),
                None => candidate,
            });
        };
        if let Some(top) = self.delayed.peek() {
            consider(top.0.not_before);
        }
        if let Some(top) = self.blocked.peek().filter(|top| !top.0.permanent) {
            consider(top.0.until);
        }
        if let Some(top) = self.aging_events.peek() {
            consider(top.0.at);
        }
        if let Some(at) = self.next_retained_prune {
            consider(at);
        }
        if let Some(&(at, _)) = self.parked_aging.first() {
            consider(at);
        }
        // Expired reservations with queued jobs are pending promotion
        // work right now (audit B3-D01): they must wake immediately so
        // the actor runs the next promote tick instead of sleeping
        // until an aging/delayed deadline or an external event.
        // Empty/stale reservations are cleaned by that tick's
        // `promote_reservations`, so this cannot spin.
        for reservation in self.reservations.values() {
            consider(reservation.until);
        }
        match earliest {
            Some(at) if at <= now => SchedulerWakeup::Immediate,
            Some(at) => SchedulerWakeup::At(at),
            None => SchedulerWakeup::ExternalEvent,
        }
    }
}

/// Free variant of [`SchedulerState::blocked_node_alive`] usable inside
/// closures that borrow disjoint scheduler fields.
fn blocked_node_alive(
    node: BlockedJob,
    jobs: &HashMap<JobId, Job>,
    lanes: &HashMap<OutboundLaneKey, LaneState>,
) -> bool {
    match node.reference {
        CandidateRef::Job(job_id) => {
            node.job == job_id
                && node.lane_origin.is_none()
                && jobs.get(&job_id).is_some_and(|job| {
                    job.in_blocked_heap
                        && job.blocked_generation == node.generation
                        && job.not_before.is_none()
                        && job.parked_in.is_none()
                })
        }
        CandidateRef::Lane(lane) => lanes.get(&lane).is_some_and(|state| {
            state.in_blocked_heap
                && node.lane_origin == Some(state.origin)
                && state.blocked_generation == node.generation
                && state
                    .pending
                    .iter()
                    .find(|(_, id)| jobs.contains_key(id))
                    .is_some_and(|&(_, id)| id == node.job)
                && jobs
                    .get(&node.job)
                    .is_some_and(|job| job.meta.lane == Some(lane) && job.parked_in.is_none())
        }),
    }
}

#[cfg(test)]
fn reference_alive(
    reference: CandidateRef,
    jobs: &HashMap<JobId, Job>,
    lanes: &HashMap<OutboundLaneKey, LaneState>,
) -> bool {
    match reference {
        CandidateRef::Job(job_id) => jobs.contains_key(&job_id),
        CandidateRef::Lane(lane) => lanes
            .get(&lane)
            .is_some_and(|state| state.pending.iter().any(|&(_, id)| jobs.contains_key(&id))),
    }
}

#[cfg(test)]
mod tests {
    mod isolation;
    mod outbound_class_traces;

    use super::*;
    use std::time::Duration;

    use super::super::types::OutboundClass;

    fn base() -> Instant {
        Instant::now()
    }

    fn meta(
        scope: OutboundScope,
        lane: Option<OutboundLaneKey>,
        priority: OutboundPriority,
    ) -> OutboundMeta {
        OutboundMeta {
            scope,
            lane,
            class: OutboundClass::new(0),
            priority,
            weight: NonZeroU32::new(1).unwrap(),
        }
    }

    fn meta_with_class(
        scope: OutboundScope,
        lane: Option<OutboundLaneKey>,
        priority: OutboundPriority,
        class: u64,
    ) -> OutboundMeta {
        OutboundMeta {
            scope,
            lane,
            class: OutboundClass::new(class),
            priority,
            weight: NonZeroU32::new(1).unwrap(),
        }
    }

    fn global(priority: OutboundPriority) -> OutboundMeta {
        meta(OutboundScope::Global, None, priority)
    }

    fn limits(capacity: u32) -> OutboundLimits {
        OutboundLimits {
            global: vec![WindowLimit::new(capacity, Duration::from_secs(1))],
            chat: vec![WindowLimit::new(capacity, Duration::from_secs(1))],
        }
    }

    fn aging() -> AgingPolicy {
        AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX }
    }

    fn scheduler(limits: OutboundLimits, aging: AgingPolicy) -> SchedulerState {
        SchedulerState::new(limits, aging).unwrap()
    }

    fn jobs(grants: &[Grant]) -> Vec<JobId> {
        grants.iter().map(|grant| grant.job).collect()
    }

    fn fifo(s: &mut SchedulerState, meta: OutboundMeta, now: Instant) -> JobId {
        s.enqueue(meta, OutboundEnqueueMode::Fifo, usize::MAX, None, now).unwrap().job
    }

    fn replace(
        s: &mut SchedulerState,
        meta: OutboundMeta,
        user_key: u64,
        now: Instant,
    ) -> EnqueueOutcome {
        s.enqueue(meta, OutboundEnqueueMode::ReplacePending { user_key }, usize::MAX, None, now)
            .unwrap()
    }

    fn ordered_fifo(s: &mut SchedulerState, meta: OutboundMeta, now: Instant) -> JobId {
        s.enqueue_with_lane_mode(
            meta,
            OutboundLaneMode::OrderedStart,
            OutboundEnqueueMode::Fifo,
            usize::MAX,
            None,
            now,
        )
        .unwrap()
        .job
    }

    #[test]
    fn class_limits_reject_pending_weight_that_would_never_fit() {
        let class = OutboundClass::new(11);
        let mut scheduler = scheduler(limits(100), aging());
        let now = base();
        fifo(
            &mut scheduler,
            OutboundMeta {
                scope: OutboundScope::Global,
                lane: None,
                class,
                priority: OutboundPriority::NORMAL,
                weight: NonZeroU32::new(2).unwrap(),
            },
            now,
        );
        let error = scheduler
            .set_class_limits(
                OutboundClassLimits {
                    global: vec![OutboundClassWindowLimit::new(class, 1, Duration::from_secs(60))],
                    chat: Vec::new(),
                },
                now,
            )
            .unwrap_err();
        assert_eq!(
            error,
            SchedulerConfigError::PendingWeightExceedsWindow {
                scope: OutboundScope::Global,
                weight: 2,
                capacity: 1,
            }
        );
        assert!(scheduler.class_limits().global.is_empty());
    }

    #[test]
    fn class_global_window_only_blocks_matching_class() {
        let message = OutboundClass::new(1);
        let other = OutboundClass::new(2);
        let class_limits = OutboundClassLimits {
            global: vec![OutboundClassWindowLimit::new(message, 1, Duration::from_secs(60))],
            chat: Vec::new(),
        };
        let mut s =
            SchedulerState::new_with_class_limits(limits(100), class_limits, aging()).unwrap();
        let t0 = base();
        let first = fifo(
            &mut s,
            meta_with_class(OutboundScope::Global, None, OutboundPriority::NORMAL, 1),
            t0,
        );
        let blocked = fifo(
            &mut s,
            meta_with_class(OutboundScope::Global, None, OutboundPriority::NORMAL, 1),
            t0,
        );
        let unrelated = fifo(
            &mut s,
            meta_with_class(OutboundScope::Global, None, OutboundPriority::NORMAL, 2),
            t0,
        );

        assert_eq!(jobs(&s.grant_ready(t0)), vec![first, unrelated]);
        s.complete(first, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), Vec::<JobId>::new());
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(61))), vec![blocked]);
        assert_eq!(message, OutboundClass::new(1));
        assert_ne!(message, other);
    }

    #[test]
    fn class_chat_window_is_scoped_by_chat_and_class() {
        let message = OutboundClass::new(1);
        let class_limits = OutboundClassLimits {
            global: Vec::new(),
            chat: vec![OutboundClassWindowLimit::new(message, 1, Duration::from_secs(60))],
        };
        let mut s = SchedulerState::new_with_class_limits(
            OutboundLimits { global: Vec::new(), chat: Vec::new() },
            class_limits,
            aging(),
        )
        .unwrap();
        let t0 = base();
        let chat_one = OutboundScope::Chat(OutboundChatKey::id(1));
        let first =
            fifo(&mut s, meta_with_class(chat_one.clone(), None, OutboundPriority::NORMAL, 1), t0);
        let blocked =
            fifo(&mut s, meta_with_class(chat_one, None, OutboundPriority::NORMAL, 1), t0);
        let other_chat = fifo(
            &mut s,
            meta_with_class(
                OutboundScope::Chat(OutboundChatKey::id(2)),
                None,
                OutboundPriority::NORMAL,
                1,
            ),
            t0,
        );
        let other_class = fifo(
            &mut s,
            meta_with_class(
                OutboundScope::Chat(OutboundChatKey::id(1)),
                None,
                OutboundPriority::NORMAL,
                2,
            ),
            t0,
        );

        assert_eq!(jobs(&s.grant_ready(t0)), vec![first, other_chat, other_class]);
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(61))), vec![blocked]);
    }

    #[test]
    fn fifo_within_priority_and_lane() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        let c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a, b, c]);
    }

    #[test]
    fn fifo_survives_sequence_wraparound() {
        let mut s = scheduler(limits(100), aging());
        s.next_sequence = u64::MAX - 1;
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        let c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a, b, c]);
    }

    #[test]
    fn different_chats_do_not_block_each_other() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let a = fifo(
            &mut s,
            meta(
                OutboundScope::Chat(OutboundChatKey::id(1)),
                Some(OutboundLaneKey(1)),
                OutboundPriority::NORMAL,
            ),
            t0,
        );
        let b = fifo(
            &mut s,
            meta(
                OutboundScope::Chat(OutboundChatKey::id(2)),
                Some(OutboundLaneKey(2)),
                OutboundPriority::NORMAL,
            ),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a, b]);
    }

    #[test]
    fn one_lane_gets_no_second_permit_until_completion() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        assert!(s.grant_ready(t0).is_empty());
        s.complete(a, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
    }

    #[test]
    fn global_and_chat_windows_apply_together() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(1, Duration::from_millis(500))],
                chat: vec![WindowLimit::new(1, Duration::from_secs(10))],
            },
            aging(),
        );
        let t0 = base();
        let a = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);

        // chat 2's window is free, but the global window is exhausted
        let b = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(2)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert!(s.grant_ready(t0).is_empty());

        // the global window refilled, but chat 1's window is still exhausted
        let t1 = t0 + Duration::from_millis(501);
        let c = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            t1,
        );
        assert_eq!(jobs(&s.grant_ready(t1)), vec![b]);
        assert!(s.grant_ready(t1).is_empty());

        // chat 1's window refills as well
        let t2 = t0 + Duration::from_secs(10) + Duration::from_millis(1);
        assert_eq!(jobs(&s.grant_ready(t2)), vec![c]);
    }

    #[test]
    fn delayed_job_becomes_ready_exactly_at_its_deadline() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let not_before = t0 + Duration::from_secs(5);
        let a = s
            .enqueue(
                global(OutboundPriority::NORMAL),
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                Some(not_before),
                t0,
            )
            .unwrap()
            .job;
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(s.next_deadline(t0), SchedulerWakeup::At(not_before));
        assert!(s.grant_ready(t0 + Duration::from_millis(4999)).is_empty());
        assert_eq!(jobs(&s.grant_ready(not_before)), vec![a]);
    }

    #[test]
    fn cancelling_the_head_job_unblocks_the_next_one() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        s.cancel(a, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
    }

    #[test]
    fn cancelling_a_waiting_job_does_not_consume_budget() {
        let mut s = scheduler(limits(2), aging());
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        s.cancel(b, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        // the cancelled job never consumed window budget
        let c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![c]);
    }

    #[test]
    fn critical_bypasses_background() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let bg = fifo(&mut s, global(OutboundPriority::BACKGROUND), t0);
        let critical = fifo(&mut s, global(OutboundPriority::CRITICAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![critical, bg]);
    }

    #[test]
    fn priorities_are_strictly_ordered() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let background = fifo(&mut s, global(OutboundPriority::BACKGROUND), t0);
        let normal = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        let interactive = fifo(&mut s, global(OutboundPriority::INTERACTIVE), t0);
        let critical = fifo(&mut s, global(OutboundPriority::CRITICAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![critical, interactive, normal, background]);
    }

    #[test]
    fn aging_prevents_background_starvation() {
        let mut s = scheduler(
            limits(100),
            AgingPolicy { quantum: Duration::from_millis(1), max_boost: u8::MAX },
        );
        let t0 = base();
        let bg = fifo(&mut s, global(OutboundPriority::LOWEST), t0);
        let mut criticals = Vec::new();
        for i in 1..=4u64 {
            criticals.push(fifo(
                &mut s,
                global(OutboundPriority::HIGHEST),
                t0 + Duration::from_micros(i * 100),
            ));
        }
        // after max_boost quanta the background job ties at the highest
        // level and outranks everything that arrived later (FIFO by age)
        let t1 = t0 + Duration::from_millis(255) + Duration::from_micros(1);
        let mut granted = jobs(&s.grant_ready(t1));
        assert_eq!(granted.first(), Some(&bg));
        granted.remove(0);
        assert_eq!(granted, criticals);
    }

    #[test]
    fn penalty_extension_keeps_the_later_deadline() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let scope = OutboundScope::Chat(OutboundChatKey::id(1));
        s.penalize(scope.clone(), t0 + Duration::from_secs(5));
        s.penalize(scope.clone(), t0 + Duration::from_secs(3)); // shorter: ignored
        let a = fifo(&mut s, meta(scope.clone(), None, OutboundPriority::CRITICAL), t0);
        assert!(s.grant_ready(t0 + Duration::from_secs(4)).is_empty());
        s.penalize(scope.clone(), t0 + Duration::from_secs(7)); // longer: replaces
        assert!(s.grant_ready(t0 + Duration::from_secs(6)).is_empty());
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(7))), vec![a]);
    }

    #[test]
    fn same_priority_scoped_penalty_does_not_block_other_scopes() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let _a = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            t0,
        );
        let b = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(2)), None, OutboundPriority::NORMAL),
            t0,
        );
        s.penalize(OutboundScope::Chat(OutboundChatKey::id(1)), t0 + Duration::from_secs(60));
        // the penalized chat 1 job must not block the same-priority chat 2 job
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
    }

    #[test]
    fn same_priority_chat_window_block_does_not_block_other_scopes() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(100, Duration::from_secs(1))],
                chat: vec![WindowLimit::new(1, Duration::from_secs(60))],
            },
            aging(),
        );
        let t0 = base();
        let a = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]); // chat 1 window exhausted
        let b = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(2)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]); // chat 2 unaffected
    }

    #[test]
    fn kind_specific_chat_windows_apply_only_to_matching_chats() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(100, Duration::from_secs(1))],
                chat: vec![
                    WindowLimit::new(30, Duration::from_secs(1)),
                    WindowLimit::for_chat_kind(
                        20,
                        Duration::from_secs(60),
                        WindowChatKind::NonChannel,
                    ),
                    WindowLimit::for_chat_kind(
                        10,
                        Duration::from_secs(60),
                        WindowChatKind::ChannelOrSupergroup,
                    ),
                ],
            },
            aging(),
        );
        let t0 = base();
        let channel = OutboundScope::Chat(OutboundChatKey::id(-1001234567890));
        let regular = OutboundScope::Chat(OutboundChatKey::id(123));

        // 11 jobs to a channel: only 10 fit the 10/min window.
        let mut channel_jobs = Vec::new();
        for _ in 0..11 {
            channel_jobs.push(fifo(
                &mut s,
                meta(channel.clone(), None, OutboundPriority::NORMAL),
                t0,
            ));
        }
        assert_eq!(jobs(&s.grant_ready(t0)), channel_jobs[..10].to_vec());
        // The 11th is blocked until the first entry expires.
        assert!(matches!(
            s.next_deadline(t0),
            SchedulerWakeup::At(at) if at == t0 + Duration::from_secs(60)
        ));

        // The same 11 jobs to a regular chat all fit the 20/min window.
        let mut regular_jobs = Vec::new();
        for _ in 0..11 {
            regular_jobs.push(fifo(
                &mut s,
                meta(regular.clone(), None, OutboundPriority::NORMAL),
                t0,
            ));
        }
        assert_eq!(jobs(&s.grant_ready(t0)), regular_jobs);

        // The regular chat's window set must NOT contain the channel's
        // 10/min window: a 12th regular job (11 already granted) still
        // fits the 20/min window and is granted immediately.
        let extra = fifo(&mut s, meta(regular, None, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![extra]);
    }

    #[test]
    fn retry_after_blocks_only_the_scoped_chat() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let _a = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::CRITICAL),
            t0,
        );
        let b = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(2)), None, OutboundPriority::BACKGROUND),
            t0,
        );
        s.penalize(OutboundScope::Chat(OutboundChatKey::id(1)), t0 + Duration::from_secs(60));
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
        assert!(s.grant_ready(t0).is_empty());
    }

    #[test]
    fn lane_order_is_strict_across_priorities() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::CRITICAL), t0);
        // the lane is strictly FIFO: the critical job cannot overtake
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        s.complete(a, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
    }

    #[test]
    fn delayed_lane_head_blocks_later_lane_jobs() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let not_before = t0 + Duration::from_secs(5);
        let a = s
            .enqueue(
                meta(chat.clone(), lane, OutboundPriority::NORMAL),
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                Some(not_before),
                t0,
            )
            .unwrap()
            .job;
        let b = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::CRITICAL), t0);
        // the delayed head blocks the lane regardless of the later priority
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(jobs(&s.grant_ready(not_before)), vec![a]);
        s.complete(a, OutboundCompletion::Success, not_before, not_before);
        assert_eq!(jobs(&s.grant_ready(not_before)), vec![b]);
    }

    #[test]
    fn completion_releases_the_lane_exactly_once() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        s.complete(a, OutboundCompletion::Success, t0, t0);
        s.complete(a, OutboundCompletion::Success, t0, t0); // no-op
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
    }

    #[test]
    fn failed_completion_does_not_refund_the_window_budget() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        s.complete(a, OutboundCompletion::Failed, t0, t0);
        let _b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
    }

    #[test]
    fn cancelled_after_grant_releases_the_lane_without_refunding() {
        let mut s = scheduler(limits(2), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let scope = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = fifo(&mut s, meta(scope.clone(), lane, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);

        // the permit was dropped without an explicit completion
        s.complete(a, OutboundCompletion::CancelledAfterGrant, t0, t0);

        // the lane is released, but the window budget is not refunded
        let b = fifo(&mut s, meta(scope.clone(), lane, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
        let _c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
    }

    #[test]
    fn explicit_no_request_refunds_the_window_budget() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);

        s.complete(a, OutboundCompletion::NoRequest, t0, t0);

        let b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
    }

    #[test]
    fn no_request_refund_rearms_existing_blocked_jobs() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        assert!(s.grant_ready(t0).is_empty());

        s.complete(a, OutboundCompletion::NoRequest, t0, t0);

        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
    }

    #[test]
    fn no_request_refund_preserves_weighted_reservation_owner() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(2, Duration::from_secs(60))],
                chat: vec![],
            },
            aging(),
        );
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);

        let heavy = s
            .enqueue(
                OutboundMeta {
                    weight: NonZeroU32::new(2).unwrap(),
                    ..global(OutboundPriority::NORMAL)
                },
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                t0,
            )
            .unwrap()
            .job;
        assert!(s.grant_ready(t0).is_empty());

        let light = fifo(&mut s, global(OutboundPriority::HIGHEST), t0);
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(
            s.reservations.get(&WindowRef::Global).and_then(|r| r.owner),
            Some(ReservationOwner::Job(heavy))
        );

        s.complete(a, OutboundCompletion::NoRequest, t0, t0);

        assert_eq!(jobs(&s.grant_ready(t0)), vec![heavy]);
        assert!(
            !s.in_flight.contains_key(&light),
            "parked newer traffic must not overtake the refunded reservation owner"
        );
    }

    #[test]
    fn no_request_refund_releases_cross_window_reservation_on_reblock() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(2, Duration::from_secs(60))],
                chat: vec![WindowLimit::new(1, Duration::from_secs(120))],
            },
            aging(),
        );
        let t0 = base();
        let chat1 = OutboundScope::Chat(OutboundChatKey::id(1));
        let chat2 = OutboundScope::Chat(OutboundChatKey::id(2));
        let chat3 = OutboundScope::Chat(OutboundChatKey::id(3));
        let first = fifo(&mut s, meta(chat1.clone(), None, OutboundPriority::NORMAL), t0);
        let refund = fifo(&mut s, meta(chat2, None, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![first, refund]);

        let blocked = fifo(&mut s, meta(chat1, None, OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(
            s.reservations.get(&WindowRef::Global).and_then(|r| r.owner),
            Some(ReservationOwner::Job(blocked))
        );

        let parked = fifo(&mut s, meta(chat3, None, OutboundPriority::HIGHEST), t0);
        assert!(s.grant_ready(t0).is_empty());

        s.complete(refund, OutboundCompletion::NoRequest, t0, t0);

        // The owner is now blocked by chat1 instead of global. Releasing the
        // old global reservation wakes the parked chat3 request immediately.
        assert_eq!(jobs(&s.grant_ready(t0)), vec![parked]);
        assert!(!s.reservations.contains_key(&WindowRef::Global));

        s.cancel(blocked, t0);
        assert!(!s.reservations.contains_key(&WindowRef::Global));
        assert!(s.grant_ready(t0).is_empty());
    }

    /// Cross-check the window's own release against unrelated scoped work.
    /// This test composes the existing refund, reservation and latest-wins
    /// cases under unequal windows rather than modeling the scheduler again.
    #[test]
    fn cross_scope_release_preserves_ready_replacement_and_refund_progress() {
        for class_shared in [false, true] {
            for refund in [false, true] {
                for cancel_owner in [false, true] {
                    let scenario = (class_shared, refund, cancel_owner);
                    let class = OutboundClass::new(1);
                    let (global_cap, class_cap) = if class_shared { (4, 2) } else { (2, 4) };
                    let mut s = SchedulerState::new_with_class_limits(
                        OutboundLimits {
                            global: vec![WindowLimit::new(global_cap, Duration::from_secs(5))],
                            chat: vec![WindowLimit::new(1, Duration::from_secs(17))],
                        },
                        OutboundClassLimits {
                            global: vec![OutboundClassWindowLimit::new(
                                class,
                                class_cap,
                                Duration::from_secs(7),
                            )],
                            chat: vec![OutboundClassWindowLimit::new(
                                class,
                                1,
                                Duration::from_secs(13),
                            )],
                        },
                        AgingPolicy { quantum: Duration::from_secs(3600), max_boost: u8::MAX },
                    )
                    .unwrap();
                    let t0 = base();
                    let ordinary = |id| {
                        meta_with_class(
                            OutboundScope::Chat(OutboundChatKey::id(id)),
                            None,
                            OutboundPriority::NORMAL,
                            1,
                        )
                    };
                    let resource = OutboundResourceKey::shared_widget("target");
                    let first = fifo(&mut s, ordinary(1), t0);
                    let refundable = fifo(&mut s, ordinary(2), t0);
                    assert_eq!(jobs(&s.grant_ready(t0)), vec![first, refundable], "{scenario:?}");

                    // Both a longer chat window and a resource penalty
                    // apply to this owner, but not to the unrelated chat.
                    s.penalize(
                        OutboundScope::Resource(resource.clone()),
                        t0 + Duration::from_secs(23),
                    );
                    let owner = fifo(
                        &mut s,
                        meta_with_class(
                            OutboundScope::ResourceInChat {
                                resource,
                                chat: OutboundChatKey::id(1),
                            },
                            None,
                            OutboundPriority::NORMAL,
                            1,
                        ),
                        t0,
                    );
                    assert!(s.grant_ready(t0).is_empty(), "{scenario:?}");
                    let shared = if class_shared {
                        WindowRef::ClassGlobal(class)
                    } else {
                        WindowRef::Global
                    };
                    assert_eq!(
                        s.reservations.get(&shared).and_then(|r| r.owner),
                        Some(ReservationOwner::Job(owner)),
                        "{scenario:?}",
                    );

                    let old_peer = replace(&mut s, ordinary(3), 91, t0);
                    assert!(s.grant_ready(t0).is_empty(), "{scenario:?}");
                    let peer = replace(&mut s, ordinary(3), 91, t0);
                    assert_eq!(peer.superseded, Some(old_peer.job), "{scenario:?}");
                    s.cancel(old_peer.job, t0);
                    if cancel_owner {
                        s.cancel(owner, t0);
                    }

                    let released_at = if refund {
                        s.complete(refundable, OutboundCompletion::NoRequest, t0, t0);
                        t0
                    } else {
                        let release_secs = if class_shared { 7 } else { 5 };
                        let before = t0 + Duration::from_secs(release_secs - 1);
                        assert!(s.grant_ready(before).is_empty(), "{scenario:?}");
                        t0 + Duration::from_secs(release_secs)
                    };
                    assert_eq!(
                        jobs(&s.grant_ready(released_at)),
                        vec![peer.job],
                        "{scenario:?}: unrelated scope must progress at the shared release",
                    );
                    assert!(
                        !s.reservation_active(shared, released_at),
                        "{scenario:?}: a narrower wait must not retain the shared reservation",
                    );
                    assert_eq!(
                        s.jobs.contains_key(&owner),
                        !cancel_owner,
                        "{scenario:?}: unrelated release must neither grant nor discard the owner",
                    );

                    // Refunding the replacement's real debit makes room
                    // for another unrelated chat immediately, not a stale
                    // ticket for either of its superseded/cancelled IDs.
                    s.complete(peer.job, OutboundCompletion::NoRequest, released_at, released_at);
                    let next = fifo(&mut s, ordinary(4), released_at);
                    assert_eq!(jobs(&s.grant_ready(released_at)), vec![next], "{scenario:?}");

                    // The original resource still cannot grant just before
                    // its own penalty expires, even after every window has
                    // expired. At the endpoint it grants iff not cancelled.
                    assert!(s.grant_ready(t0 + Duration::from_secs(22)).is_empty(), "{scenario:?}",);
                    let expected = if cancel_owner { vec![] } else { vec![owner] };
                    assert_eq!(
                        jobs(&s.grant_ready(t0 + Duration::from_secs(23))),
                        expected,
                        "{scenario:?}",
                    );
                }
            }
        }
    }

    #[test]
    fn no_request_refund_survives_limit_rebuild() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);

        s.set_limits(limits(1), t0).unwrap();
        let b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty(), "rebuild must retain the in-flight debit");

        s.complete(a, OutboundCompletion::NoRequest, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
    }

    #[test]
    fn retry_after_completion_penalizes_the_reported_scope() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let chat = OutboundChatKey::id(1);
        let a = fifo(
            &mut s,
            meta(OutboundScope::Chat(chat.clone()), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        s.complete(
            a,
            OutboundCompletion::RetryAfter {
                scope: OutboundScope::Chat(chat.clone()),
                duration: Duration::from_secs(5),
            },
            t0,
            t0,
        );
        let b = fifo(
            &mut s,
            meta(OutboundScope::Chat(chat.clone()), None, OutboundPriority::CRITICAL),
            t0,
        );
        assert!(s.grant_ready(t0 + Duration::from_secs(4)).is_empty());
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(5))), vec![b]);
    }

    #[test]
    fn global_retry_after_from_a_chat_request() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let a = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        // a chat request can report a *global* flood penalty
        s.complete(
            a,
            OutboundCompletion::RetryAfter {
                scope: OutboundScope::Global,
                duration: Duration::from_secs(5),
            },
            t0,
            t0,
        );
        // the global penalty blocks every scope
        let b = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(2)), None, OutboundPriority::CRITICAL),
            t0,
        );
        assert!(s.grant_ready(t0 + Duration::from_secs(4)).is_empty());
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(5))), vec![b]);
    }

    #[test]
    fn pending_job_is_replaced_and_the_old_one_is_superseded() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let a = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        let outcome = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        assert_eq!(outcome.superseded, Some(a.job));
        assert_eq!(jobs(&s.grant_ready(t0)), vec![outcome.job]);
    }

    #[test]
    fn replacement_inherits_the_queue_position() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        let b = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        let c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        // the replacement keeps b's position instead of joining the tail
        let outcome = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        assert_eq!(outcome.superseded, Some(b.job));
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a, outcome.job, c]);
    }

    #[test]
    fn cancelling_the_superseded_job_id_does_not_remove_the_replacement() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let a = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        let outcome = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        s.cancel(a.job, t0); // the old id is invalidated: must not remove the replacement
        assert_eq!(jobs(&s.grant_ready(t0)), vec![outcome.job]);
    }

    #[test]
    fn in_flight_jobs_are_not_replaced() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let scope = OutboundScope::Chat(OutboundChatKey::id(1));
        let old = replace(&mut s, meta(scope.clone(), lane, OutboundPriority::NORMAL), 1, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![old.job]);

        // the in-flight job is never replaced: the new job becomes pending
        let fresh = replace(&mut s, meta(scope.clone(), lane, OutboundPriority::NORMAL), 1, t0);
        assert_eq!(fresh.superseded, None);
        assert!(s.grant_ready(t0).is_empty()); // lane is locked

        // after the old completes, the latest pending runs
        s.complete(old.job, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![fresh.job]);
    }

    #[test]
    fn exactly_one_latest_pending_remains_behind_in_flight() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let scope = OutboundScope::Chat(OutboundChatKey::id(1));
        let old = replace(&mut s, meta(scope.clone(), lane, OutboundPriority::NORMAL), 1, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![old.job]);

        let a = replace(&mut s, meta(scope.clone(), lane, OutboundPriority::NORMAL), 1, t0);
        let b = replace(&mut s, meta(scope.clone(), lane, OutboundPriority::NORMAL), 1, t0);
        let c = replace(&mut s, meta(scope.clone(), lane, OutboundPriority::NORMAL), 1, t0);
        assert_eq!(a.superseded, None);
        assert_eq!(b.superseded, Some(a.job));
        assert_eq!(c.superseded, Some(b.job));

        s.complete(old.job, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![c.job]);
    }

    #[test]
    fn replacement_does_not_debit_rate_budget() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let a = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        let outcome = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        assert_eq!(outcome.superseded, Some(a.job));
        // the superseded job was never granted, so the window holds one unit
        assert_eq!(jobs(&s.grant_ready(t0)), vec![outcome.job]);
        let _x = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
    }

    #[test]
    fn replacement_keeps_the_penalty_scope() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let scope = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = replace(&mut s, meta(scope.clone(), None, OutboundPriority::NORMAL), 1, t0);
        s.penalize(scope.clone(), t0 + Duration::from_secs(60));
        let outcome = replace(&mut s, meta(scope.clone(), None, OutboundPriority::NORMAL), 1, t0);
        assert_eq!(outcome.superseded, Some(a.job));
        assert!(s.grant_ready(t0).is_empty());
    }

    #[test]
    fn hot_latest_wins_slot_keeps_its_scheduling_age() {
        let mut s = scheduler(
            limits(100),
            AgingPolicy { quantum: Duration::from_millis(1), max_boost: u8::MAX },
        );
        let t0 = base();
        let _first = replace(&mut s, global(OutboundPriority::LOWEST), 7, t0);
        // the lowest-priority slot is replaced every half quantum while
        // highest-priority jobs keep arriving; the inherited age must keep
        // growing through the replacements
        let mut last = None;
        for i in 1..=10u64 {
            let t = t0 + Duration::from_micros(i * 500);
            last = Some(replace(&mut s, global(OutboundPriority::LOWEST), 7, t).job);
            let _critical = fifo(&mut s, global(OutboundPriority::HIGHEST), t);
        }
        // after max_boost quanta the slot reaches the highest level and,
        // being the oldest at that level, is granted before the flood
        let t1 = t0 + Duration::from_millis(255) + Duration::from_micros(1);
        let granted = jobs(&s.grant_ready(t1));
        assert_eq!(granted.first(), Some(&last.unwrap()));
    }

    #[test]
    fn hot_latest_wins_key_does_not_bloat_the_queue() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let mut superseded = 0;
        let mut last = None;
        for _ in 0..10 {
            let outcome = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
            superseded += usize::from(outcome.superseded.is_some());
            last = Some(outcome.job);
        }
        assert_eq!(superseded, 9);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![last.unwrap()]);
    }

    #[test]
    fn exhausted_job_identity_rejects_replacement_before_mutating_live_tickets() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let meta = global(OutboundPriority::NORMAL);
        let active = fifo(&mut s, meta.clone(), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![active]);
        let old = replace(&mut s, meta.clone(), 7, t0).job;
        let old_sequence = s.jobs[&old].sequence;
        let old_ready_at = s.jobs[&old].ready_at;

        // Reserve MAX as permanently exhausted; never wrap or recycle even
        // if earlier identities no longer have live jobs.
        s.next_job_id = u64::MAX - 1;
        let last = fifo(&mut s, meta.clone(), t0);
        assert_eq!(last, JobId(u64::MAX - 1));
        assert_eq!(s.next_job_id, u64::MAX);
        let pending_before = s.snapshot().pending;
        let sequence_before = s.next_sequence;
        for mode in [OutboundEnqueueMode::ReplacePending { user_key: 7 }, OutboundEnqueueMode::Fifo]
        {
            assert_eq!(
                s.enqueue(meta.clone(), mode, usize::MAX, None, t0),
                Err(EnqueueError::IdentityExhausted)
            );
            assert_eq!(s.next_job_id, u64::MAX);
            assert_eq!(s.next_sequence, sequence_before);
            assert_eq!(s.snapshot().pending, pending_before);
            assert_eq!(s.jobs[&old].sequence, old_sequence);
            assert_eq!(s.jobs[&old].ready_at, old_ready_at);
            assert!(s.in_flight.contains_key(&active));
        }

        // Old permits remain valid and the old pending slot was neither
        // superseded nor silently lost.
        s.complete(active, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![old, last]);
        for job in [old, last] {
            s.complete(job, OutboundCompletion::Success, t0, t0);
        }
        assert_eq!(s.snapshot().in_flight, 0);
        assert_eq!(
            s.enqueue(meta, OutboundEnqueueMode::Fifo, usize::MAX, None, t0),
            Err(EnqueueError::IdentityExhausted)
        );
    }

    #[test]
    fn replacement_does_not_break_fifo_of_other_lanes() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let scope_a = OutboundScope::Chat(OutboundChatKey::id(1));
        let scope_b = OutboundScope::Chat(OutboundChatKey::id(2));
        let a1 = replace(
            &mut s,
            meta(scope_a.clone(), Some(OutboundLaneKey(1)), OutboundPriority::NORMAL),
            1,
            t0,
        );
        let b1 = replace(
            &mut s,
            meta(scope_b.clone(), Some(OutboundLaneKey(2)), OutboundPriority::NORMAL),
            1,
            t0,
        );
        // replacing the head of lane A must not push it behind lane B
        let a2 = replace(
            &mut s,
            meta(scope_a.clone(), Some(OutboundLaneKey(1)), OutboundPriority::NORMAL),
            1,
            t0,
        );
        let b2 = replace(
            &mut s,
            meta(scope_b.clone(), Some(OutboundLaneKey(2)), OutboundPriority::NORMAL),
            1,
            t0,
        );
        assert_eq!(a2.superseded, Some(a1.job));
        assert_eq!(b2.superseded, Some(b1.job));
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a2.job, b2.job]);
    }

    #[test]
    fn coalesce_slot_is_bound_to_the_request_metadata() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let a = replace(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            7,
            t0,
        );
        // the same user key with a different scope is a different slot
        let b = replace(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(2)), None, OutboundPriority::NORMAL),
            7,
            t0,
        );
        assert_eq!(b.superseded, None);

        // a different class is a different slot as well
        let c = replace(
            &mut s,
            meta_with_class(
                OutboundScope::Chat(OutboundChatKey::id(1)),
                None,
                OutboundPriority::NORMAL,
                9,
            ),
            7,
            t0,
        );
        assert_eq!(c.superseded, None);

        // none of the replacements collided: all three jobs are still pending
        // and are granted in FIFO order
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a.job, b.job, c.job]);
    }

    #[test]
    fn incompatible_weight_is_an_explicit_error() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let a = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        let heavy = OutboundMeta {
            weight: NonZeroU32::new(10).unwrap(),
            ..global(OutboundPriority::NORMAL)
        };
        assert_eq!(
            s.enqueue(
                heavy,
                OutboundEnqueueMode::ReplacePending { user_key: 7 },
                usize::MAX,
                None,
                t0
            ),
            Err(EnqueueError::IncompatibleCoalesceMetadata)
        );
        // the old job is untouched and still grants
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a.job]);
    }

    #[test]
    fn alternating_weights_do_not_bloat_the_queue() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let mut last = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0).job;
        for i in 0..10u32 {
            let weight = if i % 2 == 0 { 10 } else { 1 };
            let meta = OutboundMeta {
                weight: NonZeroU32::new(weight).unwrap(),
                ..global(OutboundPriority::NORMAL)
            };
            match s.enqueue(
                meta,
                OutboundEnqueueMode::ReplacePending { user_key: 7 },
                usize::MAX,
                None,
                t0,
            ) {
                Ok(outcome) => {
                    assert_eq!(outcome.superseded, Some(last));
                    last = outcome.job;
                }
                Err(EnqueueError::IncompatibleCoalesceMetadata)
                | Err(EnqueueError::WeightExceedsWindow { .. })
                | Err(EnqueueError::QueueFull) => {}
                Err(EnqueueError::IdentityExhausted) => {
                    panic!("bounded test cannot exhaust identities")
                }
            }
        }
        // exactly one pending job remains despite the weight alternation
        assert_eq!(jobs(&s.grant_ready(t0)), vec![last]);
    }

    #[test]
    fn stale_coalesce_entries_are_removed_on_grant_and_cancel() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let meta = global(OutboundPriority::NORMAL);
        let key = InternalCoalesceKey {
            scope: meta.scope.clone(),
            lane: meta.lane,
            class: meta.class,
            user_key: 7,
        };
        let a = replace(&mut s, meta, 7, t0);
        assert_eq!(s.coalesce.get(&key), Some(&a.job));
        // after the grant the slot is cleaned up
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a.job]);
        assert!(s.coalesce.is_empty());
        // and after a cancel too
        let b = replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        s.cancel(b.job, t0);
        assert!(s.coalesce.is_empty());
    }

    #[test]
    fn delayed_latest_wins_does_not_bloat_the_delayed_heap() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let not_before = t0 + Duration::from_secs(60);
        let mut first = true;
        for _ in 0..100 {
            let outcome = s
                .enqueue(
                    global(OutboundPriority::NORMAL),
                    OutboundEnqueueMode::ReplacePending { user_key: 7 },
                    usize::MAX,
                    Some(not_before),
                    t0,
                )
                .unwrap();
            if first {
                assert_eq!(outcome.superseded, None);
                first = false;
            } else {
                assert!(outcome.superseded.is_some());
            }
        }
        // stale heap entries are compacted: only one live delayed job remains
        assert!(s.delayed.len() <= 8, "heap grew to {} entries", s.delayed.len());
    }

    #[test]
    fn expired_penalties_are_pruned() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        s.penalize(OutboundScope::Global, t0 + Duration::from_secs(5));
        assert!(s.penalties.contains_key(&PenaltyKey::Global));
        s.grant_ready(t0 + Duration::from_secs(6)); // triggers the prune
        assert!(s.penalties.is_empty());
    }

    #[test]
    fn idle_chat_windows_are_pruned() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let a = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        assert!(s.chat_window_sets.contains_key(&OutboundChatKey::id(1)));
        // after the window expires, the idle set is pruned
        s.grant_ready(t0 + Duration::from_secs(2));
        assert!(s.chat_window_sets.is_empty());
    }

    #[test]
    fn next_deadline_does_not_return_now_for_a_blocked_candidate() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(100, Duration::from_secs(1))],
                chat: vec![WindowLimit::new(1, Duration::from_secs(10))],
            },
            aging(),
        );
        let t0 = base();
        let a = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]); // chat 1 window exhausted
        let _b = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert!(s.grant_ready(t0).is_empty());
        // the global window is free, but the chat window is not: the
        // candidate's constraints are AND-ed, so the wake-up is the max
        match s.next_deadline(t0) {
            SchedulerWakeup::At(at) => assert_eq!(at, t0 + Duration::from_secs(10)),
            other => panic!("expected a future wake-up, got {other:?}"),
        }
    }

    #[test]
    fn next_deadline_wakes_immediately_for_expired_reservation_with_parked_jobs() {
        // Audit B3-D01 contract test: at the expiry instant, before any
        // grant pass, a reservation with a queued parked job has
        // `until <= now`. `next_deadline` must report Immediate so the
        // actor runs the promotion tick now instead of sleeping until
        // the next aging quantum (or, without aging events, an
        // external event). The surgical state below isolates the
        // reservation as the only wakeup source; the natural-rearm
        // regression next to it covers the production transition.
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(100, Duration::from_secs(1))],
                chat: vec![WindowLimit::new(2, Duration::from_secs(10))],
            },
            aging(),
        );
        let t0 = base();
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = fifo(&mut s, meta(chat.clone(), None, OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, meta(chat.clone(), None, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a, b]); // chat window (2) exhausted
        let c = fifo(&mut s, meta(chat.clone(), None, OutboundPriority::NORMAL), t0);
        let d = fifo(&mut s, meta(chat, None, OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty()); // c blocks+reserves, d parks behind it

        // Isolate the reservation as the ONLY pending wakeup source:
        // drop c's blocked node and all aging events, and expire the
        // reservation. d remains queued behind it. (This is the state
        // the actor can face after the owner drained through other
        // paths; next_deadline's contract is to report the earliest
        // moment anything may become grantable.)
        s.blocked.retain(|n| n.0.reference != CandidateRef::Job(c));
        s.aging_events = Default::default();
        for reservation in s.reservations.values_mut() {
            reservation.until = t0;
        }
        assert!(s.reservations.values().any(|r| !r.queue.is_empty()));

        let t1 = t0 + Duration::from_secs(10);
        match s.next_deadline(t1) {
            SchedulerWakeup::Immediate => {}
            other => panic!(
                "expected Immediate for expired reservation with parked job at {t1:?}, got \
                 {other:?}; reservations={:?}",
                s.reservations.values().map(|r| (r.until, r.queue.len())).collect::<Vec<_>>()
            ),
        }
        // The promotion tick this wakeup triggers grants the queued
        // job d (c's candidate entry was surgically removed above to
        // isolate the reservation wakeup source).
        assert_eq!(jobs(&s.grant_ready(t1)), vec![d]);
    }

    #[test]
    fn expired_reservation_rearm_grants_fitting_queue_before_returning() {
        // Natural-transition companion to the surgical wake-up test
        // above (audit B3-D01): a heavy head is granted at expiry and
        // rearm makes its next parked peer due at the same instant.
        // Same-pass promotion now gives each fitting ticket its ordinary
        // arbitration opportunity before returning. Do not require a
        // redundant timer wake once all pending work has been admitted.
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(10, Duration::from_secs(10))],
                chat: vec![],
            },
            aging(),
        );
        let t0 = base();
        let weighted = |weight: u32| OutboundMeta {
            weight: NonZeroU32::new(weight).unwrap(),
            ..meta(OutboundScope::Global, None, OutboundPriority::NORMAL)
        };
        let filler = fifo(&mut s, weighted(10), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![filler]);
        let heavy = fifo(&mut s, weighted(6), t0);
        let p1 = fifo(&mut s, weighted(2), t0);
        let p2 = fifo(&mut s, weighted(2), t0);
        assert!(s.grant_ready(t0).is_empty()); // heavy reserves, p1/p2 park behind it

        let t1 = t0 + Duration::from_secs(10);
        assert_eq!(jobs(&s.grant_ready(t1)), vec![heavy, p1, p2]);
        assert_eq!(s.snapshot().pending, 0);
        assert!(s.reservations.is_empty());
        assert_eq!(s.next_deadline(t1), SchedulerWakeup::ExternalEvent);
        assert!(s.grant_ready(t1).is_empty());
    }

    #[test]
    fn set_limits_rejects_kind_specific_global_windows() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let bad = OutboundLimits {
            global: vec![WindowLimit::for_chat_kind(
                10,
                Duration::from_secs(1),
                WindowChatKind::ChannelOrSupergroup,
            )],
            chat: Vec::new(),
        };
        assert_eq!(s.set_limits(bad, t0), Err(SchedulerConfigError::KindSpecificGlobalWindow));
        // The previous limits stay in effect.
        assert_eq!(s.global_limits(), &[WindowLimit::new(100, Duration::from_secs(1))]);
    }

    #[test]
    fn set_limits_pending_weight_validation_ignores_irrelevant_chat_kinds() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(100, Duration::from_secs(1))],
                chat: vec![
                    WindowLimit::new(30, Duration::from_secs(1)),
                    WindowLimit::for_chat_kind(
                        20,
                        Duration::from_secs(60),
                        WindowChatKind::NonChannel,
                    ),
                    WindowLimit::for_chat_kind(
                        10,
                        Duration::from_secs(60),
                        WindowChatKind::ChannelOrSupergroup,
                    ),
                ],
            },
            aging(),
        );
        let t0 = base();
        // A pending weight-12 job in a REGULAR chat: the new limits keep
        // the NonChannel window at 20, so the update must be accepted even
        // though the ChannelOrSupergroup window drops to 8 (it does not
        // apply to this chat).
        let heavy = OutboundMeta {
            weight: NonZeroU32::new(12).unwrap(),
            scope: OutboundScope::Chat(OutboundChatKey::id(123)),
            ..global(OutboundPriority::NORMAL)
        };
        assert!(s.enqueue(heavy, OutboundEnqueueMode::Fifo, usize::MAX, None, t0).is_ok());
        let ok = OutboundLimits {
            global: vec![WindowLimit::new(100, Duration::from_secs(1))],
            chat: vec![
                WindowLimit::new(30, Duration::from_secs(1)),
                WindowLimit::for_chat_kind(20, Duration::from_secs(60), WindowChatKind::NonChannel),
                WindowLimit::for_chat_kind(
                    8,
                    Duration::from_secs(60),
                    WindowChatKind::ChannelOrSupergroup,
                ),
            ],
        };
        assert!(s.set_limits(ok, t0).is_ok(), "irrelevant kind must not block the update");
    }

    #[test]
    fn set_limits_pending_weight_validation_applies_to_the_matching_kind() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(100, Duration::from_secs(1))],
                chat: vec![
                    WindowLimit::new(30, Duration::from_secs(1)),
                    WindowLimit::for_chat_kind(
                        20,
                        Duration::from_secs(60),
                        WindowChatKind::NonChannel,
                    ),
                    WindowLimit::for_chat_kind(
                        10,
                        Duration::from_secs(60),
                        WindowChatKind::ChannelOrSupergroup,
                    ),
                ],
            },
            aging(),
        );
        let t0 = base();
        // A pending weight-9 job in a CHANNEL chat fits the current 10/min
        // window but not a new ChannelOrSupergroup window of 8.
        let heavy_channel = OutboundMeta {
            weight: NonZeroU32::new(9).unwrap(),
            scope: OutboundScope::Chat(OutboundChatKey::id(-1001234567890)),
            ..global(OutboundPriority::NORMAL)
        };
        assert!(s.enqueue(heavy_channel, OutboundEnqueueMode::Fifo, usize::MAX, None, t0).is_ok());
        let bad = OutboundLimits {
            global: vec![WindowLimit::new(100, Duration::from_secs(1))],
            chat: vec![
                WindowLimit::new(30, Duration::from_secs(1)),
                WindowLimit::for_chat_kind(20, Duration::from_secs(60), WindowChatKind::NonChannel),
                WindowLimit::for_chat_kind(
                    8,
                    Duration::from_secs(60),
                    WindowChatKind::ChannelOrSupergroup,
                ),
            ],
        };
        assert!(matches!(
            s.set_limits(bad, t0),
            Err(SchedulerConfigError::PendingWeightExceedsWindow { .. })
        ));
    }

    #[test]
    fn oversized_weight_is_rejected_at_enqueue() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let heavy = OutboundMeta {
            weight: NonZeroU32::new(2).unwrap(),
            ..global(OutboundPriority::NORMAL)
        };
        // the weight exceeds the window capacity: the job could never be
        // granted, so it is rejected instead of waiting forever
        assert_eq!(
            s.enqueue(heavy, OutboundEnqueueMode::Fifo, usize::MAX, None, t0),
            Err(EnqueueError::WeightExceedsWindow {
                scope: OutboundScope::Global,
                weight: NonZeroU32::new(2).unwrap(),
                capacity: 1,
            })
        );
        // the scheduler state is unchanged and nothing schedules a wake-up
        assert_eq!(s.grant_ready(t0), vec![]);
        assert_eq!(s.next_deadline(t0), SchedulerWakeup::ExternalEvent);
    }

    #[test]
    fn aging_policy_must_span_the_full_priority_range() {
        assert!(matches!(
            SchedulerState::new(
                limits(100),
                AgingPolicy { quantum: Duration::from_secs(1), max_boost: 3 },
            ),
            Err(SchedulerConfigError::AgingCannotReachHighest { max_boost: 3 })
        ));
        // a spanning policy is accepted
        let _ = SchedulerState::new(limits(100), aging()).unwrap();
    }

    #[test]
    fn huge_aging_quantum_is_not_truncated_to_a_premature_wakeup() {
        // 2^64 + 1s nanoseconds: narrowing to u64 (the previous code)
        // truncated this to exactly 1 second and scheduled a promotion
        // wake-up then, while the u128 effective-priority policy saw a
        // ~584-year quantum and granted no boost.
        let quantum = Duration::new(18_446_744_074, 709_551_616);
        assert_eq!(quantum.as_nanos(), (1_u128 << 64) + 1_000_000_000);
        let mut s = scheduler(limits(100), AgingPolicy { quantum, max_boost: u8::MAX });
        let t0 = base();
        let low = fifo(&mut s, global(OutboundPriority::LOWEST), t0);
        // No wake-up may be scheduled within any realistic horizon.
        let hundred_years = Duration::from_secs(100 * 365 * 24 * 60 * 60);
        assert!(
            s.aging_events.iter().all(|Reverse(event)| event.at > t0 + hundred_years),
            "aging wake-up was truncated to a premature deadline"
        );
        // And effective priority agrees: no boost after a few seconds.
        let job = &s.jobs[&low];
        assert_eq!(
            effective_priority(job, &s.aging, t0 + Duration::from_secs(2)),
            job.meta.priority.get()
        );
        // Ordinary progression through the shared policy still works.
        assert_eq!(boost_levels(Duration::from_millis(2500), Duration::from_secs(1), 255), 2);
        assert_eq!(aging_delay(3, Duration::from_secs(1)), Some(Duration::from_secs(3)));
        assert_eq!(aging_delay(1, quantum), Some(quantum));
    }

    #[test]
    fn aging_wakeup_multiplication_overflow_is_checked_not_panicking() {
        // Half of u64::MAX nanoseconds per step, four steps: the old u64
        // multiplication overflowed (panic in debug, wrap in release).
        let quantum = Duration::from_nanos(u64::MAX / 2);
        let mut s = scheduler(limits(100), AgingPolicy { quantum, max_boost: u8::MAX });
        let t0 = base();
        let low = fifo(&mut s, global(OutboundPriority::LOWEST), t0);
        let base_priority = OutboundPriority::LOWEST.get();
        // Fabricate the deep-step case schedule_aging may reach after
        // several promotions: keyed four levels above base.
        s.schedule_aging(CandidateRef::Job(low), base_priority + 3, base_priority, t0);
        let hundred_years = Duration::from_secs(100 * 365 * 24 * 60 * 60);
        assert!(s.aging_events.iter().all(|Reverse(event)| event.at > t0 + hundred_years));
        // The checked delay for four strides is exactly representable.
        assert_eq!(aging_delay(4, quantum), Some(Duration::from_nanos(u64::MAX / 2) * 4));
    }

    #[test]
    fn permanent_block_does_not_hide_later_finite_deadline() {
        let mut s = SchedulerState::new(
            OutboundLimits {
                global: Vec::new(),
                chat: vec![WindowLimit::new(0, Duration::from_secs(1))],
            },
            aging(),
        )
        .unwrap();
        let t0 = base();
        let permanent = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert!(s.grant_ready(t0).is_empty());

        let seed = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![seed]);
        let finite_deadline = t0 + Duration::from_secs(400 * 24 * 60 * 60);
        s.complete(
            seed,
            OutboundCompletion::RetryAfter {
                scope: OutboundScope::Global,
                duration: finite_deadline - t0,
            },
            t0,
            t0,
        );

        let finite = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(s.next_deadline(t0), SchedulerWakeup::At(finite_deadline));
        assert_eq!(jobs(&s.grant_ready(finite_deadline)), vec![finite]);
        assert!(s.jobs.contains_key(&permanent));
    }

    #[test]
    fn zero_capacity_windows_are_valid_but_block_until_reconfigured() {
        let mut s = SchedulerState::new(
            OutboundLimits {
                global: vec![WindowLimit::new(0, Duration::from_secs(1))],
                chat: vec![],
            },
            aging(),
        )
        .unwrap();
        let t0 = base();
        let job = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(s.next_deadline(t0), SchedulerWakeup::ExternalEvent);

        s.set_limits(
            OutboundLimits {
                global: vec![WindowLimit::new(1, Duration::from_secs(1))],
                chat: vec![],
            },
            t0,
        )
        .unwrap();
        assert_eq!(jobs(&s.grant_ready(t0)), vec![job]);
    }

    #[test]
    fn invalid_window_configs_are_rejected() {
        assert!(matches!(
            SchedulerState::new(
                OutboundLimits { global: vec![WindowLimit::new(1, Duration::ZERO)], chat: vec![] },
                aging(),
            ),
            Err(SchedulerConfigError::ZeroWindowDuration)
        ));
        assert!(matches!(
            SchedulerState::new(
                limits(100),
                AgingPolicy { quantum: Duration::ZERO, max_boost: u8::MAX },
            ),
            Err(SchedulerConfigError::ZeroAgingQuantum)
        ));
    }

    #[test]
    fn empty_chat_window_set_admits_everything() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(1, Duration::from_secs(1))],
                chat: vec![],
            },
            aging(),
        );
        let t0 = base();
        let a = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        // the empty set admits everything and is pruned right away
        assert!(s.chat_window_sets.is_empty());
    }

    #[test]
    fn multiple_windows_in_one_set_all_must_pass() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![
                    WindowLimit::new(1, Duration::from_secs(1)),
                    WindowLimit::new(1, Duration::from_secs(5)),
                ],
                chat: vec![],
            },
            aging(),
        );
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]); // both windows consumed
        let b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
        // the candidate is ready when the *last* blocking window frees it
        match s.next_deadline(t0) {
            SchedulerWakeup::At(at) => assert_eq!(at, t0 + Duration::from_secs(5)),
            other => panic!("expected a future wake-up, got {other:?}"),
        }
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(5))), vec![b]);
    }

    #[test]
    fn delayed_replacement_waits_for_its_own_not_before() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let a_outcome = s
            .enqueue(
                global(OutboundPriority::NORMAL),
                OutboundEnqueueMode::ReplacePending { user_key: 7 },
                usize::MAX,
                Some(t0 + Duration::from_secs(10)),
                t0,
            )
            .unwrap();
        assert_eq!(a_outcome.superseded, None);
        let a = a_outcome.job;
        let b_outcome = s
            .enqueue(
                global(OutboundPriority::NORMAL),
                OutboundEnqueueMode::ReplacePending { user_key: 7 },
                usize::MAX,
                Some(t0 + Duration::from_secs(20)),
                t0,
            )
            .unwrap();
        assert_eq!(b_outcome.superseded, Some(a));
        let b = b_outcome.job;
        // the old deadline does not leak into the replacement
        assert!(s.grant_ready(t0 + Duration::from_secs(10)).is_empty());
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(20))), vec![b]);
    }

    #[test]
    fn delayed_replacement_keeps_blocking_its_lane() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let scope = OutboundScope::Chat(OutboundChatKey::id(1));
        let old_outcome = s
            .enqueue(
                meta(scope.clone(), lane, OutboundPriority::NORMAL),
                OutboundEnqueueMode::ReplacePending { user_key: 1 },
                usize::MAX,
                Some(t0 + Duration::from_secs(10)),
                t0,
            )
            .unwrap();
        assert_eq!(old_outcome.superseded, None);
        let old = old_outcome.job;
        let fresh_outcome = s
            .enqueue(
                meta(scope.clone(), lane, OutboundPriority::NORMAL),
                OutboundEnqueueMode::ReplacePending { user_key: 1 },
                usize::MAX,
                Some(t0 + Duration::from_secs(20)),
                t0,
            )
            .unwrap();
        assert_eq!(fresh_outcome.superseded, Some(old));
        let fresh = fresh_outcome.job;
        let later = fifo(&mut s, meta(scope.clone(), lane, OutboundPriority::CRITICAL), t0);
        // the delayed lane head blocks the whole lane regardless of priority
        assert!(s.grant_ready(t0 + Duration::from_secs(10)).is_empty());
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(20))), vec![fresh]);
        s.complete(
            fresh,
            OutboundCompletion::Success,
            t0 + Duration::from_secs(20),
            t0 + Duration::from_secs(20),
        );
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(20))), vec![later]);
    }

    #[test]
    fn stale_delayed_counter_stays_consistent() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let not_before = t0 + Duration::from_secs(60);
        let mut ids = Vec::new();
        for i in 0..20u64 {
            ids.push(
                s.enqueue(
                    global(OutboundPriority::NORMAL),
                    OutboundEnqueueMode::ReplacePending { user_key: i },
                    usize::MAX,
                    Some(not_before),
                    t0,
                )
                .unwrap()
                .job,
            );
        }
        // a delayed job cancelled after the last compaction leaves a stale
        // heap entry that must be dropped exactly once at promotion time
        s.cancel(ids[19], t0);
        assert_eq!(jobs(&s.grant_ready(not_before)), ids[..19]);
    }

    #[test]
    fn ordered_start_waits_for_start_but_not_completion() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let first =
            ordered_fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);
        let second =
            ordered_fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);

        assert_eq!(jobs(&s.grant_ready(t0)), vec![first]);
        assert!(s.grant_ready(t0).is_empty(), "ordered lane must wait for start");

        s.start(first, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![second]);
    }

    #[test]
    fn serial_lane_still_waits_for_completion() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let first = fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);
        let second = fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);

        assert_eq!(jobs(&s.grant_ready(t0)), vec![first]);
        s.start(first, t0);
        assert!(s.grant_ready(t0).is_empty(), "serial lane must ignore start");

        s.complete(first, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![second]);
    }

    #[test]
    fn ordered_start_completion_does_not_release_a_newer_job() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let first =
            ordered_fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);
        let second =
            ordered_fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);
        let third =
            ordered_fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);

        assert_eq!(jobs(&s.grant_ready(t0)), vec![first]);
        s.start(first, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![second]);

        s.complete(first, OutboundCompletion::Success, t0, t0);
        assert!(s.grant_ready(t0).is_empty(), "old completion released the newer job");

        s.complete(second, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![third]);
    }

    #[test]
    fn ordered_start_drop_before_start_releases_the_lane() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let first =
            ordered_fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);
        let second =
            ordered_fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);

        assert_eq!(jobs(&s.grant_ready(t0)), vec![first]);
        s.complete(first, OutboundCompletion::CancelledAfterGrant, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![second]);
    }

    #[test]
    fn ordered_start_duplicate_start_is_harmless() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let first =
            ordered_fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);
        let second =
            ordered_fifo(&mut s, meta(OutboundScope::Global, lane, OutboundPriority::NORMAL), t0);

        assert_eq!(jobs(&s.grant_ready(t0)), vec![first]);
        s.start(first, t0);
        s.start(first, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![second]);
        s.start(first, t0);
        s.complete(first, OutboundCompletion::Success, t0, t0);
        assert!(s.grant_ready(t0).is_empty(), "late duplicate start changed the lane");
    }

    #[test]
    fn lane_fifo_survives_order_wraparound() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = OutboundLaneKey(1);
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        // make the lane's own order counter wrap around
        s.lanes.insert(
            lane,
            LaneState {
                origin: JobId(0),
                pending: BTreeSet::new(),
                mode: OutboundLaneMode::Serial,
                in_flight: None,
                in_flight_count: 0,
                next_order: u64::MAX - 1,
                stale: 0,
                in_candidate_heap: false,
                candidate_effective: 0,
                in_blocked_heap: false,
                blocked_generation: 0,
            },
        );
        let a = fifo(&mut s, meta(chat.clone(), Some(lane), OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, meta(chat.clone(), Some(lane), OutboundPriority::NORMAL), t0);
        let c = fifo(&mut s, meta(chat.clone(), Some(lane), OutboundPriority::NORMAL), t0);
        // the lane is strictly FIFO across the counter wraparound
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        s.complete(a, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![b]);
        s.complete(b, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![c]);
    }

    #[test]
    fn lane_order_rebase_at_base_zero_keeps_fifo() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = OutboundLaneKey(1);
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let head = fifo(&mut s, meta(chat.clone(), Some(lane), OutboundPriority::NORMAL), t0);
        // churn behind the head: superseded records stay as stale entries
        let mut live = None;
        for _ in 0..5u64 {
            let outcome = s
                .enqueue(
                    meta(chat.clone(), Some(lane), OutboundPriority::NORMAL),
                    OutboundEnqueueMode::ReplacePending { user_key: 1 },
                    usize::MAX,
                    None,
                    t0,
                )
                .unwrap();
            live = Some(outcome.job);
        }
        // simulate the wrap: the counter is 0 while a live order-0 head is
        // still pending (a window shift by the head order would overflow)
        s.lanes.get_mut(&lane).unwrap().next_order = 0;
        let fresh = fifo(&mut s, meta(chat.clone(), Some(lane), OutboundPriority::NORMAL), t0);
        // the dense rebase keeps the FIFO order across the wrap
        assert_eq!(jobs(&s.grant_ready(t0)), vec![head]);
        s.complete(head, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![live.unwrap()]);
        s.complete(live.unwrap(), OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![fresh]);
    }

    #[test]
    fn cancelling_a_lanes_only_job_removes_the_lane() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = OutboundLaneKey(1);
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = fifo(&mut s, meta(chat.clone(), Some(lane), OutboundPriority::NORMAL), t0);
        s.cancel(a, t0);
        assert!(!s.lanes.contains_key(&lane), "an empty lane retires immediately");
        assert_eq!(s.snapshot().pending, 0);
        // Recreate the lane before the obsolete candidate key is drained.
        // An old representative cannot change or clear the fresh identity.
        let fresh = fifo(&mut s, meta(chat, Some(lane), OutboundPriority::NORMAL), t0);
        assert_eq!(s.lanes[&lane].origin, fresh);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![fresh]);
        s.complete(fresh, OutboundCompletion::Success, t0, t0);
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(s.snapshot().pending, 0);
        assert!(!s.lanes.contains_key(&lane));
    }

    #[test]
    fn churn_behind_a_blocked_top_candidate_is_parked_and_bounded() {
        let mut s = scheduler(limits(10), aging());
        let t0 = base();
        // fill the global window so that a weight-10 job cannot fit now
        let lights: Vec<_> =
            (0..10).map(|_| fifo(&mut s, global(OutboundPriority::NORMAL), t0)).collect();
        assert_eq!(jobs(&s.grant_ready(t0)), lights);
        // a heavy job that cannot fit now
        let heavy = OutboundMeta {
            weight: NonZeroU32::new(10).unwrap(),
            ..global(OutboundPriority::NORMAL)
        };
        let heavy_job = fifo(&mut s, heavy, t0);
        // latest-wins churn behind it: every replacement supersedes the
        // previous pending job
        let mut live = None;
        for _ in 0..100u64 {
            let outcome = s
                .enqueue(
                    global(OutboundPriority::NORMAL),
                    OutboundEnqueueMode::ReplacePending { user_key: 7 },
                    usize::MAX,
                    None,
                    t0,
                )
                .unwrap();
            live = Some(outcome.job);
        }
        s.grant_ready(t0);
        // the heavy candidate is blocked (reserving the window) and the
        // churn tail is parked in the reservation queue; no candidates
        // remain in the heap
        assert_eq!(s.blocked.len(), 1, "the heavy job must be the blocked head");
        let parked = s
            .reservations
            .get(&WindowRef::Global)
            .map(|reservation| reservation.queue.len())
            .unwrap_or(0);
        assert_eq!(parked, 1, "the churn tail must be parked, got {parked}");
        assert!(s.candidates.is_empty(), "no candidates may remain after grant_ready");
        // once the window drains, the heavy job is granted first; the tail
        // waits for the window to free again
        let t1 = t0 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t1)), vec![heavy_job]);
        assert_eq!(jobs(&s.grant_ready(t1 + Duration::from_secs(1))), vec![live.unwrap()]);
    }

    #[test]
    fn churn_behind_a_live_lane_head_stays_bounded() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        // a live delayed lane head blocks the lane and the compaction
        let _head = s
            .enqueue(
                meta(chat.clone(), lane, OutboundPriority::NORMAL),
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                Some(t0 + Duration::from_secs(60)),
                t0,
            )
            .unwrap()
            .job;
        // latest-wins churn behind the head
        for _ in 0..100u64 {
            let _ = s
                .enqueue(
                    meta(chat.clone(), lane, OutboundPriority::NORMAL),
                    OutboundEnqueueMode::ReplacePending { user_key: 1 },
                    usize::MAX,
                    None,
                    t0,
                )
                .unwrap();
        }
        s.grant_ready(t0); // triggers the lane compaction
        let lane_state = s.lanes.get(&OutboundLaneKey(1)).unwrap();
        assert!(
            lane_state.pending.len() <= 3,
            "lane pending grew to {} entries",
            lane_state.pending.len()
        );
    }

    /// Stress test for the mass-grant path: two delayed groups whose
    /// sequence order diverges from their aging order, so every grant used
    /// to remove a job from the middle of the sequence-ordered queue. A
    /// quadratic removal loop takes minutes at this size; the lazy
    /// ready/lane structures keep it linear. Run manually.
    #[test]
    #[ignore = "stress: run manually to verify the grant path has no quadratic removal"]
    fn mass_grant_of_promoted_delayed_jobs_stays_linear() {
        let mut s = scheduler(limits(100_000), aging());
        let t0 = base();
        let job_count = 50_000u64;
        // group 1: early sequences, promoted only at t0 + 100s
        for _ in 0..job_count {
            let _ = s
                .enqueue(
                    global(OutboundPriority::NORMAL),
                    OutboundEnqueueMode::Fifo,
                    usize::MAX,
                    Some(t0 + Duration::from_secs(100)),
                    t0,
                )
                .unwrap();
        }
        // group 2: later sequences, promoted at t0 + 1s and aged longer
        for _ in 0..job_count {
            let _ = s
                .enqueue(
                    global(OutboundPriority::NORMAL),
                    OutboundEnqueueMode::Fifo,
                    usize::MAX,
                    Some(t0 + Duration::from_secs(1)),
                    t0,
                )
                .unwrap();
        }
        // the global penalty keeps the already-ready group 2 waiting
        s.penalize(OutboundScope::Global, t0 + Duration::from_secs(100));
        assert!(s.grant_ready(t0 + Duration::from_secs(1)).is_empty());

        let started = Instant::now();
        let granted = s.grant_ready(t0 + Duration::from_secs(100));
        let elapsed = started.elapsed();
        assert!(elapsed < Duration::from_secs(10), "grant_ready took {elapsed:?}");
        assert_eq!(granted.len(), job_count as usize * 2);
    }

    #[test]
    fn delayed_to_ready_replacement_restarts_aging() {
        let mut s = scheduler(
            limits(100),
            AgingPolicy { quantum: Duration::from_millis(1), max_boost: u8::MAX },
        );
        let t0 = base();
        let _old = s
            .enqueue(
                global(OutboundPriority::LOWEST),
                OutboundEnqueueMode::ReplacePending { user_key: 7 },
                usize::MAX,
                Some(t0 + Duration::from_millis(100)),
                t0,
            )
            .unwrap()
            .job;
        // the delayed job is replaced by an immediate one at t0 + 90
        let fresh = s
            .enqueue(
                global(OutboundPriority::LOWEST),
                OutboundEnqueueMode::ReplacePending { user_key: 7 },
                usize::MAX,
                None,
                t0 + Duration::from_millis(90),
            )
            .unwrap()
            .job;
        // a mid-priority job enqueued at the same moment
        let mid = s
            .enqueue(
                global(OutboundPriority::new(50)),
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                t0 + Duration::from_millis(90),
            )
            .unwrap()
            .job;
        // at t0 + 91 the fresh job has waited 1ms (boost 1) while the mid
        // job sits at 50: with the old bug the fresh job inherited the
        // delayed job's ready_at (boost 91) and would overtake the mid job
        let granted = jobs(&s.grant_ready(t0 + Duration::from_millis(91)));
        assert_eq!(granted, vec![mid, fresh]);
    }

    #[test]
    fn cancelling_many_delayed_jobs_compacts_the_heap() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let not_before = t0 + Duration::from_secs(60);
        let mut ids = Vec::new();
        for _ in 0..10_000u64 {
            ids.push(
                s.enqueue(
                    global(OutboundPriority::NORMAL),
                    OutboundEnqueueMode::Fifo,
                    usize::MAX,
                    Some(not_before),
                    t0,
                )
                .unwrap()
                .job,
            );
        }
        // a cancel-only churn must not leave a bloated heap behind
        for id in &ids {
            s.cancel(*id, t0);
        }
        assert_eq!(jobs(&s.grant_ready(not_before + Duration::from_secs(1))), vec![]);
        assert!(s.delayed.is_empty(), "the delayed heap must be compacted");
    }

    #[test]
    fn parked_head_preserves_queue_order_across_window_refill() {
        // Pinned invariant: after the heavy reservation owner is granted
        // and refills the window, the parked head is not granted before
        // the window deadline and keeps its queue position against fresh
        // same-priority traffic. (`rearm_reservations` runs after the
        // grant consumed the window, per its contract; see the NOTE below
        // for why the exact ordering is not observable in this scenario.)
        let mut s = scheduler(limits(10), aging());
        let t0 = base();
        for _ in 0..9 {
            fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        }
        s.grant_ready(t0); // used = 9
        let heavy = s
            .enqueue(
                OutboundMeta {
                    weight: NonZeroU32::new(10).unwrap(),
                    ..global(OutboundPriority::NORMAL)
                },
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                t0,
            )
            .unwrap()
            .job;
        s.grant_ready(t0); // heavy -> Blocked (owner окна)
        let light = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        s.grant_ready(t0); // light -> Reserved (parked)

        // Окно истекает: heavy получает grant и заполняет его целиком.
        let t1 = t0 + Duration::from_secs(61);
        let grants = s.grant_ready(t1);
        assert_eq!(jobs(&grants), vec![heavy]);

        // Новый кандидат в промежутке до освобождения окна не должен
        // обойти parked light: reservation удерживается до earliest_for
        // против СВЕЖЕГО debit (used = 10), т.е. до конца окна, и fresh
        // паркуется в той же queue ПОСЛЕ light.
        //
        // NOTE: candidate priority intentionally matches light (NORMAL):
        // with a higher-priority fresh the arbitration after the window
        // frees is decided by effective priority regardless of the rearm
        // order (an expired reservation is drained by `promote_reservations`
        // before the grant, and a Pass inside a window with an active
        // reservation is impossible), so the CRITICAL variant does not
        // distinguish the orders. This test pins the observable invariant:
        // the parked head is never granted before the rearmed deadline and
        // keeps its queue position.
        let fresh = fifo(&mut s, global(OutboundPriority::NORMAL), t1);
        assert!(s.grant_ready(t1).is_empty());

        // Освобождение: light (первый в reservation queue) идёт раньше
        // fresh (по sequence).
        let t2 = t1 + Duration::from_secs(61);
        assert_eq!(jobs(&s.grant_ready(t2)), vec![light, fresh]);
    }

    #[test]
    fn heavy_aged_job_is_not_starved_by_light_traffic() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(10, Duration::from_secs(1))],
                chat: vec![],
            },
            AgingPolicy { quantum: Duration::from_millis(1), max_boost: u8::MAX },
        );
        let t0 = base();
        // five light jobs occupy half of the window
        let lights: Vec<_> =
            (0..5).map(|_| fifo(&mut s, global(OutboundPriority::NORMAL), t0)).collect();
        assert_eq!(jobs(&s.grant_ready(t0)), lights); // window 5/10
                                                      // a heavy job has been waiting long enough to age to the top
        let heavy = OutboundMeta {
            weight: NonZeroU32::new(10).unwrap(),
            ..global(OutboundPriority::LOWEST)
        };
        let heavy_job = s
            .enqueue(
                heavy,
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                t0 - Duration::from_millis(256),
            )
            .unwrap()
            .job;
        // an endless stream of light jobs keeps arriving, one per tick
        let mut granted_heavy = false;
        for i in 1..=1200u64 {
            let t = t0 + Duration::from_millis(i);
            let _ = fifo(&mut s, global(OutboundPriority::NORMAL), t);
            if jobs(&s.grant_ready(t)).contains(&heavy_job) {
                granted_heavy = true;
                break;
            }
        }
        assert!(granted_heavy, "the heavy aged job must be granted within finite time");
    }

    /// Stress test for the rate-limited gradual drain: with capacity 1 and
    /// one grant per tick, a full collect+sort per call would be
    /// quadratic. Run manually.
    #[test]
    #[ignore = "stress: run manually to verify the gradual drain has no quadratic arbitration"]
    fn gradual_drain_of_many_jobs_stays_linear() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(1, Duration::from_millis(1))],
                chat: vec![],
            },
            aging(),
        );
        let t0 = base();
        let job_count = 50_000u64;
        for _ in 0..job_count {
            let _ = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        }
        let started = Instant::now();
        let mut granted = 0usize;
        for i in 1..=job_count {
            granted += jobs(&s.grant_ready(t0 + Duration::from_millis(i))).len();
        }
        let elapsed = started.elapsed();
        assert_eq!(granted, job_count as usize, "every job must be granted");
        assert!(elapsed < Duration::from_secs(10), "gradual drain took {elapsed:?}");
    }

    #[test]
    fn cancelling_a_parked_lane_head_wakes_the_next_lane_job() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat1 = OutboundScope::Chat(OutboundChatKey::id(1));
        let chat2 = OutboundScope::Chat(OutboundChatKey::id(2));
        // a chat-1 job fills both windows
        let a = fifo(&mut s, meta(chat1.clone(), None, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        // a second chat-1 job is blocked and reserves the global window
        let b = fifo(&mut s, meta(chat1.clone(), None, OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
        // a lane head is parked by the reservation and then cancelled
        let head = fifo(&mut s, meta(chat2.clone(), lane, OutboundPriority::NORMAL), t0);
        let next = fifo(&mut s, meta(chat2.clone(), lane, OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
        s.cancel(head, t0);
        // when the reservation expires the woken jobs drain in FIFO order:
        // b (older), then the lane's next head (the parked one was dead)
        let t1 = t0 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t1)), vec![b]);
        assert_eq!(jobs(&s.grant_ready(t1 + Duration::from_secs(1))), vec![next]);
    }

    #[test]
    fn replacing_a_queued_lane_head_rekeys_the_candidate() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        // a critical lane head is queued, then replaced by a low-priority
        // job while it is already in the candidate heap
        let old = s
            .enqueue(
                meta(chat.clone(), Some(OutboundLaneKey(1)), OutboundPriority::CRITICAL),
                OutboundEnqueueMode::ReplacePending { user_key: 1 },
                usize::MAX,
                None,
                t0,
            )
            .unwrap()
            .job;
        let fresh_outcome = s
            .enqueue(
                meta(chat.clone(), Some(OutboundLaneKey(1)), OutboundPriority::LOWEST),
                OutboundEnqueueMode::ReplacePending { user_key: 1 },
                usize::MAX,
                None,
                t0,
            )
            .unwrap();
        assert_eq!(fresh_outcome.superseded, Some(old));
        let fresh = fresh_outcome.job;
        // a normal job in another lane
        let other = fifo(
            &mut s,
            meta(chat.clone(), Some(OutboundLaneKey(2)), OutboundPriority::NORMAL),
            t0,
        );
        // the replacement must not overtake the other lane's normal job
        assert_eq!(jobs(&s.grant_ready(t0)), vec![other, fresh]);
    }

    #[test]
    fn repeatedly_replacing_a_queued_lane_head_rekeys_the_candidate() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        // CRITICAL -> LOWEST -> CRITICAL replacements of the queued head
        let a = s
            .enqueue(
                meta(chat.clone(), Some(OutboundLaneKey(1)), OutboundPriority::CRITICAL),
                OutboundEnqueueMode::ReplacePending { user_key: 1 },
                usize::MAX,
                None,
                t0,
            )
            .unwrap()
            .job;
        let b_outcome = s
            .enqueue(
                meta(chat.clone(), Some(OutboundLaneKey(1)), OutboundPriority::LOWEST),
                OutboundEnqueueMode::ReplacePending { user_key: 1 },
                usize::MAX,
                None,
                t0,
            )
            .unwrap();
        assert_eq!(b_outcome.superseded, Some(a));
        let c_outcome = s
            .enqueue(
                meta(chat.clone(), Some(OutboundLaneKey(1)), OutboundPriority::CRITICAL),
                OutboundEnqueueMode::ReplacePending { user_key: 1 },
                usize::MAX,
                None,
                t0,
            )
            .unwrap();
        assert_eq!(c_outcome.superseded, Some(b_outcome.job));
        // a normal job in another lane
        let other = fifo(
            &mut s,
            meta(chat.clone(), Some(OutboundLaneKey(2)), OutboundPriority::NORMAL),
            t0,
        );
        // the final replacement is CRITICAL: it must beat the other lane
        assert_eq!(jobs(&s.grant_ready(t0)), vec![c_outcome.job, other]);
    }

    #[test]
    fn sequence_rebase_at_zero_with_stale_candidates_does_not_panic() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        // a live job holds sequence 0
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(a, JobId(0));
        // a cancelled job leaves a stale candidate entry behind
        let b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        s.cancel(b, t0);
        // the counter is about to wrap with a live sequence 0: the next
        // enqueue triggers the dense rebase, which must not panic on the
        // stale candidate entry
        s.next_sequence = u64::MAX;
        let c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a, c]);
    }

    #[test]
    fn sequence_rebase_at_zero_keeps_a_lane_head_after_cancel() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        // a live unlaned job holds sequence 0
        let live = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        // two lane jobs; the head is cancelled and stays as a stale entry
        let a = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        s.cancel(a, t0);
        // force the dense rebase while the stale head is still in pending
        s.next_sequence = u64::MAX;
        let c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        // the lane's next head must still be granted, in FIFO order
        assert_eq!(jobs(&s.grant_ready(t0)), vec![live, b, c]);
    }

    #[test]
    fn sequence_rebase_at_zero_keeps_a_delayed_replacement_live() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        // a live unlaned job holds sequence 0
        let live = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        // a delayed latest-wins slot: the superseded job leaves a stale
        // heap entry that shares its sequence with the replacement
        let not_before = t0 + Duration::from_secs(60);
        let a = s
            .enqueue(
                global(OutboundPriority::CRITICAL),
                OutboundEnqueueMode::ReplacePending { user_key: 7 },
                usize::MAX,
                Some(not_before),
                t0,
            )
            .unwrap()
            .job;
        let b_outcome = s
            .enqueue(
                global(OutboundPriority::CRITICAL),
                OutboundEnqueueMode::ReplacePending { user_key: 7 },
                usize::MAX,
                Some(not_before),
                t0,
            )
            .unwrap();
        assert_eq!(b_outcome.superseded, Some(a));
        // force the dense rebase
        s.next_sequence = u64::MAX;
        let c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        // the delayed replacement must still be promoted at its deadline
        // (outranking the aged NORMAL jobs), and the stale entry must not
        // underflow the stale counter
        assert_eq!(
            jobs(&s.grant_ready(not_before + Duration::from_secs(1))),
            vec![b_outcome.job, live, c]
        );
    }

    #[test]
    fn sequence_rebase_nonzero_with_stale_candidate_below_min_does_not_panic() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        // a cancelled job leaves a stale candidate entry with sequence 0,
        // below the live minimum (1): subtracting the minimum from every
        // stored key would underflow this entry
        let stale = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        s.cancel(stale, t0);
        let live = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(s.jobs[&live].sequence, 1);
        s.next_sequence = u64::MAX;
        let c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(s.stale_candidates, 0, "rebuild dropped the stale entry");
        assert!(s.candidates.iter().all(|key| match key.reference {
            CandidateRef::Job(job_id) => s.jobs[&job_id].sequence == key.sequence,
            CandidateRef::Lane(_) => true,
        }));
        assert_eq!(jobs(&s.grant_ready(t0)), vec![live, c]);
    }

    #[test]
    fn sequence_rebase_nonzero_keeps_a_lane_head_after_cancel() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        // shift the live minimum above zero with a cancelled sequence 0
        let stale = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        s.cancel(stale, t0);
        let live = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        // two lane jobs; the head is cancelled and stays as a stale entry
        // whose candidate key carries the head's (below-minimum) sequence
        let a = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        let b = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        s.cancel(a, t0);
        s.next_sequence = u64::MAX;
        let c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        // the lane's next head must still be granted, in FIFO order
        assert_eq!(jobs(&s.grant_ready(t0)), vec![live, b, c]);
    }

    #[test]
    fn sequence_rebase_nonzero_keeps_a_delayed_replacement_live() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        // shift the live minimum above zero with a cancelled sequence 0
        let stale = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        s.cancel(stale, t0);
        let live = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        // a delayed latest-wins slot: the superseded job leaves a stale
        // heap entry that shares its sequence with the replacement
        let not_before = t0 + Duration::from_secs(60);
        let a = s
            .enqueue(
                global(OutboundPriority::CRITICAL),
                OutboundEnqueueMode::ReplacePending { user_key: 7 },
                usize::MAX,
                Some(not_before),
                t0,
            )
            .unwrap()
            .job;
        let b_outcome = s
            .enqueue(
                global(OutboundPriority::CRITICAL),
                OutboundEnqueueMode::ReplacePending { user_key: 7 },
                usize::MAX,
                Some(not_before),
                t0,
            )
            .unwrap();
        assert_eq!(b_outcome.superseded, Some(a));
        // a cancelled delayed job leaves another stale delayed entry
        let cancelled_delayed = s
            .enqueue(
                global(OutboundPriority::CRITICAL),
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                Some(not_before),
                t0,
            )
            .unwrap()
            .job;
        s.cancel(cancelled_delayed, t0);
        s.next_sequence = u64::MAX;
        let c = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(s.stale_delayed, 0, "rebuild dropped the stale entries");
        assert!(s.delayed.iter().all(|Reverse(d)| {
            s.jobs.get(&d.job).is_some_and(|job| job.sequence == d.sequence)
        }));
        // the delayed replacement must still be promoted at its deadline
        // (outranking the aged NORMAL jobs), and neither stale entry may
        // surface or underflow the stale counter
        assert_eq!(
            jobs(&s.grant_ready(not_before + Duration::from_secs(1))),
            vec![b_outcome.job, live, c]
        );
    }

    #[test]
    fn parked_candidates_join_active_chat_hold_and_preserve_cross_scope_progress() {
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(1, Duration::from_secs(1))],
                chat: vec![WindowLimit::new(1, Duration::from_secs(60))],
            },
            aging(),
        );
        let t0 = base();
        let chat1 = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = fifo(&mut s, meta(chat1.clone(), None, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        // a global job is blocked by the global window: the global hold
        // expires at t0 + 1s
        let g = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
        // two chat-1 jobs park in the (active) global hold
        let c1 = fifo(&mut s, meta(chat1.clone(), None, OutboundPriority::CRITICAL), t0);
        let c2 = fifo(&mut s, meta(chat1.clone(), None, OutboundPriority::CRITICAL), t0);
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(s.reservations.get(&WindowRef::Global).map(|r| r.queue.len()), Some(2));
        // a third chat-1 job arrives at the expiry tick
        let c3 = fifo(
            &mut s,
            meta(chat1.clone(), None, OutboundPriority::CRITICAL),
            t0 + Duration::from_secs(1),
        );
        // A due global hold offers c1; c1 blocks on the chat window.
        // Before further arbitration, the same-pass refresh offers c2:
        // both c2 and fresh c3 must park in the active chat hold in
        // FIFO order. Expired global holds cannot capture candidates.
        let t1 = t0 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t1)), vec![g]);
        let chat_window = WindowRef::Chat(OutboundChatKey::id(1));
        let hold = &s.reservations[&chat_window];
        assert_eq!(hold.owner_job, Some(c1));
        assert_eq!(hold.until, t0 + Duration::from_secs(60));
        assert_eq!(hold.queue.iter().copied().collect::<Vec<_>>(), vec![c2, c3]);
        assert_eq!(s.jobs[&c2].parked_in.as_ref(), Some(&chat_window));
        assert_eq!(s.jobs[&c3].parked_in.as_ref(), Some(&chat_window));
        assert!(!s.reservations.contains_key(&WindowRef::Global));
        assert_eq!(s.snapshot().pending, 3);

        // Independent chat traffic is unaffected by this chat-only hold
        // once the shared global debit expires. The blocked chat must
        // still honor its own, longer window exactly.
        s.complete(g, OutboundCompletion::Success, t1, t1);
        let t2 = t1 + Duration::from_secs(1);
        let other = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(2)), None, OutboundPriority::CRITICAL),
            t2,
        );
        assert_eq!(jobs(&s.grant_ready(t2)), vec![other]);
        s.complete(other, OutboundCompletion::Success, t2, t2);
        for (index, id) in [c1, c2, c3].into_iter().enumerate() {
            let at = t0 + Duration::from_secs(60 * (index as u64 + 1));
            assert!(s.grant_ready(at - Duration::from_millis(1)).is_empty());
            assert_eq!(jobs(&s.grant_ready(at)), vec![id]);
            s.complete(id, OutboundCompletion::Success, at, at);
            assert!(s.grant_ready(at).is_empty());
        }
        assert_eq!(s.snapshot().pending, 0);
    }

    #[test]
    fn cancelling_a_blocked_lane_head_keeps_stale_accounting_consistent() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        // Заполнить окно, чтобы голова lane была заблокирована.
        let a = fifo(&mut s, meta(chat.clone(), None, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        let b = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        let c = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        s.grant_ready(t0); // b (голова lane) -> blocked (entry Lane(lane))
                           // Отмена головы при живом наследнике: свежая нода будит lane
                           // немедленно; устаревшая (generation mismatch) вычищается
                           // компакцией прямо в cancel.
        s.cancel(b, t0);
        assert_eq!(s.stale_blocked, 0);
        assert_eq!(s.blocked.len(), 1);
        s.next_deadline(t0); // без паники
                             // Отмена последнего живого job lane: entry умирает; компакция в
                             // cancel вычищает его и сбрасывает счётчик — underflow невозможен.
        s.cancel(c, t0);
        assert!(s.blocked.is_empty());
        s.next_deadline(t0); // без паники
    }

    #[test]
    fn cancelling_a_blocked_lane_head_re_admits_the_surviving_successor() {
        let mut s = scheduler(limits(10), aging());
        let t0 = base();
        for _ in 0..9 {
            fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        }
        s.grant_ready(t0); // used = 9
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let heavy = OutboundMeta {
            weight: NonZeroU32::new(10).unwrap(),
            ..meta(chat.clone(), lane, OutboundPriority::NORMAL)
        };
        let heavy_job =
            s.enqueue(heavy, OutboundEnqueueMode::Fifo, usize::MAX, None, t0).unwrap().job;
        let light = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        s.grant_ready(t0); // heavy -> blocked (entry Lane(lane)); light ждёт за ним
                           // Отмена тяжелой головы: лёгкий наследник обязан пройти немедленно,
                           // а не ждать фантомный дедлайн старой головы.
        s.cancel(heavy_job, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![light]);
    }

    #[test]
    fn both_limit_rebuilds_retire_old_owner_links() {
        for lane in [None, Some(OutboundLaneKey(1))] {
            for refund_before_rebuild in [false, true] {
                for rebuild_class in [false, true] {
                    let mut s = scheduler(limits(1), aging());
                    let t0 = base();
                    let chat = OutboundScope::Chat(OutboundChatKey::id(1));
                    let running = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
                    assert_eq!(jobs(&s.grant_ready(t0)), vec![running]);
                    let waiting = fifo(&mut s, meta(chat, lane, OutboundPriority::NORMAL), t0);
                    assert!(s.grant_ready(t0).is_empty());
                    assert!(s.jobs[&waiting].reservation_owner.is_some());

                    if refund_before_rebuild {
                        s.complete(running, OutboundCompletion::NoRequest, t0, t0);
                    }
                    if rebuild_class {
                        s.set_class_limits(OutboundClassLimits::default(), t0).unwrap();
                    } else {
                        s.set_limits(limits(1), t0).unwrap();
                    }
                    assert!(s.reservations.is_empty());
                    assert_eq!(
                        s.jobs[&waiting].reservation_owner, None,
                        "lane={lane:?}, refund_before_rebuild={refund_before_rebuild}, \
                         rebuild_class={rebuild_class}"
                    );

                    if !refund_before_rebuild {
                        assert!(s.grant_ready(t0).is_empty());
                        s.complete(running, OutboundCompletion::NoRequest, t0, t0);
                    }
                    assert_eq!(jobs(&s.grant_ready(t0)), vec![waiting]);
                }
            }
        }
    }

    #[test]
    fn parked_index_rebuild_drains_only_current_locations() {
        for class_rebuild in [false, true] {
            for disposition in [0, 1, 2] {
                let limits = OutboundLimits {
                    global: vec![WindowLimit::new(3, Duration::from_secs(5))],
                    chat: vec![WindowLimit::new(1, Duration::from_secs(10))],
                };
                let mut s = scheduler(limits.clone(), aging());
                let t0 = base();
                let chat = OutboundScope::Chat(OutboundChatKey::id(1));
                let debit = fifo(&mut s, meta(chat.clone(), None, OutboundPriority::NORMAL), t0);
                assert_eq!(jobs(&s.grant_ready(t0)), vec![debit]);
                let peer_meta = meta(chat, None, OutboundPriority::NORMAL);
                let peer = replace(&mut s, peer_meta.clone(), 42, t0).job;
                assert!(s.grant_ready(t0).is_empty());
                let initial_block = s
                    .blocked
                    .iter()
                    .find(|node| node.0.reference == CandidateRef::Job(peer))
                    .unwrap()
                    .0;
                assert!(s.blocked_node_alive(initial_block));
                let filler = fifo(
                    &mut s,
                    OutboundMeta {
                        weight: NonZeroU32::new(2).unwrap(),
                        ..global(OutboundPriority::NORMAL)
                    },
                    t0,
                );
                assert_eq!(jobs(&s.grant_ready(t0)), vec![filler]);
                let owner = fifo(
                    &mut s,
                    OutboundMeta {
                        weight: NonZeroU32::new(3).unwrap(),
                        ..global(OutboundPriority::HIGHEST)
                    },
                    t0,
                );
                assert!(s.grant_ready(t0).is_empty());
                s.complete(debit, OutboundCompletion::NoRequest, t0, t0);
                assert!(s.grant_ready(t0).is_empty());
                assert!(!s.blocked_node_alive(initial_block));
                assert_eq!(s.jobs[&peer].parked_in, Some(WindowRef::Global));
                let age_at = t0 + Duration::from_secs(1);
                assert_eq!(s.parked_aging, BTreeSet::from([(age_at, peer)]));

                if class_rebuild {
                    s.set_class_limits(OutboundClassLimits::default(), t0).unwrap();
                } else {
                    s.set_limits(limits.clone(), t0).unwrap();
                }
                assert!(s.parked_aging.is_empty());
                assert!(s.reservations.is_empty());
                assert!(s.blocked.is_empty());
                assert_eq!(s.stale_blocked, 0);
                assert!(s.jobs.values().all(|job| job.parked_in.is_none()));
                // The debit survived the rebuild, and reprioritization can
                // install only a new exact parked location for this peer.
                assert!(s.grant_ready(t0).is_empty());
                assert_eq!(s.parked_aging, BTreeSet::from([(age_at, peer)]));
                let surviving_peer = match disposition {
                    0 => {
                        s.cancel(peer, t0);
                        None
                    }
                    1 => Some(replace(&mut s, peer_meta, 42, t0).job),
                    _ => Some(peer),
                };
                let expected_age: BTreeSet<_> =
                    surviving_peer.map(|id| (age_at, id)).into_iter().collect();
                assert_eq!(s.parked_aging, expected_age);
                s.set_limits(OutboundLimits { global: Vec::new(), chat: Vec::new() }, t0).unwrap();
                let mut expected = vec![owner];
                expected.extend(surviving_peer);
                assert_eq!(jobs(&s.grant_ready(t0)), expected);
                assert!(s.parked_aging.is_empty());
                assert!(s.reservations.is_empty());
                // Only filler consumed an unrefunded budget before
                // removal. The original chat debit was refunded, and
                // owner/peer granted without windows cannot create history.
                let expiry = t0 + Duration::from_secs(5);
                assert!(s.chat_window_sets.is_empty());
                assert!(!s.global_windows.has_active_windows());
                assert_eq!(s.global_windows.next_retained_expiry(), Some(expiry));
                assert_eq!(s.next_retained_prune, Some(expiry));
                assert_eq!(s.next_deadline(t0), SchedulerWakeup::At(expiry));
                let before_expiry = expiry - Duration::from_millis(1);
                assert!(s.grant_ready(before_expiry).is_empty());
                assert!(s.global_windows.has_events());
                assert_eq!(s.next_deadline(before_expiry), SchedulerWakeup::At(expiry));
                assert!(s.grant_ready(expiry).is_empty());
                assert!(!s.global_windows.has_events());
                assert!(s.chat_window_sets.is_empty());
                assert_eq!(s.next_retained_prune, None);
                assert_eq!(s.next_deadline(expiry), SchedulerWakeup::ExternalEvent);
            }
        }
    }

    #[test]
    fn obsolete_unlaned_blocked_node_cannot_replace_current_location() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let debit = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![debit]);
        let waiting = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty());
        let obsolete = s.blocked.peek().unwrap().0;
        s.complete(debit, OutboundCompletion::NoRequest, t0, t0);
        let later = t0 + Duration::from_secs(3);
        s.penalize(OutboundScope::Global, later);
        assert!(s.grant_ready(t0).is_empty());
        let live = s.blocked.iter().find(|node| node.0.until == later).unwrap().0;
        assert_eq!(live.reference, CandidateRef::Job(waiting));
        assert!(!s.blocked_node_alive(obsolete));
        assert!(s.blocked_node_alive(live));
        assert_eq!(s.next_deadline(t0), SchedulerWakeup::At(later));
        assert!(s.grant_ready(t0 + Duration::from_secs(1)).is_empty());
        assert!(s.blocked_node_alive(live));
        assert_eq!(jobs(&s.grant_ready(later)), vec![waiting]);
        assert!(s.parked_aging.is_empty());
        assert_eq!(s.next_deadline(later), SchedulerWakeup::ExternalEvent);
    }

    #[test]
    fn set_limits_rearm_resets_lane_blocked_flags() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = fifo(&mut s, meta(chat.clone(), None, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        let b = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        s.grant_ready(t0); // b -> blocked (entry Lane(lane))
                           // Снятие лимитов пере-армирует lane head и сбрасывает флаги.
        s.set_limits(OutboundLimits { global: Vec::new(), chat: Vec::new() }, t0).unwrap();
        // Отмена после rearm не должна учитывать фантомный blocked entry.
        s.cancel(b, t0);
        assert_eq!(s.stale_blocked, 0);
        s.next_deadline(t0); // без паники
    }

    #[test]
    fn stale_wake_node_does_not_disturb_a_successor_blocked_by_its_own_deadline() {
        let mut s = scheduler(limits(10), aging());
        let t0 = base();
        for _ in 0..9 {
            fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        }
        s.grant_ready(t0); // used = 9
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let heavy = OutboundMeta {
            weight: NonZeroU32::new(10).unwrap(),
            ..meta(chat.clone(), lane, OutboundPriority::NORMAL)
        };
        let heavy_job =
            s.enqueue(heavy, OutboundEnqueueMode::Fifo, usize::MAX, None, t0).unwrap().job;
        let light = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        s.grant_ready(t0); // heavy -> blocked (T1); light ждёт за ним
        s.cancel(heavy_job, t0); // свежая нода until=now; старая (T1) устарела
                                 // До re-admit наследника навешиваем chat penalty: light снова
                                 // заблокируется своим собственным дедлайном T2 > T1.
        s.penalize(chat.clone(), t0 + Duration::from_secs(3));
        s.grant_ready(t0); // promote свежей ноды -> light кандидат -> Blocked(T2)
                           // В T1 старая нода surface-ится: она НЕ должна разбудить lane,
                           // чья актуальная нода живёт до T2.
        assert!(s.grant_ready(t0 + Duration::from_secs(1)).is_empty());
        // В T2 penalty истёк, light проходит.
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(3))), vec![light]);
    }

    #[test]
    fn retired_blocked_lane_wake_cannot_change_reused_lane_admission() {
        // Fresh-key control and reused-key case have identical legal
        // deadlines and grants. Preserve a minority of stale nodes,
        // select natural deadline cleanup, or rebuild unchanged limits.
        // This is a finite local scheduler fixture, not request transport.
        for mode in [
            OutboundLaneMode::Serial,
            OutboundLaneMode::OrderedStart,
            OutboundLaneMode::BoundedOrderedStart(std::num::NonZeroUsize::new(2).unwrap()),
        ] {
            for reuse in [false, true] {
                for cleanup in 0..=2 {
                    let w = Duration::from_secs(10);
                    let limits =
                        OutboundLimits { global: vec![WindowLimit::new(2, w)], chat: vec![] };
                    let mut s = scheduler(
                        limits.clone(),
                        AgingPolicy { quantum: Duration::from_secs(3600), max_boost: 255 },
                    );
                    let t0 = base();
                    let at = |seconds| t0 + Duration::from_secs(seconds);
                    let scope =
                        |name| OutboundScope::Resource(OutboundResourceKey::shared_widget(name));
                    let weighted = |scope, weight, lane| OutboundMeta {
                        weight: NonZeroU32::new(weight).unwrap(),
                        ..meta(scope, lane, OutboundPriority::HIGHEST)
                    };
                    let early_scope = scope("early");
                    let old_scope = scope("old");
                    let late_scope = scope("late");
                    let new_scope = scope("new");
                    for (scope, seconds) in [
                        (early_scope.clone(), 8),
                        (old_scope.clone(), 10),
                        (late_scope.clone(), 40),
                        (new_scope.clone(), 30),
                    ] {
                        s.penalize(scope, at(seconds));
                    }
                    let early = fifo(&mut s, weighted(early_scope, 1, None), t0);
                    let old_lane = OutboundLaneKey(1);
                    let old = s
                        .enqueue_with_lane_mode(
                            weighted(old_scope, 1, Some(old_lane)),
                            mode,
                            OutboundEnqueueMode::Fifo,
                            usize::MAX,
                            None,
                            t0,
                        )
                        .unwrap()
                        .job;
                    let late = fifo(&mut s, weighted(late_scope, 1, None), t0);
                    assert!(s.grant_ready(t0).is_empty());
                    let obsolete = s
                        .blocked
                        .iter()
                        .find(|node| node.0.reference == CandidateRef::Lane(old_lane))
                        .unwrap()
                        .0;
                    assert!(s.blocked_node_alive(obsolete));
                    s.cancel(old, t0);
                    assert!(!s.lanes.contains_key(&old_lane));
                    // One of three nodes is stale; compaction must not be
                    // required for correctness of the remaining entries.
                    assert!(s.blocked.iter().any(|node| node.0 == obsolete));
                    let lane = if reuse { old_lane } else { OutboundLaneKey(2) };
                    let waiting = s
                        .enqueue_with_lane_mode(
                            weighted(new_scope, 2, Some(lane)),
                            mode,
                            OutboundEnqueueMode::Fifo,
                            usize::MAX,
                            None,
                            t0,
                        )
                        .unwrap()
                        .job;
                    assert!(s.grant_ready(t0).is_empty());
                    assert!(!s.blocked_node_alive(obsolete), "{mode:?}/{reuse}/{cleanup}");
                    let current = s
                        .blocked
                        .iter()
                        .find(|node| {
                            node.0.reference == CandidateRef::Lane(lane) && node.0.until == at(30)
                        })
                        .unwrap()
                        .0;
                    assert!(s.blocked_node_alive(current));
                    if cleanup == 2 {
                        s.set_limits(limits, t0).unwrap();
                        assert!(s.grant_ready(t0).is_empty());
                    }
                    assert_eq!(s.next_deadline(t0), SchedulerWakeup::At(at(8)));
                    assert_eq!(jobs(&s.grant_ready(at(8))), vec![early]);
                    s.complete(early, OutboundCompletion::Success, at(8), at(8));
                    if cleanup == 1 {
                        assert_eq!(s.next_deadline(at(8)), SchedulerWakeup::At(at(30)));
                    }
                    assert!(s.grant_ready(at(10)).is_empty());
                    let unrelated = fifo(&mut s, weighted(OutboundScope::Global, 1, None), at(11));
                    assert_eq!(
                        jobs(&s.grant_ready(at(11))),
                        vec![unrelated],
                        "{mode:?}/{reuse}/{cleanup}"
                    );
                    s.complete(unrelated, OutboundCompletion::Success, at(11), at(11));
                    assert!(s.grant_ready(at(29)).is_empty());
                    assert_eq!(jobs(&s.grant_ready(at(30))), vec![waiting]);
                    if mode == OutboundLaneMode::OrderedStart {
                        s.start(waiting, at(30));
                    }
                    s.complete(waiting, OutboundCompletion::Success, at(30), at(30));
                    assert_eq!(jobs(&s.grant_ready(at(40))), vec![late]);
                    s.complete(late, OutboundCompletion::Success, at(40), at(40));
                    assert_eq!(s.snapshot().pending, 0);
                    assert_eq!(s.next_deadline(at(40)), SchedulerWakeup::ExternalEvent);
                }
            }
        }
    }

    #[test]
    fn replacing_blocked_head_invalidates_exact_wake_before_new_slot() {
        // Same lane lifetime and original sequence, different ticket.
        // Preserve the old node with independent later deadlines while
        // replacing its head; the successor must never become eligible
        // until the replacement grants.
        for delayed in [false, true] {
            let w = Duration::from_secs(10);
            let mut s = scheduler(
                OutboundLimits { global: vec![WindowLimit::new(2, w)], chat: vec![] },
                AgingPolicy { quantum: Duration::from_secs(3600), max_boost: 255 },
            );
            let t0 = base();
            let at = |secs| t0 + Duration::from_secs(secs);
            let scope = |name| OutboundScope::Resource(OutboundResourceKey::shared_widget(name));
            let head_scope = scope("head");
            let early_scope = scope("early");
            let late_scope = scope("late");
            let weighted =
                |scope, priority, lane| meta(scope, lane, OutboundPriority::new(priority));
            for (scope, secs) in
                [(head_scope.clone(), 10), (early_scope.clone(), 8), (late_scope.clone(), 40)]
            {
                s.penalize(scope, at(secs));
            }
            let early = fifo(&mut s, weighted(early_scope, 255, None), t0);
            let late = fifo(&mut s, weighted(late_scope, 255, None), t0);
            let lane_key = OutboundLaneKey(1);
            let lane = Some(lane_key);
            let old = replace(&mut s, weighted(head_scope.clone(), 200, lane), 7, t0).job;
            assert!(s.grant_ready(t0).is_empty());
            let obsolete = s
                .blocked
                .iter()
                .find(|node| node.0.reference == CandidateRef::Lane(lane_key))
                .unwrap()
                .0;
            let successor = fifo(&mut s, weighted(OutboundScope::Global, 255, lane), t0);
            s.penalize(head_scope.clone(), at(30));
            let changed = s
                .enqueue(
                    weighted(head_scope, 254, lane),
                    OutboundEnqueueMode::ReplacePending { user_key: 7 },
                    usize::MAX,
                    delayed.then_some(at(20)),
                    t0,
                )
                .unwrap();
            assert_eq!(changed.superseded, Some(old));
            assert!(s.grant_ready(t0).is_empty());
            assert!(!s.blocked_node_alive(obsolete));
            assert_eq!(jobs(&s.grant_ready(at(8))), vec![early]);
            s.complete(early, OutboundCompletion::Success, at(8), at(8));
            assert!(s.grant_ready(at(10)).is_empty());
            assert!(s.grant_ready(at(20)).is_empty());
            assert_eq!(jobs(&s.grant_ready(at(30))), vec![changed.job]);
            s.complete(changed.job, OutboundCompletion::Success, at(30), at(30));
            assert_eq!(jobs(&s.grant_ready(at(30))), vec![successor]);
            s.complete(successor, OutboundCompletion::Success, at(30), at(30));
            assert_eq!(jobs(&s.grant_ready(at(40))), vec![late]);
            assert_eq!(s.snapshot().pending, 0);
        }
    }

    #[test]
    fn cancelling_the_last_blocked_lane_job_keeps_the_lane_usable() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let lane = Some(OutboundLaneKey(1));
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let a = fifo(&mut s, meta(chat.clone(), None, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]); // окно full
        let b = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        s.grant_ready(t0); // b -> blocked (entry Lane(lane))
        s.cancel(b, t0); // последний job lane: нода мертва, флаг должен сброситься
                         // Новый job на той же lane обязан снова стать кандидатом.
        let c = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0).is_empty()); // окно ещё full
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(1))), vec![c]);
    }

    #[test]
    fn cancel_while_blocked_keeps_stale_accounting_consistent() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        // Заполнить окно, чтобы второй job был заблокирован.
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        let b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        s.grant_ready(t0); // b -> blocked heap
        s.cancel(b, t0);
        // stale blocked entry должен быть учтён, а не привести к underflow.
        let wakeup = s.next_deadline(t0);
        assert!(matches!(wakeup, SchedulerWakeup::At(_) | SchedulerWakeup::ExternalEvent));
        // Отмена единственного заблокированного job компактит heap до нуля.
        assert!(s.blocked.is_empty());
    }

    #[test]
    fn hot_latest_wins_during_penalty_keeps_blocked_heap_bounded() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        // Часовой глобальный penalty: каждый кандидат блокируется.
        s.penalize(OutboundScope::Global, t0 + Duration::from_secs(3600));
        replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        s.grant_ready(t0);
        for _ in 0..100_000 {
            replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
            s.grant_ready(t0);
        }
        // Один live job, а heap остаётся малым за счёт compaction.
        assert_eq!(s.jobs.len(), 1);
        assert!(s.blocked.len() <= 4, "blocked heap grew: {}", s.blocked.len());
    }

    #[test]
    fn hot_latest_wins_under_reservation_keeps_parked_queue_bounded() {
        let mut s = scheduler(limits(10), aging());
        let t0 = base();
        for _ in 0..9 {
            fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        }
        s.grant_ready(t0); // used = 9
                           // Heavy (weight 10) не влезает: резервирует окно.
        let heavy = OutboundMeta {
            weight: NonZeroU32::new(10).unwrap(),
            ..global(OutboundPriority::NORMAL)
        };
        s.enqueue(heavy, OutboundEnqueueMode::Fifo, usize::MAX, None, t0).unwrap();
        s.grant_ready(t0);
        // Горячий latest-wins лёгких job-ов паркуется за reservation.
        replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
        s.grant_ready(t0);
        for _ in 0..100_000 {
            replace(&mut s, global(OutboundPriority::NORMAL), 7, t0);
            s.grant_ready(t0);
        }
        assert_eq!(s.jobs.len(), 2); // heavy + один live light
        let total_parked: usize =
            s.reservations.values().map(|reservation| reservation.queue.len()).sum();
        assert!(total_parked <= 4, "parked queue grew: {total_parked}");
    }

    #[test]
    fn cancelling_the_reservation_owner_wakes_a_parked_light_job() {
        let mut s = scheduler(limits(10), aging());
        let t0 = base();
        for _ in 0..9 {
            fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        }
        s.grant_ready(t0); // used = 9
        let heavy = OutboundMeta {
            weight: NonZeroU32::new(10).unwrap(),
            ..global(OutboundPriority::NORMAL)
        };
        let heavy_job =
            s.enqueue(heavy, OutboundEnqueueMode::Fifo, usize::MAX, None, t0).unwrap().job;
        s.grant_ready(t0); // heavy -> Blocked (owner окна)
        let light = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        s.grant_ready(t0); // light -> Reserved (parked)
        assert!(jobs(&s.grant_ready(t0)).is_empty());
        // Отмена владельца снимает hold и немедленно будит light.
        s.cancel(heavy_job, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![light]);
    }

    #[test]
    fn widget_resource_in_chat_observes_chat_penalty_but_not_other_chats() {
        let mut s = scheduler(
            OutboundLimits {
                global: Vec::new(),
                chat: vec![WindowLimit::new(10, Duration::from_secs(60))],
            },
            aging(),
        );
        let t0 = base();
        let chat = OutboundChatKey::id(7);
        s.penalize(OutboundScope::Chat(chat.clone()), t0 + Duration::from_secs(5));
        let blocked = fifo(
            &mut s,
            meta(
                OutboundScope::ResourceInChat {
                    resource: OutboundResourceKey::shared_widget("target"),
                    chat,
                },
                None,
                OutboundPriority::NORMAL,
            ),
            t0,
        );
        let other = fifo(
            &mut s,
            meta(
                OutboundScope::ResourceInChat {
                    resource: OutboundResourceKey::shared_widget("other"),
                    chat: OutboundChatKey::id(8),
                },
                None,
                OutboundPriority::NORMAL,
            ),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![other]);
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(5))), vec![blocked]);
    }

    #[test]
    fn widget_resource_in_chat_shares_chat_window_and_refunds_no_request() {
        let mut s = scheduler(
            OutboundLimits {
                global: Vec::new(),
                chat: vec![WindowLimit::new(1, Duration::from_secs(10))],
            },
            aging(),
        );
        let t0 = base();
        let chat = OutboundChatKey::id(7);
        let send = fifo(
            &mut s,
            meta(OutboundScope::Chat(chat.clone()), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![send]);
        s.complete(send, OutboundCompletion::Success, t0, t0);
        let edit = fifo(
            &mut s,
            meta(
                OutboundScope::ResourceInChat {
                    resource: OutboundResourceKey::shared_widget("target"),
                    chat: chat.clone(),
                },
                None,
                OutboundPriority::NORMAL,
            ),
            t0,
        );
        assert!(s.grant_ready(t0).is_empty());
        let later = t0 + Duration::from_secs(10);
        assert_eq!(jobs(&s.grant_ready(later)), vec![edit]);
        s.complete(edit, OutboundCompletion::NoRequest, later, later);
        let next =
            fifo(&mut s, meta(OutboundScope::Chat(chat), None, OutboundPriority::NORMAL), later);
        assert_eq!(jobs(&s.grant_ready(later)), vec![next]);
    }

    // ------------------------------------------------------------------
    // Bounded reference model (#373 slice, queue item 7): two chats,
    // two priorities, one overlapping reservation. The oracle is a
    // deliberately simple Vec-based model of the documented rules
    // (priority then FIFO, rolling-window debit at grant, refund only
    // on NoRequest completion, first-blocked candidate reserves its
    // window). No lanes, classes, penalties, settings changes, or
    // aging accrue in this subspace (quantum >> trace horizon).
    // ------------------------------------------------------------------

    type ModelWindowCfg = Option<(u32, Duration)>;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum ModelWindow {
        Global,
        Chat(i64),
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum ModelJobState {
        Pending,
        InFlight,
        Done,
        Cancelled,
    }

    struct ModelJob {
        chat: Option<i64>,
        priority: OutboundPriority,
        weight: u32,
        state: ModelJobState,
    }

    struct ModelReservation {
        window: ModelWindow,
        owner: usize,
        queue: std::collections::VecDeque<usize>,
        until: Instant,
    }

    struct ModelScheduler {
        global: Option<(u32, Duration)>,
        chat: Option<(u32, Duration)>,
        jobs: Vec<ModelJob>,
        /// (window, granted_at, job seq, weight, refunded)
        debits: Vec<(ModelWindow, Instant, usize, u32, bool)>,
        reservations: Vec<ModelReservation>,
    }

    impl ModelScheduler {
        fn new(global: ModelWindowCfg, chat: ModelWindowCfg) -> Self {
            Self { global, chat, jobs: Vec::new(), debits: Vec::new(), reservations: Vec::new() }
        }

        fn enqueue(&mut self, chat: Option<i64>, priority: OutboundPriority, weight: u32) -> usize {
            self.jobs.push(ModelJob { chat, priority, weight, state: ModelJobState::Pending });
            self.jobs.len() - 1
        }

        fn windows_for(&self, job: &ModelJob) -> Vec<(ModelWindow, u32, Duration)> {
            let mut windows = Vec::new();
            if let Some((cap, win)) = self.global {
                windows.push((ModelWindow::Global, cap, win));
            }
            if let (Some(chat), Some((cap, win))) = (job.chat, self.chat) {
                windows.push((ModelWindow::Chat(chat), cap, win));
            }
            windows
        }

        fn usage(&self, window: ModelWindow, win: Duration, now: Instant) -> u32 {
            self.debits
                .iter()
                .filter(|(w, ts, _, _, refunded)| *w == window && !refunded && *ts + win > now)
                .map(|(_, _, _, weight, _)| *weight)
                .sum()
        }

        /// Earliest instant at which `weight` fits this window again.
        fn expiry(
            &self,
            window: ModelWindow,
            cap: u32,
            win: Duration,
            weight: u32,
            now: Instant,
        ) -> Instant {
            let mut times: Vec<Instant> = self
                .debits
                .iter()
                .filter(|(w, ts, _, _, refunded)| *w == window && !refunded && *ts + win > now)
                .map(|(_, ts, _, _, _)| *ts + win)
                .collect();
            times.sort();
            times.dedup();
            for t in times {
                if self.usage(window, win, t) + weight <= cap {
                    return t;
                }
            }
            now + win
        }

        fn grant_ready(&mut self, now: Instant) -> Vec<usize> {
            // Promotion at expiry: the head of each expired
            // reservation queue competes in this tick (clean FIFO
            // semantics: an ungranted head stays at the front).
            let mut promoted: Vec<(ModelWindow, usize)> = Vec::new();
            for res in &mut self.reservations {
                while matches!(res.queue.front(), Some(&head) if self.jobs[head].state != ModelJobState::Pending)
                {
                    res.queue.pop_front();
                }
                if res.until <= now {
                    if let Some(&head) = res.queue.front() {
                        promoted.push((res.window, head));
                    }
                }
            }
            self.reservations.retain(|res| {
                self.jobs[res.owner].state == ModelJobState::Pending || !res.queue.is_empty()
            });

            let mut grants = Vec::new();
            loop {
                let mut candidates: Vec<usize> = self
                    .jobs
                    .iter()
                    .enumerate()
                    .filter(|(_, job)| job.state == ModelJobState::Pending)
                    .map(|(seq, _)| seq)
                    .collect();
                candidates.sort_by(|&a, &b| {
                    self.jobs[b]
                        .priority
                        .get()
                        .cmp(&self.jobs[a].priority.get())
                        .then_with(|| a.cmp(&b))
                });
                let mut granted = false;
                for seq in candidates {
                    let windows = self.windows_for(&self.jobs[seq]);
                    // Parked behind a reservation on any consumed window
                    // (unless owner, or the promoted head this tick).
                    let mut parked_windows: Vec<ModelWindow> = Vec::new();
                    for (w, _, _) in &windows {
                        if let Some(res) = self.reservations.iter().find(|r| r.window == *w) {
                            if res.owner != seq && !promoted.contains(&(*w, seq)) {
                                parked_windows.push(*w);
                            }
                        }
                    }
                    if !parked_windows.is_empty() {
                        for w in parked_windows {
                            if let Some(res) = self.reservations.iter_mut().find(|r| r.window == w)
                            {
                                if !res.queue.contains(&seq) {
                                    res.queue.push_back(seq);
                                }
                            }
                        }
                        continue;
                    }
                    let weight = self.jobs[seq].weight;
                    let blocked = windows
                        .iter()
                        .find(|(w, cap, win)| self.usage(*w, *win, now) + weight > *cap);
                    if let Some(&(window, cap, win)) = blocked {
                        let until = self.expiry(window, cap, win, weight, now);
                        match self.reservations.iter_mut().find(|r| r.window == window) {
                            None => {
                                self.reservations.push(ModelReservation {
                                    window,
                                    owner: seq,
                                    queue: std::collections::VecDeque::new(),
                                    until,
                                });
                            }
                            Some(res) if res.owner == seq => {
                                res.until = until;
                            }
                            Some(_) => {
                                // Promoted head blocked by capacity
                                // after losing the tick: stays at the
                                // front of the queue (clean FIFO).
                            }
                        }
                        continue;
                    }
                    for (window, _, _) in &windows {
                        self.debits.push((*window, now, seq, weight, false));
                    }
                    self.jobs[seq].state = ModelJobState::InFlight;
                    self.reservations.retain(|res| res.owner != seq);
                    for res in &mut self.reservations {
                        res.queue.retain(|queued| *queued != seq);
                    }
                    grants.push(seq);
                    granted = true;
                    break;
                }
                if !granted {
                    break;
                }
            }
            grants
        }

        fn cancel(&mut self, seq: usize) {
            if self.jobs[seq].state == ModelJobState::Pending {
                self.jobs[seq].state = ModelJobState::Cancelled;
                self.reservations.retain(|res| res.owner != seq);
                for res in &mut self.reservations {
                    res.queue.retain(|queued| *queued != seq);
                }
            }
        }

        fn complete(&mut self, seq: usize, refund: bool) {
            if self.jobs[seq].state == ModelJobState::InFlight {
                self.jobs[seq].state = ModelJobState::Done;
                if refund {
                    for debit in &mut self.debits {
                        if debit.2 == seq {
                            debit.4 = true;
                        }
                    }
                }
            }
        }

        fn oldest_pending(&self) -> Option<usize> {
            self.jobs.iter().position(|job| job.state == ModelJobState::Pending)
        }
    }

    struct ModelCompare {
        prod: SchedulerState,
        model: ModelScheduler,
        prod_ids: Vec<JobId>,
    }

    impl ModelCompare {
        fn new(global: ModelWindowCfg, chat: ModelWindowCfg) -> Self {
            let to_limits = |cfg: ModelWindowCfg| match cfg {
                Some((cap, win)) => vec![WindowLimit::new(cap, win)],
                None => Vec::new(),
            };
            let prod = SchedulerState::new(
                OutboundLimits { global: to_limits(global), chat: to_limits(chat) },
                AgingPolicy { quantum: Duration::from_secs(3600), max_boost: u8::MAX },
            )
            .unwrap();
            Self { prod, model: ModelScheduler::new(global, chat), prod_ids: Vec::new() }
        }

        fn enqueue(
            &mut self,
            chat: Option<i64>,
            priority: OutboundPriority,
            weight: u32,
            now: Instant,
        ) -> usize {
            let scope = match chat {
                Some(id) => OutboundScope::Chat(OutboundChatKey::id(id)),
                None => OutboundScope::Global,
            };
            let seq = self.model.enqueue(chat, priority, weight);
            let job = fifo(
                &mut self.prod,
                OutboundMeta {
                    scope,
                    lane: None,
                    class: OutboundClass::new(0),
                    priority,
                    weight: NonZeroU32::new(weight).unwrap(),
                },
                now,
            );
            assert_eq!(self.prod_ids.len(), seq);
            self.prod_ids.push(job);
            seq
        }

        fn tick(&mut self, step: &str, now: Instant) {
            let prod_grants: Vec<usize> = self
                .prod
                .grant_ready(now)
                .iter()
                .map(|g| self.prod_ids.iter().position(|id| *id == g.job).unwrap())
                .collect();
            let model_grants = self.model.grant_ready(now);
            assert_eq!(prod_grants, model_grants, "{step}: grant order");
        }

        fn cancel(&mut self, seq: usize, now: Instant) {
            self.prod.cancel(self.prod_ids[seq], now);
            self.model.cancel(seq);
        }

        fn complete(&mut self, seq: usize, refund: bool, now: Instant) {
            let completion =
                if refund { OutboundCompletion::NoRequest } else { OutboundCompletion::Success };
            self.prod.complete(self.prod_ids[seq], completion, now, now);
            self.model.complete(seq, refund);
        }
    }

    fn model_limits(
        global_cap: u32,
        chat_cap: Option<u32>,
        win: Duration,
    ) -> (ModelWindowCfg, ModelWindowCfg) {
        (Some((global_cap, win)), chat_cap.map(|cap| (cap, win)))
    }

    #[test]
    fn bounded_model_priority_fifo_cancel_and_refund() {
        let win = Duration::from_secs(10);
        let (g, c) = model_limits(1, Some(1), win);
        let mut d = ModelCompare::new(g, c);
        let t0 = base();
        let a = d.enqueue(Some(1), OutboundPriority::NORMAL, 1, t0);
        let b = d.enqueue(Some(2), OutboundPriority::NORMAL, 1, t0);
        let cc = d.enqueue(Some(1), OutboundPriority::CRITICAL, 1, t0);
        let dd = d.enqueue(Some(2), OutboundPriority::CRITICAL, 1, t0);
        d.tick("t0: critical chat1 wins the single global slot", t0);
        assert_eq!(d.model.jobs[cc].state, ModelJobState::InFlight);
        assert_eq!(d.model.jobs[a].state, ModelJobState::Pending);

        d.cancel(b, t0);
        d.tick("t0 after cancel: budget still consumed by cc", t0);

        let t10 = t0 + win;
        d.tick("t10: debits expire, critical chat2 next", t10);
        assert_eq!(d.model.jobs[dd].state, ModelJobState::InFlight);

        // NoRequest completion refunds the debit: A fits immediately.
        d.complete(dd, true, t10);
        d.tick("t10 after refund: A grants", t10);
        assert_eq!(d.model.jobs[a].state, ModelJobState::InFlight);

        d.complete(a, false, t10);
        d.tick("t20: nothing pending", t10 + win);

        // Explicit debit/refund journal of the oracle.
        let journal: Vec<(ModelWindow, usize, bool)> =
            d.model.debits.iter().map(|(w, _, seq, _, r)| (*w, *seq, *r)).collect();
        assert_eq!(
            journal,
            vec![
                (ModelWindow::Global, cc, false),
                (ModelWindow::Chat(1), cc, false),
                (ModelWindow::Global, dd, true),
                (ModelWindow::Chat(2), dd, true),
                (ModelWindow::Global, a, false),
                (ModelWindow::Chat(1), a, false),
            ]
        );
    }

    #[test]
    fn bounded_model_reservation_owner_blocks_residual_capacity() {
        let win = Duration::from_secs(10);
        let (g, c) = model_limits(2, None, win);
        let mut d = ModelCompare::new(g, c);
        let t0 = base();
        let j1 = d.enqueue(Some(1), OutboundPriority::NORMAL, 1, t0);
        d.tick("j1 grants", t0);
        let j2 = d.enqueue(Some(1), OutboundPriority::NORMAL, 2, t0);
        // j2 needs 2 but only 1 is free: blocked and reserves the window.
        d.tick("heavy blocked reserves window", t0);
        let j3 = d.enqueue(Some(2), OutboundPriority::CRITICAL, 1, t0);
        // j3 (critical, would fit the residual slot) is held back by
        // the reservation: paced admission (tick between enqueues)
        // is what forms the reservation, as in the actor path.
        d.tick("critical held back by reservation", t0);
        assert_eq!(d.model.jobs[j1].state, ModelJobState::InFlight);
        assert_eq!(d.model.jobs[j2].state, ModelJobState::Pending);
        assert_eq!(d.model.jobs[j3].state, ModelJobState::Pending);

        // At expiry the promoted queue head (j3, CRITICAL) competes
        // with the reservation owner (j2, NORMAL) by priority and
        // wins the freed slot; the heavy job grants at the next
        // expiry. The reservation held j3 back only while the
        // window was full.
        let t10 = t0 + win;
        d.tick("t10: promoted critical head wins expiry", t10);
        assert_eq!(d.model.jobs[j3].state, ModelJobState::InFlight);
        assert_eq!(d.model.jobs[j2].state, ModelJobState::Pending);

        d.tick("t20: heavy reservation owner grants", t10 + win);
        assert_eq!(d.model.jobs[j2].state, ModelJobState::InFlight);

        let journal: Vec<(usize, u32)> =
            d.model.debits.iter().map(|(_, _, seq, weight, _)| (*seq, *weight)).collect();
        assert_eq!(journal, vec![(j1, 1), (j3, 1), (j2, 2)]);
    }

    #[test]
    fn bounded_model_boundary_expiry_is_exact() {
        let win = Duration::from_secs(10);
        let (g, c) = model_limits(2, Some(1), win);
        let mut d = ModelCompare::new(g, c);
        let t0 = base();
        let a = d.enqueue(Some(1), OutboundPriority::NORMAL, 1, t0);
        let b = d.enqueue(Some(1), OutboundPriority::NORMAL, 1, t0);
        let cc = d.enqueue(Some(2), OutboundPriority::NORMAL, 1, t0);
        d.tick("t0: A and C grant, B blocked by chat window", t0);
        assert_eq!(d.model.jobs[a].state, ModelJobState::InFlight);
        assert_eq!(d.model.jobs[cc].state, ModelJobState::InFlight);
        assert_eq!(d.model.jobs[b].state, ModelJobState::Pending);

        d.tick("t0+9s: not yet expired", t0 + Duration::from_secs(9));
        d.tick("t0+10s: exact expiry grants B", t0 + win);
        assert_eq!(d.model.jobs[b].state, ModelJobState::InFlight);
    }

    /// Reservation succession preserves FIFO among equal priorities
    /// (#373, fixed separately): four NORMAL chat-1 jobs on cap-1
    /// global+chat windows grant [0,1,2,3]. Before the fix the
    /// promoted head was re-parked behind job 3 by the re-armed
    /// reservation, yielding [0,1,3,2] in production vs [0,1,2,3]
    /// in the oracle.
    #[test]
    fn bounded_model_reservation_succession_preserves_fifo() {
        let win = Duration::from_secs(10);
        let (g, c) = model_limits(1, Some(1), win);
        let t0 = base();

        let mut prod = ModelCompare::new(g, c);
        let mut model_only = ModelScheduler::new(g, c);
        let mut prod_grants: Vec<(Instant, usize)> = Vec::new();
        let mut model_grants: Vec<usize> = Vec::new();
        for offset in [0u64, 10, 20, 30] {
            let now = t0 + Duration::from_secs(offset);
            if offset == 0 {
                for _ in 0..4 {
                    prod.enqueue(Some(1), OutboundPriority::NORMAL, 1, now);
                    model_only.enqueue(Some(1), OutboundPriority::NORMAL, 1);
                    let p: Vec<usize> = prod
                        .prod
                        .grant_ready(now)
                        .iter()
                        .map(|gr| prod.prod_ids.iter().position(|id| *id == gr.job).unwrap())
                        .collect();
                    prod_grants.extend(p.iter().map(|&seq| (now, seq)));
                    model_grants.extend(model_only.grant_ready(now));
                }
            } else {
                let p: Vec<usize> = prod
                    .prod
                    .grant_ready(now)
                    .iter()
                    .map(|gr| prod.prod_ids.iter().position(|id| *id == gr.job).unwrap())
                    .collect();
                prod_grants.extend(p.iter().map(|&seq| (now, seq)));
                model_grants.extend(model_only.grant_ready(now));
            }
        }
        let prod_seqs: Vec<usize> = prod_grants.iter().map(|(_, seq)| *seq).collect();
        assert_eq!(prod_seqs, vec![0, 1, 2, 3], "production reservation succession");
        assert_eq!(model_grants, vec![0, 1, 2, 3], "oracle FIFO within priority");
    }

    #[derive(Clone, Copy, Debug)]
    enum BoundedOp {
        EnqueueNormalChat1,
        EnqueueCriticalChat2,
        Tick10,
        CancelOldestPending,
    }

    #[test]
    fn bounded_model_enumerates_depth6_traces() {
        // Exhaustive replay of all op sequences up to depth 6 over a
        // 4-op alphabet in the cap-1 subspace (no lanes/classes/
        // penalties/weights>1), comparing grant order after each op.
        // Bounds: 2 chats, 2 priorities, global+chat rolling 1/10s.
        fn replay(ops: &[BoundedOp]) -> Result<(), String> {
            let win = Duration::from_secs(10);
            let (g, c) = model_limits(1, Some(1), win);
            let mut d = ModelCompare::new(g, c);
            let t0 = base();
            let mut now = t0;
            for (i, op) in ops.iter().enumerate() {
                let step = format!("op#{i} {op:?} in {ops:?}");
                // Subdomain bound: at most 2 pending jobs. Reservation
                // succession (owner plus two parked jobs = 3 pending)
                // is covered by the dedicated trace above instead.
                let pending =
                    d.model.jobs.iter().filter(|job| job.state == ModelJobState::Pending).count();
                match op {
                    BoundedOp::EnqueueNormalChat1 => {
                        if pending >= 2 {
                            return Ok(());
                        }
                        d.enqueue(Some(1), OutboundPriority::NORMAL, 1, now);
                    }
                    BoundedOp::EnqueueCriticalChat2 => {
                        if pending >= 2 {
                            return Ok(());
                        }
                        d.enqueue(Some(2), OutboundPriority::CRITICAL, 1, now);
                    }
                    BoundedOp::Tick10 => {
                        now += win;
                    }
                    BoundedOp::CancelOldestPending => {
                        if let Some(seq) = d.model.oldest_pending() {
                            d.cancel(seq, now);
                        }
                    }
                }
                let prod_grants: Vec<usize> = d
                    .prod
                    .grant_ready(now)
                    .iter()
                    .map(|gr| d.prod_ids.iter().position(|id| *id == gr.job).unwrap())
                    .collect();
                let model_grants = d.model.grant_ready(now);
                if prod_grants != model_grants {
                    return Err(format!(
                        "{step}: prod grants {prod_grants:?} != model {model_grants:?}"
                    ));
                }
            }
            Ok(())
        }

        fn enumerate(prefix: &mut Vec<BoundedOp>, depth: usize, failures: &mut Vec<String>) {
            if !prefix.is_empty() {
                if let Err(trace) = replay(prefix) {
                    failures.push(trace);
                }
            }
            if depth == 0 {
                return;
            }
            for op in [
                BoundedOp::EnqueueNormalChat1,
                BoundedOp::EnqueueCriticalChat2,
                BoundedOp::Tick10,
                BoundedOp::CancelOldestPending,
            ] {
                prefix.push(op);
                enumerate(prefix, depth - 1, failures);
                prefix.pop();
            }
        }

        let mut failures = Vec::new();
        enumerate(&mut Vec::new(), 6, &mut failures);
        assert!(
            failures.is_empty(),
            "{} diverging traces; shortest: {:?}",
            failures.len(),
            failures.first()
        );
    }

    // Every configured family must preserve its previously debited budget
    // across a temporary removal. Disabled windows do not charge new grants;
    // explicit NoRequest during absence removes the retained original debit.
    #[test]
    fn removed_rate_window_retains_unexpired_debit_until_natural_expiry() {
        let w = Duration::from_secs(10);
        let class = OutboundClass::new(7);
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        for family in 0..4 {
            for refund in [false, true] {
                for readd_after_expiry in [false, true] {
                    let t0 = base();
                    let mut s = scheduler(OutboundLimits { global: vec![], chat: vec![] }, aging());
                    let regular = |on| OutboundLimits {
                        global: if on && family == 0 {
                            vec![WindowLimit::new(1, w)]
                        } else {
                            vec![]
                        },
                        chat: if on && family == 1 { vec![WindowLimit::new(1, w)] } else { vec![] },
                    };
                    let classes = |on| OutboundClassLimits {
                        global: if on && family == 2 {
                            vec![OutboundClassWindowLimit::new(class, 1, w)]
                        } else {
                            vec![]
                        },
                        chat: if on && family == 3 {
                            vec![OutboundClassWindowLimit::new(class, 1, w)]
                        } else {
                            vec![]
                        },
                    };
                    let configure = |s: &mut SchedulerState, on, at| {
                        if family < 2 {
                            s.set_limits(regular(on), at).unwrap();
                        } else {
                            s.set_class_limits(classes(on), at).unwrap();
                        }
                    };
                    configure(&mut s, true, t0);
                    let metadata = meta_with_class(chat.clone(), None, OutboundPriority::NORMAL, 7);
                    let original = fifo(&mut s, metadata.clone(), t0);
                    assert_eq!(jobs(&s.grant_ready(t0)), vec![original]);
                    let off = t0 + Duration::from_secs(1);
                    configure(&mut s, false, off);
                    let completion = if refund {
                        OutboundCompletion::NoRequest
                    } else {
                        OutboundCompletion::Success
                    };
                    s.complete(original, completion, off, off);

                    let disabled = fifo(&mut s, metadata.clone(), off);
                    assert_eq!(
                        jobs(&s.grant_ready(off)),
                        vec![disabled],
                        "disabled family must not gate"
                    );
                    s.complete(disabled, OutboundCompletion::Success, off, off);
                    let on = if readd_after_expiry { t0 + w } else { t0 + Duration::from_secs(2) };
                    configure(&mut s, true, on);
                    let next = fifo(&mut s, metadata.clone(), on);
                    if refund || readd_after_expiry {
                        assert_eq!(
                            jobs(&s.grant_ready(on)),
                            vec![next],
                            "family={family}, refund={refund}, expired={readd_after_expiry}"
                        );
                    } else {
                        assert!(
                            s.grant_ready(on).is_empty(),
                            "family={family}: original debit survived removal"
                        );
                        // Reconfiguration churn neither duplicates nor prolongs that debit.
                        configure(&mut s, false, on);
                        configure(&mut s, true, on);
                        assert!(s.grant_ready(t0 + w - Duration::from_millis(1)).is_empty());
                        assert_eq!(
                            jobs(&s.grant_ready(t0 + w)),
                            vec![next],
                            "family={family}: exact old expiry"
                        );
                    }
                    assert!(s.in_flight.contains_key(&next));
                }
            }
        }
    }

    #[test]
    fn reconfigured_window_carries_each_live_debit_once_without_resurrection() {
        let t0 = base();
        let w = Duration::from_secs(10);
        let full = OutboundLimits { global: vec![WindowLimit::new(2, w)], chat: vec![] };
        let empty = OutboundLimits { global: vec![], chat: vec![] };
        let mut s = scheduler(full.clone(), aging());
        let meta = global(OutboundPriority::NORMAL);
        let original = fifo(&mut s, meta.clone(), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![original]);
        s.complete(original, OutboundCompletion::Success, t0, t0);
        // Same-value update is not a debit copy or a detached-history wake.
        s.set_limits(full.clone(), t0).unwrap();
        assert_eq!(s.next_retained_prune, None);
        let on = t0 + Duration::from_secs(2);
        for tick in [t0 + Duration::from_secs(1), on] {
            s.set_limits(empty.clone(), tick).unwrap();
            s.set_limits(full.clone(), tick).unwrap();
        }
        let one = fifo(&mut s, meta.clone(), on);
        let two = fifo(&mut s, meta.clone(), on);
        assert_eq!(jobs(&s.grant_ready(on)), vec![one], "retained original charged exactly once");
        s.complete(one, OutboundCompletion::Success, on, on);
        assert!(s.grant_ready(t0 + w - Duration::from_millis(1)).is_empty());
        assert_eq!(jobs(&s.grant_ready(t0 + w)), vec![two]);
    }

    #[test]
    fn temporary_shorter_window_does_not_discard_live_longer_debit() {
        let t0 = base();
        let long = OutboundLimits {
            global: vec![WindowLimit::new(1, Duration::from_secs(10))],
            chat: vec![],
        };
        let short = OutboundLimits {
            global: vec![WindowLimit::new(1, Duration::from_secs(2))],
            chat: vec![],
        };
        let mut s = scheduler(long.clone(), aging());
        let meta = global(OutboundPriority::NORMAL);
        let original = fifo(&mut s, meta.clone(), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![original]);
        s.complete(original, OutboundCompletion::Success, t0, t0);
        s.set_limits(short, t0 + Duration::from_secs(1)).unwrap();
        // Short active window is now expired, but old longer horizon has
        // not elapsed. Reinstalling it cannot erase that debit.
        assert!(s.grant_ready(t0 + Duration::from_secs(4)).is_empty());
        s.set_limits(long, t0 + Duration::from_secs(5)).unwrap();
        let next = fifo(&mut s, meta, t0 + Duration::from_secs(5));
        assert!(s.grant_ready(t0 + Duration::from_secs(9)).is_empty());
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(10))), vec![next]);
    }

    #[test]
    fn idle_retained_windows_schedule_cleanup_without_waiting_jobs() {
        let t0 = base();
        let w = Duration::from_secs(10);
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(1, w)],
                chat: vec![WindowLimit::new(1, w)],
            },
            aging(),
        );
        let meta =
            meta(OutboundScope::Chat(OutboundChatKey::id(1)), None, OutboundPriority::NORMAL);
        let original = fifo(&mut s, meta, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![original]);
        s.complete(original, OutboundCompletion::Success, t0, t0);
        let off = t0 + Duration::from_secs(1);
        s.set_limits(OutboundLimits { global: vec![], chat: vec![] }, off).unwrap();
        assert_eq!(s.next_deadline(off), SchedulerWakeup::At(t0 + w));
        assert!(s.grant_ready(t0 + w).is_empty());
        assert_eq!(s.next_retained_prune, None);
        assert!(!s.global_windows.has_events());
        assert!(s.chat_window_sets.is_empty());
    }

    #[test]
    fn idle_class_chat_windows_are_reclaimed_like_ordinary_ones() {
        let class = OutboundClass::new(3);
        let mut s = SchedulerState::new_with_class_limits(
            limits(100),
            OutboundClassLimits {
                global: vec![],
                chat: vec![OutboundClassWindowLimit::new(class, 1, Duration::from_secs(60))],
            },
            aging(),
        )
        .unwrap();
        let t0 = base();
        let key = (OutboundChatKey::id(1), class);
        let scoped = |priority| {
            meta_with_class(OutboundScope::Chat(OutboundChatKey::id(1)), None, priority, 3)
        };
        let a = fifo(&mut s, scoped(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        assert!(s.class_chat_window_sets.contains_key(&key));

        // Live debit history is preserved: a second job in the same
        // chat/class stays blocked for the whole 60s window, across
        // ordinary polls that prune idle state.
        let b = fifo(&mut s, scoped(OutboundPriority::NORMAL), t0);
        assert!(s.grant_ready(t0 + Duration::from_secs(59)).is_empty());
        assert!(s.class_chat_window_sets.contains_key(&key));

        // After expiry the set is reclaimed by the same prune path as
        // ordinary chat windows, and the queued job is admitted.
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(61))), vec![b]);
        // (B's own grant re-creates the set with fresh history; complete
        // it as a no-request refund-adjacent success and let the window
        // expire again.)
        assert!(s.class_chat_window_sets.contains_key(&key));
        assert!(s.grant_ready(t0 + Duration::from_secs(122)).is_empty());
        assert!(
            !s.class_chat_window_sets.contains_key(&key),
            "expired class chat window reclaimed"
        );
        assert!(!s.chat_window_sets.contains_key(&OutboundChatKey::id(1)));
    }

    #[test]
    fn class_chat_window_is_removed_on_idle_refund_completion() {
        let class = OutboundClass::new(3);
        let mut s = SchedulerState::new_with_class_limits(
            limits(100),
            OutboundClassLimits {
                global: vec![],
                chat: vec![OutboundClassWindowLimit::new(class, 1, Duration::from_secs(60))],
            },
            aging(),
        )
        .unwrap();
        let t0 = base();
        let key = (OutboundChatKey::id(1), class);
        let a = fifo(
            &mut s,
            meta_with_class(
                OutboundScope::Chat(OutboundChatKey::id(1)),
                None,
                OutboundPriority::NORMAL,
                3,
            ),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        assert!(s.class_chat_window_sets.contains_key(&key));
        // A NoRequest completion refunds the debit; with no history left
        // the class set is removed immediately, like the ordinary set.
        s.complete(a, OutboundCompletion::NoRequest, t0, t0);
        assert!(!s.class_chat_window_sets.contains_key(&key));
        assert!(!s.chat_window_sets.contains_key(&OutboundChatKey::id(1)));
    }

    #[test]
    fn class_chat_refund_preserves_another_live_debit() {
        let class = OutboundClass::new(3);
        let mut s = SchedulerState::new_with_class_limits(
            limits(100),
            OutboundClassLimits {
                global: vec![],
                chat: vec![OutboundClassWindowLimit::new(class, 2, Duration::from_secs(60))],
            },
            aging(),
        )
        .unwrap();
        let t0 = base();
        let chat = OutboundChatKey::id(1);
        let scoped = || {
            meta_with_class(OutboundScope::Chat(chat.clone()), None, OutboundPriority::NORMAL, 3)
        };
        let a = fifo(&mut s, scoped(), t0);
        let b = fifo(&mut s, scoped(), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a, b]);
        // Refund A, but B still consumes one of the two class/chat slots.
        s.complete(a, OutboundCompletion::NoRequest, t0, t0);
        assert!(s.class_chat_window_sets.contains_key(&(chat.clone(), class)));
        let c = fifo(&mut s, scoped(), t0);
        let d = fifo(&mut s, scoped(), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![c]);
        assert!(s.grant_ready(t0 + Duration::from_secs(59)).is_empty());
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(60))), vec![d]);
    }

    #[test]
    fn bounded_lane_state_survives_cancelling_last_pending_while_permits_active() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let lane_key = OutboundLaneKey(7);
        let lane = Some(lane_key);
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let mode = OutboundLaneMode::BoundedOrderedStart(std::num::NonZeroUsize::new(2).unwrap());
        let enqueue = |s: &mut SchedulerState| {
            s.enqueue_with_lane_mode(
                meta(chat.clone(), lane, OutboundPriority::NORMAL),
                mode,
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                t0,
            )
            .unwrap()
            .job
        };
        let a = enqueue(&mut s);
        let b = enqueue(&mut s);
        let c = enqueue(&mut s);
        let d = enqueue(&mut s);
        // Two bounded permits granted; C and D remain pending.
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a, b]);
        assert_eq!(s.lanes[&lane_key].in_flight_count, 2);

        // Cancel the last pending entries while both permits are active.
        // Their stale pending entries are drained lazily by the next
        // lane-head push.
        s.cancel(c, t0);
        s.cancel(d, t0);

        // Completing A triggers the drain: pending becomes empty, but B
        // is still in flight, so the lane state (and its active count)
        // must be retained.
        s.complete(a, OutboundCompletion::Success, t0, t0);
        let state = s.lanes.get(&lane_key).expect("bounded lane retained while a permit is active");
        assert_eq!(state.in_flight_count, 1);
        assert!(state.pending.is_empty());

        // The bound is still enforced against the forgotten-permit bug:
        // only one of E/F may be granted while B occupies a permit.
        let e = enqueue(&mut s);
        let f = enqueue(&mut s);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![e]);
        assert_eq!(s.lanes[&lane_key].in_flight_count, 2);

        // Out-of-order completions: E first, then the long-lived B. Each
        // completion frees exactly one slot, in FIFO order.
        s.complete(e, OutboundCompletion::Success, t0, t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![f]);
        s.complete(b, OutboundCompletion::Success, t0, t0);
        s.complete(f, OutboundCompletion::Success, t0, t0);
        assert!(!s.lanes.contains_key(&lane_key), "idle lane reclaimed after last permit");

        // Lane reuse after full drain starts cleanly.
        let g = enqueue(&mut s);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![g]);
    }

    fn exact_stale_count(s: &SchedulerState) -> usize {
        s.candidates.iter().filter(|key| !s.candidate_key_is_current(key)).count()
    }

    #[test]
    fn cancelling_a_blocked_job_without_candidate_entry_does_not_inflate_stale_counter() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        let b = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        // B cannot be admitted (window full): it sleeps in the blocked
        // heap with no candidate entry outstanding.
        assert!(s.grant_ready(t0).is_empty());
        assert!(s.jobs[&b].in_blocked_heap);
        assert!(!s.jobs[&b].in_candidate_heap);
        let before = s.stale_candidates;
        s.cancel(b, t0);
        assert_eq!(s.stale_candidates, before, "no candidate entry, no stale candidate");
    }

    #[test]
    fn compaction_resets_stale_counter_without_retriggering() {
        let mut s = scheduler(
            limits(1),
            AgingPolicy { quantum: Duration::from_millis(1), max_boost: u8::MAX },
        );
        let t0 = base();
        let a = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        let j = fifo(&mut s, global(OutboundPriority::LOWEST), t0);
        // Aging promotion pushes a fresh entry for J alongside the
        // original one; the original is now an obsolete key for a
        // still-live job. (Driving promotion directly freezes that
        // moment: a full grant_ready would pop and discard the old
        // entry in the same pass.)
        s.promote_aging(t0 + Duration::from_millis(5));
        assert!(s.jobs.contains_key(&j));
        assert_eq!(s.candidates.len(), 2);
        assert_eq!(exact_stale_count(&s), 1);
        // Pile up cancelled entries so compaction triggers.
        for _ in 0..3 {
            let d = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
            s.cancel(d, t0);
        }
        assert!(s.stale_candidates * 2 > s.candidates.len());
        s.compact_candidate_heap_if_needed();
        // Retention is liveness-based: both of J's entries stay (job is
        // live), cancelled entries are gone. The trigger counter resets
        // to zero (retained obsolete keys are not recounted), so an
        // immediate second compaction is a no-op instead of a rebuild
        // loop on every enqueue.
        assert_eq!(s.candidates.len(), 2);
        assert_eq!(s.stale_candidates, 0);
        let heap_len = s.candidates.len();
        s.compact_candidate_heap_if_needed();
        assert_eq!(s.candidates.len(), heap_len);
        // And J is still grantable once the window frees: no valid
        // candidate was discarded by compaction.
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(2))), vec![j]);
    }

    #[test]
    fn stale_counter_resets_after_compaction_across_churn() {
        let mut s = scheduler(
            limits(100),
            AgingPolicy { quantum: Duration::from_millis(1), max_boost: u8::MAX },
        );
        let t0 = base();
        let mut pending = Vec::new();
        for _ in 0..6 {
            pending.push(fifo(&mut s, global(OutboundPriority::LOWEST), t0));
        }
        s.cancel(pending.remove(0), t0);
        s.cancel(pending.remove(2), t0);
        // Aging promotion supersedes entries; grant some, block none.
        let _ = s.grant_ready(t0 + Duration::from_millis(3));
        for job in pending.drain(..) {
            // Granted jobs are no longer in the waiting map; cancelling
            // their ids is a no-op in `remove_waiting`.
            s.cancel(job, t0);
        }
        // Compaction resets the trigger counter (retained obsolete
        // keys of live jobs are not recounted — see
        // `compact_candidate_heap_if_needed`).
        s.stale_candidates = s.candidates.len() + 1; // force the trigger
        s.compact_candidate_heap_if_needed();
        assert_eq!(s.stale_candidates, 0);
        assert!(s.candidates.iter().all(|key| reference_alive(key.reference, &s.jobs, &s.lanes)));
    }
    fn assert_rearm_extends<M>(mut s: SchedulerState, make: M, target: WindowRef)
    where
        M: Fn(u32, OutboundPriority) -> OutboundMeta,
    {
        let t0 = base();
        let enq = |s: &mut SchedulerState, weight: u32, prio: OutboundPriority| {
            s.enqueue(
                OutboundMeta { weight: NonZeroU32::new(weight).unwrap(), ..make(weight, prio) },
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                t0,
            )
            .unwrap()
            .job
        };
        let _ = enq;
        // A (weight 1) occupies one unit of the cap-3 window.
        let a = enq(&mut s, 1, OutboundPriority::NORMAL);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        // Heavy (weight 3) cannot fit alongside A: it reserves the
        // target window until A's debit expires at t0+60.
        let heavy = enq(&mut s, 3, OutboundPriority::NORMAL);
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(
            s.reservations.get(&target).and_then(|r| r.owner),
            Some(ReservationOwner::Job(heavy))
        );
        assert_eq!(s.reservations[&target].until, t0 + Duration::from_secs(60));
        // Light parks behind the reservation.
        let light = enq(&mut s, 1, OutboundPriority::HIGHEST);
        assert!(s.grant_ready(t0).is_empty());
        assert!(s.reservations[&target].queue.contains(&light));

        // Refund A just before the old deadline; Heavy is granted at
        // t0+59 and debits 3 units then. The post-grant rearm must
        // extend the reservation to the fresh debit's freeing instant
        // (t0+119), computed against post-debit state.
        s.complete(
            a,
            OutboundCompletion::NoRequest,
            t0 + Duration::from_secs(59),
            t0 + Duration::from_secs(59),
        );
        assert_eq!(jobs(&s.grant_ready(t0 + Duration::from_secs(59))), vec![heavy]);
        assert_eq!(
            s.reservations[&target].until,
            t0 + Duration::from_secs(119),
            "rearm must extend {target:?} against post-grant debit"
        );
        // Light stays held past the original deadline.
        assert!(s.grant_ready(t0 + Duration::from_secs(61)).is_empty());
    }

    #[test]
    fn rearm_after_grant_extends_each_applicable_window_family() {
        let chat1 = OutboundScope::Chat(OutboundChatKey::id(1));
        // Global (control family; already worked before the fix).
        assert_rearm_extends(
            scheduler(
                OutboundLimits {
                    global: vec![WindowLimit::new(3, Duration::from_secs(60))],
                    chat: vec![],
                },
                aging(),
            ),
            |_, prio| global(prio),
            WindowRef::Global,
        );
        // Class-global.
        assert_rearm_extends(
            SchedulerState::new_with_class_limits(
                OutboundLimits {
                    global: vec![WindowLimit::new(100, Duration::from_secs(60))],
                    chat: vec![],
                },
                OutboundClassLimits {
                    global: vec![OutboundClassWindowLimit::new(
                        OutboundClass::new(7),
                        3,
                        Duration::from_secs(60),
                    )],
                    chat: vec![],
                },
                aging(),
            )
            .unwrap(),
            |_, prio| meta_with_class(OutboundScope::Global, None, prio, 7),
            WindowRef::ClassGlobal(OutboundClass::new(7)),
        );
        // Chat.
        assert_rearm_extends(
            scheduler(
                OutboundLimits {
                    global: vec![WindowLimit::new(100, Duration::from_secs(60))],
                    chat: vec![WindowLimit::new(3, Duration::from_secs(60))],
                },
                aging(),
            ),
            |_, prio| meta(chat1.clone(), None, prio),
            WindowRef::Chat(OutboundChatKey::id(1)),
        );
        // Class-chat.
        assert_rearm_extends(
            SchedulerState::new_with_class_limits(
                OutboundLimits {
                    global: vec![WindowLimit::new(100, Duration::from_secs(60))],
                    chat: vec![WindowLimit::new(100, Duration::from_secs(60))],
                },
                OutboundClassLimits {
                    global: vec![],
                    chat: vec![OutboundClassWindowLimit::new(
                        OutboundClass::new(7),
                        3,
                        Duration::from_secs(60),
                    )],
                },
                aging(),
            )
            .unwrap(),
            |_, prio| meta_with_class(chat1.clone(), None, prio, 7),
            WindowRef::ClassChat(OutboundChatKey::id(1), OutboundClass::new(7)),
        );
    }

    #[test]
    fn reserved_candidate_parks_in_blocking_window_not_its_own_reservation() {
        let class_a = OutboundClass::new(1);
        let mut s = SchedulerState::new_with_class_limits(
            OutboundLimits {
                global: vec![WindowLimit::new(100, Duration::from_secs(60))],
                chat: vec![WindowLimit::new(2, Duration::from_secs(60))],
            },
            OutboundClassLimits {
                global: vec![OutboundClassWindowLimit::new(class_a, 2, Duration::from_secs(60))],
                chat: vec![],
            },
            aging(),
        )
        .unwrap();
        let t0 = base();
        let chat1 = OutboundScope::Chat(OutboundChatKey::id(1));
        // C0 fills the chat window; A0 takes one class-A global unit.
        let c0 =
            fifo(&mut s, meta_with_class(chat1.clone(), None, OutboundPriority::NORMAL, 2), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![c0]);
        let a0 = fifo(
            &mut s,
            meta_with_class(OutboundScope::Global, None, OutboundPriority::NORMAL, 1),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a0]);
        // H (chat, class A, weight 2) reserves the class-A global window.
        let h = s
            .enqueue(
                OutboundMeta {
                    weight: NonZeroU32::new(2).unwrap(),
                    ..meta_with_class(chat1.clone(), None, OutboundPriority::NORMAL, 1)
                },
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                t0,
            )
            .unwrap()
            .job;
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(
            s.reservations.get(&WindowRef::ClassGlobal(class_a)).and_then(|r| r.owner),
            Some(ReservationOwner::Job(h))
        );
        // K (chat, class B, weight 2) reserves the chat window.
        let k = s
            .enqueue(
                OutboundMeta {
                    weight: NonZeroU32::new(2).unwrap(),
                    ..meta_with_class(chat1.clone(), None, OutboundPriority::NORMAL, 2)
                },
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                t0,
            )
            .unwrap()
            .job;
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(
            s.reservations.get(&WindowRef::Chat(OutboundChatKey::id(1))).and_then(|r| r.owner),
            Some(ReservationOwner::Job(k))
        );
        // Refunding A0 re-arms H as a candidate while its own class-global
        // reservation is still active. Admission exempts H there but the
        // chat reservation (owned by K) produces Reserved: H must park in
        // the chat queue, not in its own class-global queue.
        s.complete(a0, OutboundCompletion::NoRequest, t0, t0);
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(s.jobs[&h].parked_in, Some(WindowRef::Chat(OutboundChatKey::id(1))));
        let chat_queue = &s.reservations[&WindowRef::Chat(OutboundChatKey::id(1))].queue;
        assert!(chat_queue.contains(&h));
        let own_queue = &s.reservations[&WindowRef::ClassGlobal(class_a)].queue;
        assert!(!own_queue.contains(&h));
    }

    // Independent capacity arithmetic: class cap3/60s and independent
    // chat cap3/120s. H owns class, but cannot leave K's chat hold.
    fn parked_foreign_owner_fixture(laned: bool) -> (SchedulerState, Instant, JobId, JobId) {
        let t0 = base();
        let class_a = OutboundClass::new(1);
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let mut s = SchedulerState::new_with_class_limits(
            OutboundLimits {
                global: vec![WindowLimit::new(100, Duration::from_secs(60))],
                chat: vec![WindowLimit::new(3, Duration::from_secs(120))],
            },
            OutboundClassLimits {
                global: vec![OutboundClassWindowLimit::new(class_a, 3, Duration::from_secs(60))],
                chat: vec![],
            },
            aging(),
        )
        .unwrap();
        let weighted = |scope, lane, class, weight, priority| OutboundMeta {
            weight: NonZeroU32::new(weight).unwrap(),
            ..meta_with_class(scope, lane, OutboundPriority::new(priority), class)
        };
        let c0 = fifo(&mut s, weighted(chat.clone(), None, 2, 1, 255), t0);
        let a0 = fifo(&mut s, weighted(OutboundScope::Global, None, 1, 1, 255), t0);
        let a2 = fifo(&mut s, weighted(OutboundScope::Global, None, 1, 1, 255), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![c0, a0, a2]);
        let t1 = t0 + Duration::from_secs(1);
        let a1 = fifo(&mut s, weighted(OutboundScope::Global, None, 1, 1, 255), t1);
        assert_eq!(jobs(&s.grant_ready(t1)), vec![a1]);
        let h = fifo(
            &mut s,
            weighted(chat.clone(), laned.then_some(OutboundLaneKey(17)), 1, 2, 255),
            t1,
        );
        assert!(s.grant_ready(t1).is_empty());
        let k = fifo(&mut s, weighted(chat, None, 2, 3, 255), t1);
        assert!(s.grant_ready(t1).is_empty());
        let class_window = WindowRef::ClassGlobal(class_a);
        let chat_window = WindowRef::Chat(OutboundChatKey::id(1));
        assert_eq!(s.reservations[&class_window].owner_job, Some(h));
        assert_eq!(s.reservations[&class_window].until, t0 + Duration::from_secs(60));
        assert_eq!(s.reservations[&chat_window].owner_job, Some(k));
        let t2 = t0 + Duration::from_secs(2);
        s.complete(a0, OutboundCompletion::NoRequest, t2, t2);
        assert!(s.grant_ready(t2).is_empty());
        assert_eq!(s.jobs[&h].parked_in.as_ref(), Some(&chat_window));
        assert_eq!(s.reservations[&class_window].owner_job, Some(h));
        assert_eq!(s.reservations[&class_window].until, t0 + Duration::from_secs(60));
        // H needs two free units, but there are still two class debits.
        assert!(!s.class_global_windows.get_mut(&class_a).unwrap().can_consume(t2, 2));
        (s, t0, h, a2)
    }

    #[test]
    fn foreign_parked_owner_expiry_allows_current_peer_rank() {
        for laned in [false, true] {
            let (mut s, t0, h, _) = parked_foreign_owner_fixture(laned);
            let class_a = OutboundClass::new(1);
            let class_window = WindowRef::ClassGlobal(class_a);
            let chat_window = WindowRef::Chat(OutboundChatKey::id(1));
            let t59 = t0 + Duration::from_secs(59);
            let weighted = |weight, priority| OutboundMeta {
                weight: NonZeroU32::new(weight).unwrap(),
                ..meta_with_class(OutboundScope::Global, None, OutboundPriority::new(priority), 1)
            };
            let first = fifo(&mut s, weighted(2, 255), t59);
            let old = fifo(&mut s, weighted(1, 253), t59);
            let young = fifo(&mut s, weighted(3, 255), t59);
            assert!(
                s.grant_ready(t59).is_empty(),
                "active owner must retain protection before expiry"
            );
            let t60 = t0 + Duration::from_secs(60);
            assert_eq!(jobs(&s.grant_ready(t60)), vec![first]);
            // Old has effective 254, Young 255. After First debits two
            // units, Young's full weight fits at t120, not t61.
            assert_eq!(s.reservations[&class_window].queue.iter().next(), Some(&young));
            assert_eq!(s.reservations[&class_window].until, t0 + Duration::from_secs(120));
            let t61 = t0 + Duration::from_secs(61);
            // The one remaining old debit expires; Old reaches 255 and wins
            // by original sequence. It fits despite Young needing all three.
            // H is still parked in the independent chat reservation until t120.
            assert_eq!(
                jobs(&s.grant_ready(t61)),
                vec![old],
                "expired foreign owner must not delay the now-fitting aged peer"
            );
            assert_eq!(s.jobs[&h].parked_in.as_ref(), Some(&chat_window));
            assert!(s.reservations[&chat_window].queue.contains(&h));
            assert!(s.jobs.contains_key(&young));
            assert_eq!(s.reservations[&class_window].until, t0 + Duration::from_secs(121));
        }
    }

    #[test]
    fn reservation_succession_preserves_fifo_for_equal_priority() {
        // #373 minimal trace: paced admission (tick after each
        // enqueue, as the actor does) of four NORMAL chat-1 jobs on
        // cap-1 global+chat windows. Job 0 grants, job 1 blocks and
        // reserves, jobs 2/3 park. FIFO within equal priority must
        // hold across reservation successions: [0, 1, 2, 3]. Before
        // the promoted-head re-park fix, the promoted head
        // was re-parked behind job 3 and grants were [0, 1, 3, 2].
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let mut expected: Vec<Vec<JobId>> = Vec::new();
        let mut ids = Vec::new();
        for _ in 0..4 {
            let job = fifo(&mut s, meta(chat.clone(), None, OutboundPriority::NORMAL), t0);
            ids.push(job);
            expected.push(jobs(&s.grant_ready(t0)));
        }
        assert_eq!(expected, vec![vec![ids[0]], vec![], vec![], vec![]]);

        let t1 = t0 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t1)), vec![ids[1]]);
        let t2 = t1 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t2)), vec![ids[2]]);
        let t3 = t2 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t3)), vec![ids[3]]);
    }

    #[test]
    fn same_priority_earlier_ready_tickets_do_not_depend_on_later_weights() {
        // Independent contract: FIFO within equal priority and rolling-window
        // debit. Where the next window can fit the earlier two tickets, the
        // weight of a later ticket cannot delay either of them.
        for capacity in 2..=4 {
            for tail_weight in 1..=capacity {
                let mut s = scheduler(limits(capacity), aging());
                let t0 = base();
                let mut debit = global(OutboundPriority::NORMAL);
                debit.weight = NonZeroU32::new(capacity).unwrap();
                let debit = fifo(&mut s, debit, t0);
                assert_eq!(jobs(&s.grant_ready(t0)), vec![debit]);
                let first = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
                assert!(s.grant_ready(t0).is_empty());
                let second = fifo(&mut s, global(OutboundPriority::NORMAL), t0);
                assert!(s.grant_ready(t0).is_empty());
                let mut tail = global(OutboundPriority::NORMAL);
                tail.weight = NonZeroU32::new(tail_weight).unwrap();
                fifo(&mut s, tail, t0);
                assert!(s.grant_ready(t0).is_empty());
                let t1 = t0 + Duration::from_secs(1);
                let actual = jobs(&s.grant_ready(t1));
                assert!(
                    actual.starts_with(&[first, second]),
                    "capacity={capacity}, tail={tail_weight}: {actual:?}"
                );
            }
        }
    }

    #[test]
    fn retired_owner_and_live_parked_queue_refill_matrix() {
        // Independent contract: the live owner retains protection until
        // its debit. At the next refill it is retired; all feasible
        // parked and fresh peers compete by current effective priority,
        // then original sequence. A surviving queue is not an exception.
        // Compare genuinely distinct priorities (no aging in this trace)
        // with complete convergence to HIGHEST before the peer refill.
        for mature in [false, true] {
            for capacity in [3, 4] {
                for full_debit in [false, true] {
                    for parked_tail in [false, true] {
                        for fresh_priority in [OutboundPriority::NORMAL, OutboundPriority::CRITICAL]
                        {
                            for chat_only in [false, true] {
                                let duration = Duration::from_secs(1);
                                let window = WindowLimit::new(capacity, duration);
                                let (limits, scope) = if chat_only {
                                    (
                                        OutboundLimits { global: Vec::new(), chat: vec![window] },
                                        OutboundScope::Chat(OutboundChatKey::id(1)),
                                    )
                                } else {
                                    (
                                        OutboundLimits { global: vec![window], chat: Vec::new() },
                                        OutboundScope::Global,
                                    )
                                };
                                let mut s = scheduler(
                                    limits,
                                    AgingPolicy {
                                        quantum: if mature {
                                            Duration::from_millis(1)
                                        } else {
                                            Duration::from_secs(3600)
                                        },
                                        max_boost: u8::MAX,
                                    },
                                );
                                let t0 = base();
                                let weighted = |priority, weight| OutboundMeta {
                                    weight: NonZeroU32::new(weight).unwrap(),
                                    ..meta(scope.clone(), None, priority)
                                };
                                let exhausted =
                                    fifo(&mut s, weighted(OutboundPriority::NORMAL, capacity), t0);
                                assert_eq!(jobs(&s.grant_ready(t0)), vec![exhausted]);
                                let owner_weight = if full_debit { capacity } else { capacity - 1 };
                                let owner = fifo(
                                    &mut s,
                                    weighted(OutboundPriority::NORMAL, owner_weight),
                                    t0,
                                );
                                assert!(s.grant_ready(t0).is_empty());
                                let head = fifo(&mut s, weighted(OutboundPriority::NORMAL, 1), t0);
                                assert!(s.grant_ready(t0).is_empty());
                                let tail = parked_tail.then(|| {
                                    let id =
                                        fifo(&mut s, weighted(OutboundPriority::NORMAL, 1), t0);
                                    assert!(s.grant_ready(t0).is_empty());
                                    id
                                });

                                // All older tickets have equal priority/FIFO order.
                                // The owner's fresh debit either leaves no slot,
                                // or leaves exactly one for its promoted head.
                                let t1 = t0 + duration;
                                assert!(s.grant_ready(t1 - Duration::from_millis(1)).is_empty());
                                let first_refill =
                                    if full_debit { vec![owner] } else { vec![owner, head] };
                                assert_eq!(jobs(&s.grant_ready(t1)), first_refill);
                                let fresh = fifo(&mut s, weighted(fresh_priority, 1), t1);
                                assert!(s.grant_ready(t1).is_empty());

                                let t2 = t1 + duration;
                                assert!(s.grant_ready(t2 - Duration::from_millis(1)).is_empty());
                                // The older peers retain original sequence even
                                // if they aged from different effective levels.
                                let mut expected = Vec::new();
                                if full_debit {
                                    expected.push(head);
                                }
                                if let Some(tail) = tail {
                                    expected.push(tail);
                                }
                                let genuinely_higher =
                                    !mature && fresh_priority == OutboundPriority::CRITICAL;
                                if genuinely_higher {
                                    expected.insert(0, fresh);
                                } else {
                                    expected.push(fresh);
                                }
                                assert_eq!(s.snapshot().pending, expected.len());
                                assert_eq!(
                                    jobs(&s.grant_ready(t2)),
                                    expected,
                                    "{capacity}/{full_debit}/{parked_tail}/{fresh_priority:?}/\
                                     {chat_only}/{mature}",
                                );
                                assert_eq!(s.snapshot().pending, 0);
                                assert!(s.grant_ready(t2).is_empty());
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn reservation_promoted_head_competes_by_priority_at_expiry() {
        // Heavy reservation owner keeps the window while full; at
        // expiry the promoted queue head (CRITICAL) competes by
        // priority and wins the freed slot, the heavy job grants at
        // the next expiry. Ownership transfer at promotion must not
        // change this ordering.
        let limits = OutboundLimits {
            global: vec![WindowLimit::new(2, Duration::from_secs(1))],
            chat: Vec::new(),
        };
        let mut s = scheduler(limits, aging());
        let t0 = base();
        let weighted =
            |scope: OutboundScope, priority: OutboundPriority, weight: u32| OutboundMeta {
                scope,
                lane: None,
                class: OutboundClass::new(0),
                priority,
                weight: NonZeroU32::new(weight).unwrap(),
            };
        let j1 = fifo(
            &mut s,
            weighted(OutboundScope::Chat(OutboundChatKey::id(1)), OutboundPriority::NORMAL, 1),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![j1]);
        let j2 = fifo(
            &mut s,
            weighted(OutboundScope::Chat(OutboundChatKey::id(1)), OutboundPriority::NORMAL, 2),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), Vec::<JobId>::new());
        let j3 = fifo(
            &mut s,
            weighted(OutboundScope::Chat(OutboundChatKey::id(2)), OutboundPriority::CRITICAL, 1),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), Vec::<JobId>::new());

        let t1 = t0 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t1)), vec![j3]);
        let t2 = t1 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t2)), vec![j2]);
    }

    #[test]
    fn reservation_succession_with_lane_head_preserves_fifo() {
        // Lane variant of the succession trace (#373 review): a lane
        // owner blocks, a lane-less job parks, the lane's next head
        // arrives after the owner grants. FIFO across the succession
        // must hold ([a1, a2, b1, b2]); the promoted set is pass-local,
        // so no stale lane reference can re-park a later lane job
        // ahead of the parked queue.
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let chat = OutboundScope::Chat(OutboundChatKey::id(1));
        let lane = Some(OutboundLaneKey(7));
        let a1 = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a1]);
        // Serial lanes hold their lock until completion.
        s.complete(a1, OutboundCompletion::Success, t0, t0);
        let a2 = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), Vec::<JobId>::new());
        let b1 = fifo(&mut s, meta(chat.clone(), None, OutboundPriority::NORMAL), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), Vec::<JobId>::new());

        let t1 = t0 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t1)), vec![a2]);
        s.complete(a2, OutboundCompletion::Success, t1, t1);
        let b2 = fifo(&mut s, meta(chat.clone(), lane, OutboundPriority::NORMAL), t1);
        assert_eq!(jobs(&s.grant_ready(t1)), Vec::<JobId>::new());

        let t2 = t1 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t2)), vec![b1]);
        s.complete(b1, OutboundCompletion::Success, t2, t2);
        let t3 = t2 + Duration::from_secs(1);
        assert_eq!(jobs(&s.grant_ready(t3)), vec![b2]);
    }

    #[test]
    fn enqueue_weight_fit_matrix_matches_canonical_policy() {
        let w = |capacity: u32| WindowLimit::new(capacity, Duration::from_secs(60));
        let wk = |capacity: u32, kind: WindowChatKind| {
            WindowLimit::for_chat_kind(capacity, Duration::from_secs(60), kind)
        };
        let cw = |class: u64, capacity: u32| {
            OutboundClassWindowLimit::new(
                OutboundClass::new(class),
                capacity,
                Duration::from_secs(60),
            )
        };
        let regular = OutboundScope::Chat(OutboundChatKey::id(5));
        let channel = OutboundScope::Chat(OutboundChatKey::id(-1001234567890));

        // (name, global, class-global, chat, class-chat, scope, class, weight, expected
        // capacity)
        type FitCase = (
            &'static str,
            Vec<WindowLimit>,
            Vec<OutboundClassWindowLimit>,
            Vec<WindowLimit>,
            Vec<OutboundClassWindowLimit>,
            OutboundScope,
            u64,
            u32,
            Option<u32>,
        );
        let cases: Vec<FitCase> = vec![
            (
                "zero capacity is a pause, not a failure",
                vec![w(0)],
                vec![],
                vec![],
                vec![],
                OutboundScope::Global,
                0,
                3,
                None,
            ),
            (
                "equality fits",
                vec![w(2)],
                vec![],
                vec![],
                vec![],
                OutboundScope::Global,
                0,
                2,
                None,
            ),
            (
                "global too small",
                vec![w(1)],
                vec![],
                vec![],
                vec![],
                OutboundScope::Global,
                0,
                2,
                Some(1),
            ),
            (
                "global reported before class-global",
                vec![w(2)],
                vec![cw(7, 1)],
                vec![],
                vec![],
                OutboundScope::Global,
                7,
                3,
                Some(2),
            ),
            (
                "class-global too small",
                vec![w(100)],
                vec![cw(7, 1)],
                vec![],
                vec![],
                OutboundScope::Global,
                7,
                2,
                Some(1),
            ),
            (
                "class-global mismatch ignored",
                vec![w(100)],
                vec![cw(8, 1), cw(7, 100)],
                vec![],
                vec![],
                OutboundScope::Global,
                7,
                2,
                None,
            ),
            (
                "chat kind mismatch ignored",
                vec![w(100)],
                vec![],
                vec![wk(1, WindowChatKind::NonChannel)],
                vec![],
                channel.clone(),
                0,
                2,
                None,
            ),
            (
                "chat kind match applies",
                vec![w(100)],
                vec![],
                vec![wk(1, WindowChatKind::NonChannel)],
                vec![],
                regular.clone(),
                0,
                2,
                Some(1),
            ),
            (
                "chat reported before class-chat",
                vec![w(100)],
                vec![],
                vec![w(2)],
                vec![cw(7, 1)],
                regular.clone(),
                7,
                3,
                Some(2),
            ),
            (
                "class-chat too small",
                vec![w(100)],
                vec![],
                vec![w(100)],
                vec![cw(7, 1)],
                regular.clone(),
                7,
                2,
                Some(1),
            ),
            (
                "class-chat mismatch ignored",
                vec![w(100)],
                vec![],
                vec![w(100)],
                vec![cw(8, 1)],
                regular.clone(),
                7,
                2,
                None,
            ),
            (
                "global scope ignores chat windows",
                vec![w(100)],
                vec![],
                vec![w(1)],
                vec![],
                OutboundScope::Global,
                0,
                2,
                None,
            ),
        ];

        for (name, global, class_global, chat, class_chat, scope, class, weight, expected) in cases
        {
            let mut s = SchedulerState::new_with_class_limits(
                OutboundLimits { global, chat },
                OutboundClassLimits { global: class_global, chat: class_chat },
                aging(),
            )
            .unwrap();
            let t0 = base();
            let meta = OutboundMeta {
                weight: NonZeroU32::new(weight).unwrap(),
                ..meta_with_class(scope.clone(), None, OutboundPriority::NORMAL, class)
            };
            let outcome = s.enqueue(meta, OutboundEnqueueMode::Fifo, usize::MAX, None, t0);
            match (expected, outcome) {
                (None, Ok(_)) => {}
                (
                    Some(capacity),
                    Err(EnqueueError::WeightExceedsWindow {
                        scope: err_scope,
                        weight: err_weight,
                        capacity: err_capacity,
                    }),
                ) => {
                    assert_eq!(err_scope, scope, "{name}");
                    assert_eq!(err_weight.get(), weight, "{name}");
                    assert_eq!(err_capacity, capacity, "{name}");
                }
                (expected, outcome) => {
                    panic!("{name}: expected capacity {expected:?}, got {outcome:?}")
                }
            }
        }
    }

    #[test]
    fn settings_update_weight_fit_agrees_with_enqueue_policy() {
        let t0 = base();
        let regular = OutboundScope::Chat(OutboundChatKey::id(5));
        let channel = OutboundScope::Chat(OutboundChatKey::id(-1001234567890));
        let build = |scope: OutboundScope, class: u64, weight: u32| {
            let mut s = scheduler(limits(100), aging());
            let meta = OutboundMeta {
                weight: NonZeroU32::new(weight).unwrap(),
                ..meta_with_class(scope, None, OutboundPriority::NORMAL, class)
            };
            let job = s.enqueue(meta, OutboundEnqueueMode::Fifo, usize::MAX, None, t0).unwrap().job;
            (s, job)
        };

        // Ordinary update: global too small rejects atomically.
        let (mut s, job) = build(regular.clone(), 7, 2);
        let before = s.global_limits().to_vec();
        assert!(matches!(
            s.set_limits(
                OutboundLimits {
                    global: vec![WindowLimit::new(1, Duration::from_secs(60))],
                    chat: vec![],
                },
                t0,
            ),
            Err(SchedulerConfigError::PendingWeightExceedsWindow { weight: 2, capacity: 1, .. })
        ));
        assert_eq!(s.global_limits(), before.as_slice());
        assert_eq!(jobs(&s.grant_ready(t0)), vec![job], "old limits still admit after rejection");

        // Ordinary update: kind-mismatched chat window does not apply.
        let (mut s, job) = build(channel.clone(), 0, 2);
        assert!(s
            .set_limits(
                OutboundLimits {
                    global: vec![WindowLimit::new(100, Duration::from_secs(60))],
                    chat: vec![WindowLimit::for_chat_kind(
                        1,
                        Duration::from_secs(60),
                        WindowChatKind::NonChannel,
                    )],
                },
                t0,
            )
            .is_ok());
        assert_eq!(jobs(&s.grant_ready(t0)), vec![job]);

        // Ordinary update: equality fits; zero capacity pauses (update ok).
        let (mut s, _job) = build(regular.clone(), 0, 2);
        assert!(s
            .set_limits(
                OutboundLimits {
                    global: vec![WindowLimit::new(2, Duration::from_secs(60))],
                    chat: vec![],
                },
                t0,
            )
            .is_ok());
        let (mut s2, _job2) = build(regular.clone(), 0, 2);
        assert!(s2
            .set_limits(
                OutboundLimits {
                    global: vec![WindowLimit::new(0, Duration::from_secs(60))],
                    chat: vec![],
                },
                t0,
            )
            .is_ok());
        assert!(s2.grant_ready(t0).is_empty(), "zero-capacity update pauses like enqueue");

        // Class update: class-global too small rejects atomically.
        let (mut s, job) = build(regular.clone(), 7, 2);
        assert!(matches!(
            s.set_class_limits(
                OutboundClassLimits {
                    global: vec![OutboundClassWindowLimit::new(
                        OutboundClass::new(7),
                        1,
                        Duration::from_secs(60),
                    )],
                    chat: vec![],
                },
                t0,
            ),
            Err(SchedulerConfigError::PendingWeightExceedsWindow { weight: 2, capacity: 1, .. })
        ));
        assert!(s.class_limits().global.is_empty());
        assert_eq!(jobs(&s.grant_ready(t0)), vec![job]);
    }
    #[test]
    fn unrepresentable_window_duration_is_rejected_at_construction_and_update() {
        let huge =
            OutboundLimits { global: vec![WindowLimit::new(1, Duration::MAX)], chat: vec![] };
        assert!(matches!(
            SchedulerState::new(huge.clone(), aging()),
            Err(SchedulerConfigError::UnrepresentableWindowDuration)
        ));
        let huge_class = OutboundClassLimits {
            global: vec![OutboundClassWindowLimit::new(OutboundClass::new(0), 1, Duration::MAX)],
            chat: vec![],
        };
        assert!(matches!(
            SchedulerState::new_with_class_limits(limits(100), huge_class.clone(), aging()),
            Err(SchedulerConfigError::UnrepresentableWindowDuration)
        ));

        let mut s = scheduler(limits(100), aging());
        let before = s.global_limits().to_vec();
        let t0 = base();
        assert!(matches!(
            s.set_limits(huge, t0),
            Err(SchedulerConfigError::UnrepresentableWindowDuration)
        ));
        assert_eq!(s.global_limits(), before.as_slice(), "rejected update keeps old limits");
        assert!(matches!(
            s.set_class_limits(huge_class, t0),
            Err(SchedulerConfigError::UnrepresentableWindowDuration)
        ));
        assert!(s.class_limits().global.is_empty(), "rejected update keeps old class limits");
    }

    #[test]
    fn saturating_add_matches_exhaustive_maximum_on_a_finite_timeline() {
        for cap in 0..=32_u64 {
            for at in 0..=cap {
                let mut previous = at;
                for ns in 0..=64 {
                    let actual = saturating_add(at, Duration::from_nanos(ns), |start, offset| {
                        let time = start + u64::try_from(offset.as_nanos()).unwrap();
                        (time <= cap).then_some(time)
                    });
                    let oracle = (0..=ns).rev().find(|&offset| at + offset <= cap).unwrap() + at;
                    assert_eq!(actual, oracle, "at={at} delay={ns} cap={cap}");
                    assert!(actual >= previous);
                    previous = actual;
                }
            }
        }
    }

    #[test]
    fn absurd_retry_after_penalizes_without_panic_or_early_admission() {
        let mut s = scheduler(limits(100), aging());
        let t0 = base();
        let chat = OutboundChatKey::id(1);
        let a = fifo(
            &mut s,
            meta(OutboundScope::Chat(chat.clone()), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![a]);
        // Previously: `penalty_observed_at + Duration::MAX` panicked,
        // after the lifecycle transition had already been committed.
        s.complete(
            a,
            OutboundCompletion::RetryAfter {
                scope: OutboundScope::Chat(chat.clone()),
                duration: Duration::MAX,
            },
            t0,
            t0,
        );
        let b = fifo(
            &mut s,
            meta(OutboundScope::Chat(chat.clone()), None, OutboundPriority::CRITICAL),
            t0,
        );
        // No early admission: still penalized a century later.
        let century = t0 + Duration::from_secs(100 * 365 * 24 * 60 * 60);
        assert!(s.grant_ready(t0 + Duration::from_secs(60)).is_empty());
        assert!(s.grant_ready(century).is_empty());
        // Other scopes are unaffected.
        let other = fifo(
            &mut s,
            meta(OutboundScope::Chat(OutboundChatKey::id(2)), None, OutboundPriority::NORMAL),
            t0,
        );
        assert_eq!(jobs(&s.grant_ready(t0)), vec![other]);
        let _ = b;
    }

    #[test]
    fn cancelled_parked_lane_does_not_promote_its_newer_successor_ahead_of_peer() {
        for other_chat in [1, 2] {
            let mut s = scheduler(limits(1), aging());
            let t0 = base();
            let priority = OutboundPriority::NORMAL;
            let origin = OutboundScope::Chat(OutboundChatKey::id(1));
            let scope = OutboundScope::Chat(OutboundChatKey::id(other_chat));
            let lane = Some(OutboundLaneKey(1));
            let fill = fifo(&mut s, meta(origin.clone(), None, priority), t0);
            assert_eq!(jobs(&s.grant_ready(t0)), vec![fill]);
            let owner = fifo(&mut s, meta(origin, None, priority), t0);
            assert!(s.grant_ready(t0).is_empty());
            let head = fifo(&mut s, meta(scope.clone(), lane, priority), t0);
            assert!(s.grant_ready(t0).is_empty());

            let peer = fifo(&mut s, meta(scope.clone(), None, priority), t0);
            let successor = fifo(&mut s, meta(scope, lane, priority), t0);
            assert!(s.grant_ready(t0).is_empty());
            s.cancel(head, t0);
            for (tick, expected) in [(1, owner), (2, peer), (3, successor)] {
                let actual = jobs(&s.grant_ready(t0 + Duration::from_secs(tick)));
                assert_eq!(actual, vec![expected], "chat={other_chat}, tick={tick}");
            }
        }
    }

    // Two staggered weight-2 debits fill the window. At the first
    // expiration, a previously blocked weight-1 owner fits. Completing it
    // drains its lane, but leaves one unit of budget, which is not enough
    // for the previously parked weight-2 peers before the next expiration.
    fn lane_generation_hold(
        mode: OutboundLaneMode,
        keep_live: bool,
    ) -> (SchedulerState, Instant, OutboundLaneKey, Option<JobId>) {
        let start = base();
        let owner_lane = OutboundLaneKey(1);
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(4, Duration::from_secs(10))],
                chat: vec![],
            },
            aging(),
        );
        let priority = OutboundPriority::HIGHEST;
        let heavy = || OutboundMeta { weight: NonZeroU32::new(2).unwrap(), ..global(priority) };
        let one = start + Duration::from_secs(1);
        for at in [start, one] {
            let debit = fifo(&mut s, heavy(), at);
            assert_eq!(jobs(&s.grant_ready(at)), vec![debit]);
            s.complete(debit, OutboundCompletion::Success, at, at);
        }
        let owner = s
            .enqueue_with_lane_mode(
                meta(OutboundScope::Global, Some(owner_lane), priority),
                mode,
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                one,
            )
            .unwrap()
            .job;
        for _ in 0..2 {
            fifo(&mut s, heavy(), one);
        }
        assert!(s.grant_ready(one).is_empty());

        let ten = start + Duration::from_secs(10);
        assert_eq!(jobs(&s.grant_ready(ten)), vec![owner]);
        let successor = keep_live.then(|| {
            s.enqueue_with_lane_mode(
                meta(OutboundScope::Global, Some(owner_lane), priority),
                mode,
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                ten,
            )
            .unwrap()
            .job
        });
        s.complete(owner, OutboundCompletion::Success, ten, ten);
        assert_eq!(s.lanes.contains_key(&owner_lane), keep_live, "previous lane lifetime");
        assert_eq!(
            s.snapshot().pending,
            2 + usize::from(keep_live),
            "both older peers stay queued"
        );
        (s, ten, owner_lane, successor)
    }

    #[test]
    fn newly_created_lane_key_does_not_inherit_granted_owners_reservation() {
        // Candidate reference: once the original lane has drained, choosing
        // a reused or never-used key has the same public meaning. Do not
        // rely on the internal Reservation owner/backlink to decide the
        // expectation: compare observed admission for the two key choices.
        let modes = [
            OutboundLaneMode::Serial,
            OutboundLaneMode::OrderedStart,
            OutboundLaneMode::BoundedOrderedStart(std::num::NonZeroUsize::new(2).unwrap()),
        ];
        let observed = modes.map(|mode| {
            [false, true].map(|reuse| {
                let (mut s, at, prior, _) = lane_generation_hold(mode, false);
                let lane = if reuse { prior } else { OutboundLaneKey(2) };
                let new = s
                    .enqueue_with_lane_mode(
                        meta(OutboundScope::Global, Some(lane), OutboundPriority::HIGHEST),
                        mode,
                        OutboundEnqueueMode::Fifo,
                        usize::MAX,
                        None,
                        at,
                    )
                    .unwrap()
                    .job;
                jobs(&s.grant_ready(at)).contains(&new)
            })
        });
        assert_eq!(observed.map(|[fresh, _]| fresh), [false; 3], "fresh-lane control");
        assert!(
            observed.iter().all(|[fresh, reused]| fresh == reused),
            "{modes:?}: [fresh, reused] admission was {observed:?}"
        );
    }

    #[test]
    fn surviving_lane_keeps_its_existing_owner_exemption() {
        // Historical test identity retained. The former transferable
        // exemption conflicts with the weighted progress contract; a live
        // lane keeps ordering, not its completed owner's exemption.
        for mode in [
            OutboundLaneMode::Serial,
            OutboundLaneMode::OrderedStart,
            OutboundLaneMode::BoundedOrderedStart(std::num::NonZeroUsize::new(2).unwrap()),
        ] {
            let (mut s, at, _, successor) = lane_generation_hold(mode, true);
            assert!(s.grant_ready(at).is_empty(), "{mode:?}");
            assert!(s.jobs.contains_key(&successor.unwrap()), "{mode:?}: lane ticket retained");
        }
    }

    #[test]
    fn exact_reservation_ticket_bounds_weighted_progress_during_live_lane_succession() {
        // Independent bound: after the original owner grants at t, the
        // remaining unit debits of a fixed single rolling window expire
        // by t+W. Without other constraints, each earlier weight=capacity
        // peer grants by its next W boundary, regardless of later ready
        // successors. No successor can spend an inherited exemption.
        // Confirm both already-highest and fully aged older tickets.
        let modes = [
            OutboundLaneMode::Serial,
            OutboundLaneMode::OrderedStart,
            OutboundLaneMode::BoundedOrderedStart(std::num::NonZeroUsize::new(2).unwrap()),
        ];
        for mode in modes {
            for aged in [false, true] {
                for cancel_first in [false, true] {
                    for chat_only in [false, true] {
                        let duration = Duration::from_secs(10);
                        let limit = WindowLimit::new(2, duration);
                        let (limits, scope) = if chat_only {
                            (
                                OutboundLimits { global: Vec::new(), chat: vec![limit] },
                                OutboundScope::Chat(OutboundChatKey::id(1)),
                            )
                        } else {
                            (
                                OutboundLimits { global: vec![limit], chat: Vec::new() },
                                OutboundScope::Global,
                            )
                        };
                        let mut s = scheduler(
                            limits,
                            AgingPolicy { quantum: Duration::from_millis(1), max_boost: u8::MAX },
                        );
                        let t0 = base();
                        let lane = Some(OutboundLaneKey(1));
                        let older_priority =
                            if aged { OutboundPriority::NORMAL } else { OutboundPriority::HIGHEST };
                        let weighted = |priority, weight, lane| OutboundMeta {
                            weight: NonZeroU32::new(weight).unwrap(),
                            ..meta(scope.clone(), lane, priority)
                        };
                        let fill = fifo(&mut s, weighted(OutboundPriority::HIGHEST, 2, None), t0);
                        assert_eq!(jobs(&s.grant_ready(t0)), vec![fill]);
                        s.complete(fill, OutboundCompletion::Success, t0, t0);
                        let enqueue_lane = |s: &mut SchedulerState, priority, now| {
                            s.enqueue_with_lane_mode(
                                weighted(priority, 1, lane),
                                mode,
                                OutboundEnqueueMode::Fifo,
                                usize::MAX,
                                None,
                                now,
                            )
                            .unwrap()
                            .job
                        };
                        let at = t0 + Duration::from_secs(1);
                        let owner = enqueue_lane(&mut s, older_priority, at);
                        assert!(s.grant_ready(at).is_empty());
                        let h1 = fifo(&mut s, weighted(older_priority, 2, None), at);
                        let h2 = fifo(&mut s, weighted(older_priority, 2, None), at);
                        assert!(s.grant_ready(at).is_empty());
                        let first_window = t0 + duration;
                        assert_eq!(jobs(&s.grant_ready(first_window)), vec![owner]);

                        // Keep the lane live with a bounded burst of newer
                        // successors. For OrderedStart, explicitly release
                        // on start; other modes release through completion.
                        let successor1 =
                            enqueue_lane(&mut s, OutboundPriority::HIGHEST, first_window);
                        let successor2 =
                            enqueue_lane(&mut s, OutboundPriority::HIGHEST, first_window);
                        assert!(s.grant_ready(first_window).is_empty());
                        let midway = first_window + Duration::from_secs(6);
                        if mode == OutboundLaneMode::OrderedStart {
                            s.start(owner, midway);
                        }
                        s.complete(owner, OutboundCompletion::Success, midway, midway);
                        if cancel_first {
                            s.cancel(h1, midway);
                        }
                        assert!(s.grant_ready(midway).is_empty(), "{mode:?}/{aged}/{cancel_first}");

                        let heavy = if cancel_first { vec![h2] } else { vec![h1, h2] };
                        let mut deadline = first_window + duration;
                        for id in heavy {
                            assert_eq!(
                                jobs(&s.grant_ready(deadline)),
                                vec![id],
                                "{mode:?}/{aged}/{cancel_first}/{chat_only}"
                            );
                            s.complete(id, OutboundCompletion::Success, deadline, deadline);
                            deadline += duration;
                        }
                        // Lane FIFO and progress are still required once
                        // that prior weighted work drains. The two remaining
                        // unit jobs fit in one fresh window; Serial may need
                        // the head completion in between, and Bounded may
                        // deliver both together.
                        let mut actual = Vec::new();
                        for _ in 0..2 {
                            let granted = jobs(&s.grant_ready(deadline));
                            assert!(!granted.is_empty(), "{mode:?}: lane stalled");
                            for id in granted {
                                if mode == OutboundLaneMode::OrderedStart {
                                    s.start(id, deadline);
                                }
                                s.complete(id, OutboundCompletion::Success, deadline, deadline);
                                actual.push(id);
                            }
                            if actual.len() == 2 {
                                break;
                            }
                        }
                        assert_eq!(actual, vec![successor1, successor2]);
                        assert!(s.grant_ready(deadline).is_empty());
                    }
                }
            }
        }
    }

    #[test]
    fn fitting_older_prefix_is_independent_of_later_lane_successors() {
        // Independent expected trace: the older prefix sums to capacity,
        // grants at T, then a full-window peer grants at T+W. Later
        // arrivals cannot move either deadline. Include a control without
        // successors and arrivals both before and after the first grant.
        for capacity in 3..=5 {
            for owner_weight in 1..=capacity - 2 {
                for mixed in [false, true] {
                    for mode in [
                        OutboundLaneMode::Serial,
                        OutboundLaneMode::OrderedStart,
                        OutboundLaneMode::BoundedOrderedStart(
                            std::num::NonZeroUsize::new(2).unwrap(),
                        ),
                    ] {
                        for arrival in 0..=2 {
                            let w = Duration::from_secs(10);
                            let mut s = scheduler(
                                OutboundLimits {
                                    global: vec![WindowLimit::new(capacity, w)],
                                    chat: vec![],
                                },
                                aging(),
                            );
                            let t0 = base();
                            let at = t0 + Duration::from_secs(1);
                            let t = t0 + w;
                            let weighted = |weight, lane| OutboundMeta {
                                weight: NonZeroU32::new(weight).unwrap(),
                                ..meta(OutboundScope::Global, lane, OutboundPriority::HIGHEST)
                            };
                            let fill = fifo(&mut s, weighted(capacity, None), t0);
                            assert_eq!(jobs(&s.grant_ready(t0)), vec![fill]);
                            s.complete(fill, OutboundCompletion::Success, t0, t0);
                            let lane = Some(OutboundLaneKey(1));
                            let enqueue_lane = |s: &mut SchedulerState, weight, instant| {
                                s.enqueue_with_lane_mode(
                                    weighted(weight, lane),
                                    mode,
                                    OutboundEnqueueMode::Fifo,
                                    usize::MAX,
                                    None,
                                    instant,
                                )
                                .unwrap()
                                .job
                            };
                            let owner = enqueue_lane(&mut s, owner_weight, at);
                            assert!(s.grant_ready(at).is_empty());
                            let mut prefix = vec![owner];
                            let remainder = capacity - owner_weight;
                            let weights = if mixed {
                                vec![1, remainder - 1]
                            } else {
                                vec![1; remainder as usize]
                            };
                            for weight in weights {
                                prefix.push(fifo(&mut s, weighted(weight, None), at));
                                assert!(s.grant_ready(at).is_empty());
                            }
                            let heavy = fifo(&mut s, weighted(capacity, None), at);
                            assert!(s.grant_ready(at).is_empty());
                            let mut later = Vec::new();
                            if arrival == 1 {
                                for _ in 0..3 {
                                    later.push(enqueue_lane(&mut s, 1, at));
                                }
                                assert!(s.grant_ready(at).is_empty());
                            }
                            assert_eq!(
                                jobs(&s.grant_ready(t)),
                                prefix,
                                "{capacity}/{owner_weight}/{mixed}/{mode:?}/{arrival}"
                            );
                            for id in prefix {
                                if id == owner && mode == OutboundLaneMode::OrderedStart {
                                    s.start(id, t);
                                }
                                s.complete(id, OutboundCompletion::Success, t, t);
                            }
                            if arrival == 2 {
                                for _ in 0..3 {
                                    later.push(enqueue_lane(&mut s, 1, t));
                                }
                            }
                            assert!(s.grant_ready(t).is_empty());
                            assert!(s.grant_ready(t + w - Duration::from_millis(1)).is_empty());
                            assert_eq!(jobs(&s.grant_ready(t + w)), vec![heavy]);
                            s.complete(heavy, OutboundCompletion::Success, t + w, t + w);
                            let mut seen = Vec::new();
                            for _ in 0..=later.len() {
                                for id in jobs(&s.grant_ready(t + w * 2)) {
                                    if mode == OutboundLaneMode::OrderedStart {
                                        s.start(id, t + w * 2);
                                    }
                                    s.complete(
                                        id,
                                        OutboundCompletion::Success,
                                        t + w * 2,
                                        t + w * 2,
                                    );
                                    seen.push(id);
                                }
                            }
                            assert_eq!(seen, later);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn parked_priority_convergence_preserves_original_sequence() {
        // Independent expected order from the published rank formula:
        // min(base + elapsed / quantum, 255), then original sequence.
        // Fixed full-window peers remove any ambiguity about fit.
        for capacity in 2..=4 {
            for deficit in 1..=3u8 {
                for quantum in [4, 10, 30] {
                    for mode in [
                        None,
                        Some(OutboundLaneMode::Serial),
                        Some(OutboundLaneMode::OrderedStart),
                        Some(OutboundLaneMode::BoundedOrderedStart(
                            std::num::NonZeroUsize::new(2).unwrap(),
                        )),
                    ] {
                        for chat_only in [false, true] {
                            let w = Duration::from_secs(10);
                            let limit = WindowLimit::new(capacity, w);
                            let (limits, scope) = if chat_only {
                                (
                                    OutboundLimits { global: vec![], chat: vec![limit] },
                                    OutboundScope::Chat(OutboundChatKey::id(1)),
                                )
                            } else {
                                (
                                    OutboundLimits { global: vec![limit], chat: vec![] },
                                    OutboundScope::Global,
                                )
                            };
                            let mut s = scheduler(
                                limits,
                                AgingPolicy {
                                    quantum: Duration::from_secs(quantum),
                                    max_boost: 255,
                                },
                            );
                            let t0 = base();
                            let weighted = |weight, priority, lane| OutboundMeta {
                                weight: NonZeroU32::new(weight).unwrap(),
                                ..meta(scope.clone(), lane, OutboundPriority::new(priority))
                            };
                            let fill = fifo(&mut s, weighted(capacity, 255, None), t0);
                            assert_eq!(jobs(&s.grant_ready(t0)), vec![fill]);
                            s.complete(fill, OutboundCompletion::Success, t0, t0);
                            let owner =
                                fifo(&mut s, weighted(1, 255, None), t0 + Duration::from_secs(1));
                            assert!(s.grant_ready(t0 + Duration::from_secs(1)).is_empty());
                            let at = t0 + Duration::from_secs(2);
                            let older_meta =
                                weighted(capacity, 255 - deficit, mode.map(|_| OutboundLaneKey(1)));
                            let older = match mode {
                                Some(mode) => {
                                    s.enqueue_with_lane_mode(
                                        older_meta,
                                        mode,
                                        OutboundEnqueueMode::Fifo,
                                        usize::MAX,
                                        None,
                                        at,
                                    )
                                    .unwrap()
                                    .job
                                }
                                None => fifo(&mut s, older_meta, at),
                            };
                            assert!(s.grant_ready(at).is_empty());
                            let at = t0 + Duration::from_secs(3);
                            let younger = fifo(&mut s, weighted(capacity, 255, None), at);
                            assert!(s.grant_ready(at).is_empty());
                            assert_eq!(jobs(&s.grant_ready(t0 + w)), vec![owner]);
                            s.complete(owner, OutboundCompletion::Success, t0 + w, t0 + w);
                            // The older has waited exactly 18s at the next
                            // full window. Distinct higher current priority
                            // wins unless the older has actually matured.
                            let mature = 18 / quantum >= u64::from(deficit);
                            let expected = if mature { [older, younger] } else { [younger, older] };
                            for (i, id) in expected.into_iter().enumerate() {
                                let instant = t0 + w * (2 + i as u32);
                                assert!(s
                                    .grant_ready(instant - Duration::from_millis(1))
                                    .is_empty());
                                assert_eq!(
                                    jobs(&s.grant_ready(instant)),
                                    vec![id],
                                    "{capacity}/{deficit}/{quantum}/{mode:?}/{chat_only}"
                                );
                                if id == older && mode == Some(OutboundLaneMode::OrderedStart) {
                                    s.start(id, instant);
                                }
                                s.complete(id, OutboundCompletion::Success, instant, instant);
                            }
                            assert_eq!(s.snapshot().pending, 0);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn parked_rank_lifecycle_churn_preserves_age_and_exact_ticket() {
        // Mature original sequence survives same-slot ready replacements
        // and global sequence rebase. Hundreds of replacements cannot
        // leave stale parked rank or aging-event entries behind.
        let w = Duration::from_secs(10);
        let mut s = scheduler(
            OutboundLimits { global: vec![WindowLimit::new(2, w)], chat: vec![] },
            AgingPolicy { quantum: w, max_boost: 255 },
        );
        let t0 = base();
        let weighted = |weight, priority| OutboundMeta {
            weight: NonZeroU32::new(weight).unwrap(),
            ..meta(OutboundScope::Global, None, OutboundPriority::new(priority))
        };
        let fill = fifo(&mut s, weighted(2, 255), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![fill]);
        s.complete(fill, OutboundCompletion::Success, t0, t0);
        let at = t0 + Duration::from_secs(1);
        let owner = fifo(&mut s, weighted(1, 255), at);
        assert!(s.grant_ready(at).is_empty());
        let at = t0 + Duration::from_secs(2);
        let mut older = replace(&mut s, weighted(2, 254), 7, at).job;
        assert!(s.grant_ready(at).is_empty());
        let at = t0 + Duration::from_secs(3);
        let younger = fifo(&mut s, weighted(2, 255), at);
        assert!(s.grant_ready(at).is_empty());
        for _ in 0..1000 {
            let replaced = replace(&mut s, weighted(2, 254), 7, at);
            assert_eq!(replaced.superseded, Some(older));
            older = replaced.job;
            assert!(s.grant_ready(at).is_empty());
            assert_eq!(s.reservations[&WindowRef::Global].queue.len(), 2);
            assert_eq!(s.parked_aging.len(), 1);
            assert!(s.parked_aging.iter().any(|&(_, id)| id == older));
        }
        // Force the supported sequence rebase path with live parked keys.
        s.next_sequence = u64::MAX;
        let cancelled = fifo(&mut s, weighted(1, 253), at);
        assert!(s.grant_ready(at).is_empty());
        assert_eq!(s.parked_aging.len(), 2);
        s.cancel(cancelled, at);
        assert_eq!(s.parked_aging.len(), 1);
        assert_eq!(s.reservations[&WindowRef::Global].queue.len(), 2);
        assert_eq!(jobs(&s.grant_ready(t0 + w)), vec![owner]);
        s.complete(owner, OutboundCompletion::Success, t0 + w, t0 + w);
        assert_eq!(jobs(&s.grant_ready(t0 + w * 2)), vec![older]);
        assert!(s.parked_aging.is_empty());
        s.complete(older, OutboundCompletion::Success, t0 + w * 2, t0 + w * 2);
        assert_eq!(jobs(&s.grant_ready(t0 + w * 3)), vec![younger]);
        assert!(s.parked_aging.is_empty());
        assert_eq!(s.snapshot().pending, 0);
    }

    #[test]
    fn replacing_lane_head_preserves_current_rank_not_successor_rank() {
        // Old head ready (unexamined), parked or delayed; replacement
        // raises, lowers or preserves priority, ready or delayed. An
        // independent peer of priority 200 competes with the eligible
        // head, never with the priority of its successor. At the first
        // refill the earlier owner leaves exactly one credit.
        for old_state in 0..=2 {
            for priority in [64, 200, 254] {
                for delayed in [false, true] {
                    for successor_priority in [0, 255] {
                        for mode in [
                            OutboundLaneMode::Serial,
                            OutboundLaneMode::OrderedStart,
                            OutboundLaneMode::BoundedOrderedStart(
                                std::num::NonZeroUsize::new(2).unwrap(),
                            ),
                        ] {
                            for chat_only in [false, true] {
                                let w = Duration::from_secs(10);
                                let limit = WindowLimit::new(2, w);
                                let (limits, scope) = if chat_only {
                                    (
                                        OutboundLimits { global: vec![], chat: vec![limit] },
                                        OutboundScope::Chat(OutboundChatKey::id(1)),
                                    )
                                } else {
                                    (
                                        OutboundLimits { global: vec![limit], chat: vec![] },
                                        OutboundScope::Global,
                                    )
                                };
                                let mut s = scheduler(
                                    limits,
                                    AgingPolicy {
                                        quantum: Duration::from_secs(3600),
                                        max_boost: 255,
                                    },
                                );
                                let t0 = base();
                                let t = t0 + w;
                                let weighted = |weight, priority, lane| OutboundMeta {
                                    weight: NonZeroU32::new(weight).unwrap(),
                                    ..meta(scope.clone(), lane, OutboundPriority::new(priority))
                                };
                                let fill = fifo(&mut s, weighted(2, 255, None), t0);
                                assert_eq!(jobs(&s.grant_ready(t0)), vec![fill]);
                                s.complete(fill, OutboundCompletion::Success, t0, t0);
                                let at = t0 + Duration::from_secs(1);
                                let owner = fifo(&mut s, weighted(1, 255, None), at);
                                assert!(s.grant_ready(at).is_empty());
                                let at =
                                    if old_state == 0 { t } else { t0 + Duration::from_secs(2) };
                                let lane = Some(OutboundLaneKey(1));
                                let old = s
                                    .enqueue_with_lane_mode(
                                        weighted(1, 200, lane),
                                        mode,
                                        OutboundEnqueueMode::ReplacePending { user_key: 7 },
                                        usize::MAX,
                                        (old_state == 2).then_some(t + w * 3),
                                        at,
                                    )
                                    .unwrap()
                                    .job;
                                let successor = s
                                    .enqueue_with_lane_mode(
                                        weighted(1, successor_priority, lane),
                                        mode,
                                        OutboundEnqueueMode::Fifo,
                                        usize::MAX,
                                        None,
                                        at,
                                    )
                                    .unwrap()
                                    .job;
                                let peer = fifo(&mut s, weighted(1, 200, None), at);
                                if old_state != 0 {
                                    assert!(s.grant_ready(at).is_empty());
                                }
                                let changed = s
                                    .enqueue_with_lane_mode(
                                        weighted(1, priority, lane),
                                        mode,
                                        OutboundEnqueueMode::ReplacePending { user_key: 7 },
                                        usize::MAX,
                                        delayed.then_some(t + w),
                                        t,
                                    )
                                    .unwrap();
                                assert_eq!(changed.superseded, Some(old));
                                let replacement = changed.job;
                                let first =
                                    if !delayed && priority >= 200 { replacement } else { peer };
                                assert_eq!(
                                    jobs(&s.grant_ready(t)),
                                    vec![owner, first],
                                    "{old_state}/{priority}/{delayed}/{successor_priority}/{mode:?\
                                     }/{chat_only}"
                                );
                                for id in [owner, first] {
                                    if id == replacement && mode == OutboundLaneMode::OrderedStart {
                                        s.start(id, t);
                                    }
                                    s.complete(id, OutboundCompletion::Success, t, t);
                                }
                                assert!(s.grant_ready(t + w - Duration::from_millis(1)).is_empty());
                                let expected = if first == peer {
                                    vec![replacement, successor]
                                } else if successor_priority > 200 {
                                    vec![successor, peer]
                                } else {
                                    vec![peer, successor]
                                };
                                let mut actual = Vec::new();
                                for _ in 0..2 {
                                    for id in jobs(&s.grant_ready(t + w)) {
                                        if id != peer && mode == OutboundLaneMode::OrderedStart {
                                            s.start(id, t + w);
                                        }
                                        s.complete(id, OutboundCompletion::Success, t + w, t + w);
                                        actual.push(id);
                                    }
                                }
                                assert_eq!(actual, expected);
                                assert_eq!(s.snapshot().pending, 0);
                                assert!(s.grant_ready(t + w).is_empty());
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn cancelling_lane_head_rekeys_survivor_before_peer_arbitration() {
        // A ready/delayed/parked head is cancelled just before arbitration.
        // Its surviving eligible head must compete by its own rank.
        // Two independent peers also verify original FIFO for ties.
        for old_state in 0..=2 {
            for successor_priority in [64, 200, 254] {
                let w = Duration::from_secs(10);
                let mut s = scheduler(
                    OutboundLimits { global: vec![WindowLimit::new(2, w)], chat: vec![] },
                    AgingPolicy { quantum: Duration::from_secs(3600), max_boost: 255 },
                );
                let t0 = base();
                let t = t0 + w;
                let weighted = |weight, priority, lane| OutboundMeta {
                    weight: NonZeroU32::new(weight).unwrap(),
                    ..meta(OutboundScope::Global, lane, OutboundPriority::new(priority))
                };
                let fill = fifo(&mut s, weighted(2, 255, None), t0);
                assert_eq!(jobs(&s.grant_ready(t0)), vec![fill]);
                s.complete(fill, OutboundCompletion::Success, t0, t0);
                let at = t0 + Duration::from_secs(1);
                let owner = fifo(&mut s, weighted(1, 255, None), at);
                assert!(s.grant_ready(at).is_empty());
                let at = if old_state == 0 { t } else { t0 + Duration::from_secs(2) };
                let lane = Some(OutboundLaneKey(1));
                let old = s
                    .enqueue(
                        weighted(1, 0, lane),
                        OutboundEnqueueMode::Fifo,
                        usize::MAX,
                        (old_state == 2).then_some(t + w * 3),
                        at,
                    )
                    .unwrap()
                    .job;
                let survivor = fifo(&mut s, weighted(1, successor_priority, lane), at);
                let p1 = fifo(&mut s, weighted(1, 200, None), at);
                let p2 = fifo(&mut s, weighted(1, 200, None), at);
                if old_state != 0 {
                    assert!(s.grant_ready(at).is_empty());
                }
                s.cancel(old, t);
                let first = if successor_priority >= 200 { survivor } else { p1 };
                assert_eq!(jobs(&s.grant_ready(t)), vec![owner, first]);
                for id in [owner, first] {
                    s.complete(id, OutboundCompletion::Success, t, t);
                }
                let rest = if first == survivor { vec![p1, p2] } else { vec![p2, survivor] };
                assert_eq!(jobs(&s.grant_ready(t + w)), rest);
                assert_eq!(s.snapshot().pending, 0);
            }
        }
    }

    #[test]
    fn blocked_lane_head_replacement_rechecks_actual_head_rank() {
        // A blocked owner is replaced in its original slot. Its old
        // deadline and owner exemption do not confer the successor's rank.
        for priority in [64, 200, 254] {
            for delayed in [false, true] {
                let w = Duration::from_secs(10);
                let mut s = scheduler(
                    OutboundLimits { global: vec![WindowLimit::new(1, w)], chat: vec![] },
                    AgingPolicy { quantum: Duration::from_secs(3600), max_boost: 255 },
                );
                let t0 = base();
                let t = t0 + w;
                let weighted = |priority, lane| {
                    meta(OutboundScope::Global, lane, OutboundPriority::new(priority))
                };
                let fill = fifo(&mut s, weighted(255, None), t0);
                assert_eq!(jobs(&s.grant_ready(t0)), vec![fill]);
                s.complete(fill, OutboundCompletion::Success, t0, t0);
                let at = t0 + Duration::from_secs(1);
                let lane = Some(OutboundLaneKey(1));
                let old = replace(&mut s, weighted(200, lane), 7, at).job;
                assert!(s.grant_ready(at).is_empty());
                let successor = fifo(&mut s, weighted(0, lane), at);
                let peer = fifo(&mut s, weighted(200, None), at);
                assert!(s.grant_ready(at).is_empty());
                let changed = s
                    .enqueue(
                        weighted(priority, lane),
                        OutboundEnqueueMode::ReplacePending { user_key: 7 },
                        usize::MAX,
                        delayed.then_some(t + w),
                        t,
                    )
                    .unwrap();
                assert_eq!(changed.superseded, Some(old));
                let head = changed.job;
                let expected = if !delayed && priority >= 200 {
                    [head, peer, successor]
                } else {
                    [peer, head, successor]
                };
                for (i, id) in expected.into_iter().enumerate() {
                    let instant = t + w * (i as u32);
                    assert_eq!(jobs(&s.grant_ready(instant)), vec![id]);
                    s.complete(id, OutboundCompletion::Success, instant, instant);
                }
                assert_eq!(s.snapshot().pending, 0);
            }
        }
    }

    #[test]
    fn cancelling_new_delayed_lane_head_does_not_drop_the_old_peers_hold() {
        for reuse in [false, true] {
            let (mut s, at, prior, _) = lane_generation_hold(OutboundLaneMode::Serial, false);
            let lane = if reuse { prior } else { OutboundLaneKey(2) };
            let new = s
                .enqueue(
                    meta(OutboundScope::Global, Some(lane), OutboundPriority::HIGHEST),
                    OutboundEnqueueMode::Fifo,
                    usize::MAX,
                    Some(at + Duration::from_millis(500)),
                    at,
                )
                .unwrap()
                .job;
            s.cancel(new, at);
            let unrelated = fifo(&mut s, global(OutboundPriority::HIGHEST), at);
            assert!(!jobs(&s.grant_ready(at)).contains(&unrelated));
            assert_eq!(s.snapshot().pending, 3);
            // The held queue must advance at the next ordinary expiration.
            assert!(!s.grant_ready(at + Duration::from_secs(1)).is_empty());
        }
    }

    #[test]
    fn resetting_limits_releases_one_parked_ticket_without_duplicate_grants() {
        let t0 = base();
        let mut s = scheduler(limits(1), aging());
        let scope = OutboundScope::Chat(OutboundChatKey::id(1));
        let priority = OutboundPriority::NORMAL;
        let fill = fifo(&mut s, meta(scope.clone(), None, priority), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![fill]);
        let owner = fifo(&mut s, meta(scope.clone(), None, priority), t0);
        assert!(s.grant_ready(t0).is_empty());
        let lane = Some(OutboundLaneKey(1));
        let head = fifo(&mut s, meta(scope.clone(), lane, priority), t0);
        let successor = fifo(&mut s, meta(scope, lane, priority), t0);
        assert!(s.grant_ready(t0).is_empty());
        assert_eq!(s.jobs[&head].parked_in, Some(WindowRef::Global));

        s.set_limits(limits(3), t0).unwrap();
        assert_eq!(jobs(&s.grant_ready(t0)), vec![owner, head]);
        assert!(s.grant_ready(t0).is_empty());
        assert!(s.reservations.is_empty());
        let next = t0 + Duration::from_secs(1);
        s.complete(head, OutboundCompletion::Success, next, next);
        assert_eq!(jobs(&s.grant_ready(next)), vec![successor]);
        assert!(s.grant_ready(next).is_empty());
    }

    #[test]
    fn cancelled_parked_lane_head_releases_successor_in_other_scope() {
        let t0 = base();
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(2, Duration::from_secs(1))],
                chat: vec![WindowLimit::new(1, Duration::from_secs(10))],
            },
            aging(),
        );
        let chat1 = OutboundScope::Chat(OutboundChatKey::id(1));
        let chat2 = OutboundScope::Chat(OutboundChatKey::id(2));
        let priority = OutboundPriority::NORMAL;
        let lane = Some(OutboundLaneKey(17));
        let fill = fifo(&mut s, meta(chat1.clone(), None, priority), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![fill]);
        let _owner = fifo(&mut s, meta(chat1.clone(), None, priority), t0);
        assert!(s.grant_ready(t0).is_empty());
        assert!(s.reservations.contains_key(&WindowRef::Chat(OutboundChatKey::id(1))));
        assert!(!s.reservations.contains_key(&WindowRef::Global));
        let head = fifo(&mut s, meta(chat1, lane, priority), t0);
        assert!(s.grant_ready(t0).is_empty());
        let next = fifo(&mut s, meta(chat2, lane, priority), t0);
        assert!(s.grant_ready(t0).is_empty());
        s.cancel(head, t0);
        assert_eq!(
            jobs(&s.grant_ready(t0)),
            vec![next],
            "chat 2 has remaining capacity; chat 1's hold must not delay it"
        );
    }

    #[test]
    fn exact_reservation_tickets_survive_lane_churn() {
        // Exhaust all six-step traces from an already parked lane head.
        // Ticks, cancellation, competing enqueues and limit changes exercise
        // both the queue-to-job and the job-to-queue directions.
        const ALPHABET: usize = 6;
        const STEPS: u32 = 6;
        for mut trace in 0..ALPHABET.pow(STEPS) {
            let label = trace;
            let mut s = scheduler(limits(1), aging());
            let mut now = base();
            let priority = OutboundPriority::NORMAL;
            let chat = |id| OutboundScope::Chat(OutboundChatKey::id(id));
            let lane = Some(OutboundLaneKey(1));
            let filler = fifo(&mut s, meta(chat(1), None, priority), now);
            assert_eq!(jobs(&s.grant_ready(now)), vec![filler]);
            let owner = fifo(&mut s, meta(chat(1), None, priority), now);
            assert!(s.grant_ready(now).is_empty());
            let head = fifo(&mut s, meta(chat(1), lane, priority), now);
            assert!(s.grant_ready(now).is_empty());
            assert!(s.jobs[&head].parked_in.is_some());
            let mut waiting = vec![owner, head];
            let mut granted = std::collections::BTreeSet::from([filler]);
            for step in 0..STEPS {
                match trace % ALPHABET {
                    0 => waiting.push(fifo(&mut s, meta(chat(1), lane, priority), now)),
                    1 => waiting.push(fifo(&mut s, meta(chat(2), lane, priority), now)),
                    2 => waiting.push(fifo(
                        &mut s,
                        meta(chat(1), None, OutboundPriority::CRITICAL),
                        now,
                    )),
                    3 => {
                        if let Some(job) =
                            waiting.iter().copied().find(|job| s.jobs.contains_key(job))
                        {
                            s.cancel(job, now);
                        }
                    }
                    4 => now += Duration::from_secs(1),
                    _ => s.set_limits(limits(2), now).unwrap(),
                }
                trace /= ALPHABET;
                for grant in s.grant_ready(now) {
                    assert!(granted.insert(grant.job), "duplicate grant; {label}/{step}");
                    s.complete(grant.job, OutboundCompletion::Success, now, now);
                }

                let mut live_tickets = std::collections::HashMap::new();
                for (window, reservation) in &s.reservations {
                    for &id in &reservation.queue {
                        let Some(job) = s.jobs.get(&id) else { continue };
                        assert_eq!(job.parked_in.as_ref(), Some(window), "{label}/{step}/{id:?}");
                        assert!(live_tickets.insert(id, window).is_none(), "{label}/{step}/{id:?}");
                        if let Some(lane) = job.meta.lane {
                            let state = &s.lanes[&lane];
                            assert_eq!(
                                state
                                    .pending
                                    .iter()
                                    .find(|(_, id)| s.jobs.contains_key(id))
                                    .map(|&(_, id)| id),
                                Some(id),
                                "parked ticket must belong to the live lane head; {label}/{step}",
                            );
                        }
                    }
                }
                for (&id, job) in &s.jobs {
                    assert_eq!(
                        live_tickets.get(&id).copied(),
                        job.parked_in.as_ref(),
                        "{label}/{step}/{id:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn each_reservation_queues_one_ticket_per_lane_under_repeated_enqueue() {
        let mut s = scheduler(limits(1), aging());
        let t0 = base();
        let scope = OutboundScope::Chat(OutboundChatKey::id(1));
        let priority = OutboundPriority::NORMAL;
        let first = fifo(&mut s, meta(scope.clone(), None, priority), t0);
        assert_eq!(jobs(&s.grant_ready(t0)), vec![first]);
        let _owner = fifo(&mut s, meta(scope.clone(), None, priority), t0);
        assert!(s.grant_ready(t0).is_empty());
        let lane = Some(OutboundLaneKey(17));
        for _ in 0..256 {
            let _waiting = fifo(&mut s, meta(scope.clone(), lane, priority), t0);
            assert!(s.grant_ready(t0).is_empty());
        }
        let hold = &s.reservations[&WindowRef::Global];
        assert_eq!(hold.queue.len(), 1, "same parked lane must not consume 256 queue slots");
    }
}
