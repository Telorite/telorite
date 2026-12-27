#![cfg(feature = "drafter")]

use std::{
    convert::Infallible,
    future::pending,
    num::NonZeroU32,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
    time::Duration,
};

use telorite::drafter::{
    AccumulatorSource, DraftAccumulator, DraftConfig, DraftFinishError, DraftFlushError, DraftId,
    DraftPushError, Drafter, DrafterBackend, DrafterCapabilities, DrafterErrorDisposition,
    DrafterMode, DrafterOperation, DrafterOutboundLimiter, InProcessRateLimiter, PreviewAck,
    PreviewSource, ReplacePreview,
};
use teloxide_core::outbound::{
    OutboundClass, OutboundCompletion, OutboundMetadata, OutboundPriority, OutboundQueue,
    OutboundScope, OutboundSettings, OutboundSnapshot, WindowLimit,
};

#[derive(Clone, Copy)]
enum Failure {
    Apply,
    Snapshot,
    Reset,
}

struct Accumulator {
    failure: Failure,
    calls: Arc<[AtomicUsize; 3]>,
}

impl Accumulator {
    fn new(failure: Failure) -> Self {
        Self { failure, calls: Arc::new(std::array::from_fn(|_| AtomicUsize::new(0))) }
    }
}

impl DraftAccumulator for Accumulator {
    type Update = bool;
    type Preview = ();

    fn apply(&mut self, fail: bool) {
        self.calls[0].fetch_add(1, Ordering::SeqCst);
        if matches!(self.failure, Failure::Apply) && fail {
            panic!("synthetic apply panic");
        }
    }

    fn snapshot(&self) -> Option<()> {
        self.calls[1].fetch_add(1, Ordering::SeqCst);
        if matches!(self.failure, Failure::Snapshot) {
            panic!("synthetic snapshot panic");
        }
        Some(())
    }

    fn reset_segment(&mut self) {
        self.calls[2].fetch_add(1, Ordering::SeqCst);
        if matches!(self.failure, Failure::Reset) {
            panic!("synthetic reset panic");
        }
    }
}

#[test]
fn failed_accumulator_is_terminal_and_retains_last_successful_revision() {
    for (index, failure) in
        [Failure::Apply, Failure::Snapshot, Failure::Reset].into_iter().enumerate()
    {
        let accumulator = Accumulator::new(failure);
        let calls = Arc::clone(&accumulator.calls);
        let source = AccumulatorSource::new(accumulator);
        assert_eq!(source.apply(false).unwrap().get(), 1);
        match failure {
            Failure::Apply => assert_eq!(source.apply(true), Err(DraftPushError::Closed)),
            Failure::Snapshot => assert!(source.snapshot().is_none()),
            Failure::Reset => {
                source.begin_transition();
                source.reopen_segment();
            }
        }
        let prior = calls.each_ref().map(|n| n.load(Ordering::SeqCst));
        assert_eq!(prior[index], if index == 0 { 2 } else { 1 });
        assert!(!source.is_running());
        assert_eq!(source.current_revision().get(), 1);
        source.close();
        source.begin_transition();
        source.reopen_segment();
        assert_eq!(source.apply(false), Err(DraftPushError::Closed));
        assert!(source.snapshot().is_none());
        assert_eq!(source.current_revision().get(), 1);
        assert_eq!(prior, calls.each_ref().map(|n| n.load(Ordering::SeqCst)));
    }
}

struct PanickingClone(Arc<AtomicUsize>);
impl Clone for PanickingClone {
    fn clone(&self) -> Self {
        self.0.fetch_add(1, Ordering::SeqCst);
        panic!("synthetic preview clone panic");
    }
}

#[test]
fn failed_preview_clone_is_never_reinvoked_even_after_close_and_reopen() {
    let calls = Arc::new(AtomicUsize::new(0));
    let source = ReplacePreview::new();
    source.apply(PanickingClone(Arc::clone(&calls))).unwrap();
    assert!(source.snapshot().is_none());
    source.close();
    source.begin_transition();
    source.reopen_segment();
    assert_eq!(source.current_revision().get(), 1);
    assert_eq!(source.apply(PanickingClone(Arc::clone(&calls))), Err(DraftPushError::Closed));
    assert!(source.snapshot().is_none());
    assert_eq!(calls.load(Ordering::SeqCst), 1);
}

#[derive(Clone, Default)]
struct Counts {
    updates: Arc<AtomicUsize>,
    commits: Arc<AtomicUsize>,
    finishes: Arc<AtomicUsize>,
}

struct Backend {
    counts: Counts,
    block_update: bool,
    panic_update: bool,
}

impl Backend {
    fn new(counts: Counts) -> Self {
        Self { counts, block_update: false, panic_update: false }
    }
}

impl DrafterBackend for Backend {
    type Preview = ();
    type Final = ();
    type SegmentOutput = ();
    type Output = ();
    type Error = Infallible;

    fn capabilities(&self) -> DrafterCapabilities {
        DrafterCapabilities {
            mode: DrafterMode::NativeDraft,
            expires_without_refresh: false,
            supports_draft_thinking: false,
            supports_rich_preview: false,
        }
    }
    fn draft_id(&self) -> Option<DraftId> {
        DraftId::new(17)
    }
    async fn update(&mut self, _: ()) -> Result<PreviewAck, Infallible> {
        self.counts.updates.fetch_add(1, Ordering::SeqCst);
        if self.panic_update {
            panic!("synthetic backend unwind");
        }
        if self.block_update {
            pending::<()>().await;
        }
        Ok(PreviewAck)
    }
    async fn commit_segment(&mut self, _: &()) -> Result<(), Infallible> {
        self.counts.commits.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }
    async fn finish(&mut self, _: &()) -> Result<(), Infallible> {
        self.counts.finishes.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }
    async fn abort(&mut self) -> Result<(), Infallible> {
        Ok(())
    }
    fn classify_error(&self, _: DrafterOperation, error: &Infallible) -> DrafterErrorDisposition {
        match *error {}
    }
}

fn rate_limited_queue() -> OutboundQueue {
    let mut settings = OutboundSettings::default();
    settings.limits.global = vec![WindowLimit::new(1, Duration::from_secs(60))];
    OutboundQueue::new_spawn(settings).unwrap()
}
fn metadata() -> OutboundMetadata {
    OutboundMetadata {
        scope: OutboundScope::Global,
        class: OutboundClass::new(0),
        priority: OutboundPriority::NORMAL,
        weight: NonZeroU32::new(1).unwrap(),
    }
}
async fn wait_snapshot(queue: &OutboundQueue, condition: impl Fn(&OutboundSnapshot) -> bool) {
    for _ in 0..100 {
        let state = queue.handle().snapshot().await.unwrap();
        if condition(&state) {
            return;
        }
        tokio::task::yield_now().await;
    }
    panic!("outbound state did not settle: {:?}", queue.handle().snapshot().await);
}
async fn run_preview_clock() {
    tokio::task::yield_now().await;
    tokio::time::advance(Duration::from_millis(100)).await;
    tokio::task::yield_now().await;
}

#[tokio::test(start_paused = true)]
async fn apply_failure_cancels_pending_permit_and_closes_without_backend_call() {
    let queue = rate_limited_queue();
    let holder = queue.handle().acquire(metadata()).await.unwrap();
    let counts = Counts::default();
    let (drafter, sink) = Drafter::accumulating(
        Accumulator::new(Failure::Apply),
        Backend::new(counts.clone()),
        DrafterOutboundLimiter::new(queue.clone()),
        DraftConfig::default(),
    )
    .unwrap();
    assert!(drafter.generation().is_some());
    sink.push(false).unwrap();
    run_preview_clock().await;
    wait_snapshot(&queue, |s| s.pending == 1 && s.in_flight == 1).await;
    assert_eq!(sink.push(true), Err(DraftPushError::Closed));
    assert!(drafter.generation().is_none());
    wait_snapshot(&queue, |s| s.pending == 0 && s.in_flight == 1).await;
    assert!(matches!(drafter.flush().await, Err(DraftFlushError::WorkerStopped)));
    assert!(matches!(drafter.finish(()).await, Err(DraftFinishError::WorkerStoppedBeforeCommand)));
    assert_eq!(counts.updates.load(Ordering::SeqCst), 0);
    assert_eq!(counts.finishes.load(Ordering::SeqCst), 0);
    holder.complete(OutboundCompletion::Success);
    wait_snapshot(&queue, |s| s.in_flight == 0).await;
}

#[tokio::test(start_paused = true)]
async fn apply_failure_during_started_backend_releases_lane_but_retains_budget() {
    let queue = rate_limited_queue();
    let counts = Counts::default();
    let mut backend = Backend::new(counts.clone());
    backend.block_update = true;
    let (drafter, sink) = Drafter::accumulating(
        Accumulator::new(Failure::Apply),
        backend,
        DrafterOutboundLimiter::new(queue.clone()),
        DraftConfig::default(),
    )
    .unwrap();
    sink.push(false).unwrap();
    run_preview_clock().await;
    wait_snapshot(&queue, |s| s.in_flight == 1 && counts.updates.load(Ordering::SeqCst) == 1).await;
    assert_eq!(sink.push(true), Err(DraftPushError::Closed));
    wait_snapshot(&queue, |s| s.in_flight == 0 && s.pending == 0).await;
    assert!(drafter.generation().is_none());
    assert!(matches!(drafter.flush().await, Err(DraftFlushError::WorkerStopped)));
    // The attempted backend may have effected delivery; its reserved window
    // is not refunded and the worker cannot issue another request.
    let next = queue.handle().acquire(metadata());
    assert!(tokio::time::timeout(Duration::from_millis(10), next).await.is_err());
    wait_snapshot(&queue, |s| s.in_flight == 0 && s.pending == 0).await;
    assert_eq!(counts.updates.load(Ordering::SeqCst), 1);
    drop(drafter);
}

#[tokio::test(start_paused = true)]
async fn snapshot_failure_is_not_acknowledged_and_never_uses_granted_request() {
    let queue = rate_limited_queue();
    let counts = Counts::default();
    let (drafter, sink) = Drafter::accumulating(
        Accumulator::new(Failure::Snapshot),
        Backend::new(counts.clone()),
        DrafterOutboundLimiter::new(queue.clone()),
        DraftConfig::default(),
    )
    .unwrap();
    sink.push(false).unwrap();
    assert!(matches!(drafter.flush().await, Err(DraftFlushError::WorkerStopped)));
    assert_eq!(sink.push(false), Err(DraftPushError::Closed));
    assert!(drafter.generation().is_none());
    assert_eq!(counts.updates.load(Ordering::SeqCst), 0);
    // No backend request started, so the existing NoRequest path refunds.
    let permit =
        tokio::time::timeout(Duration::from_millis(10), queue.handle().acquire(metadata()))
            .await
            .unwrap()
            .unwrap();
    permit.complete(OutboundCompletion::NoRequest);
}

#[tokio::test(start_paused = true)]
async fn acknowledged_commit_with_failed_reset_stops_without_duplicate_effect() {
    let counts = Counts::default();
    let (mut drafter, sink) = Drafter::accumulating(
        Accumulator::new(Failure::Reset),
        Backend::new(counts.clone()),
        InProcessRateLimiter::default(),
        DraftConfig::default(),
    )
    .unwrap();
    sink.push(false).unwrap();
    assert!(drafter.commit_segment(()).await.is_ok());
    assert!(drafter.generation().is_none());
    assert_eq!(sink.push(false), Err(DraftPushError::Closed));
    assert!(matches!(drafter.flush().await, Err(DraftFlushError::WorkerStopped)));
    assert!(matches!(drafter.finish(()).await, Err(DraftFinishError::WorkerStoppedBeforeCommand)));
    assert_eq!(counts.commits.load(Ordering::SeqCst), 1);
    assert_eq!(counts.finishes.load(Ordering::SeqCst), 0);
}

#[tokio::test(start_paused = true)]
async fn backend_unwind_closes_source_and_clears_generation() {
    let counts = Counts::default();
    let mut backend = Backend::new(counts.clone());
    backend.panic_update = true;
    let (drafter, sink) = Drafter::accumulating(
        Accumulator::new(Failure::Apply),
        backend,
        InProcessRateLimiter::default(),
        DraftConfig::default(),
    )
    .unwrap();
    sink.push(false).unwrap();
    assert!(matches!(drafter.flush().await, Err(DraftFlushError::WorkerStopped)));
    assert_eq!(sink.push(false), Err(DraftPushError::Closed));
    assert!(drafter.generation().is_none());
    assert_eq!(counts.updates.load(Ordering::SeqCst), 1);
    drop(drafter);
}

#[test]
fn panicking_custom_panic_payload_is_disposed_without_second_unwind() {
    struct Payload;
    impl Drop for Payload {
        fn drop(&mut self) {
            panic!("synthetic panic payload destructor");
        }
    }
    struct PayloadAccumulator;
    impl DraftAccumulator for PayloadAccumulator {
        type Update = ();
        type Preview = ();
        fn apply(&mut self, _: ()) {
            std::panic::panic_any(Payload);
        }
        fn snapshot(&self) -> Option<()> {
            Some(())
        }
        fn reset_segment(&mut self) {}
    }
    let source = AccumulatorSource::new(PayloadAccumulator);
    assert_eq!(source.apply(()), Err(DraftPushError::Closed));
    assert_eq!(source.current_revision().get(), 0);
    source.close();
    source.reopen_segment();
    assert!(source.snapshot().is_none());
}

#[test]
fn worker_never_polled_is_closed_when_runtime_drops() {
    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    let (drafter, sink) = {
        let _entered = runtime.enter();
        Drafter::accumulating(
            Accumulator::new(Failure::Apply),
            Backend::new(Counts::default()),
            InProcessRateLimiter::default(),
            DraftConfig::default(),
        )
        .unwrap()
    };
    assert!(drafter.generation().is_some());
    drop(runtime);
    assert!(drafter.generation().is_none());
    assert_eq!(sink.push(false), Err(DraftPushError::Closed));
    drop(drafter);
}
