use super::*;

#[derive(Clone, Copy, PartialEq)]
enum Scenario {
    Pool,
    BeforeSend,
    LateAck,
    Begin,
    Normal,
    Lost,
    Unknown,
    WriteError,
    FailAck,
    RetryAck,
    RenewAck,
    DelayedRenewAck,
    DelayedBeginWallRollback,
    WrongClaimOwner,
    WrongRenewalOwner,
    WrongRenewalToken,
    ShortRenewalExpiryAck,
    SlowRenewReturn,
    AckLag(u64),
    NoReply,
    HungBeginAndRenew,
    HungTerminalAndRenew,
    // Synthetic response from a renewal after a terminal future started.
    // The renewal never writes or replaces the actual lease in this case.
    TerminalRenewalFailure { invalid_ack: bool },
}

// Test-only journal: gate decisions are observations, not oracle inputs.
#[derive(Clone, Copy, Debug)]
enum PollContractEvent {
    ClaimRequest,
    Created(OutboxLease),
    RenewalRequest(OutboxLease, SystemTime),
    RenewalCommitted(OutboxLease),
    RenewalReply(OutboxLease),
    RenewalRejected,
    WakeDemand,
    GateDecision {
        allowed: bool,
    },
    Checkpoint {
        label: &'static str,
        gate_attempted: bool,
        polled: bool,
        dropped: bool,
        allowed: bool,
        ready_polled: bool,
        committed: bool,
        replied: bool,
        rejected: bool,
    },
    PollEntry {
        ready: bool,
    },
    Dropped,
}

#[derive(Clone, Copy, Debug)]
struct PollContractObservation {
    at: tokio::time::Instant,
    wall: SystemTime,
    event: PollContractEvent,
}

type PollContractJournal = Arc<Mutex<Vec<PollContractObservation>>>;

fn record_poll_contract(journal: &PollContractJournal, event: PollContractEvent) {
    journal.lock().unwrap().push(PollContractObservation {
        at: tokio::time::Instant::now(),
        wall: outbox_wall_now(),
        event,
    });
}

struct TestStore {
    inner: InMemoryOutboxStore,
    one_connection: tokio::sync::Mutex<()>,
    fault: Scenario,
    renew_committed: tokio::sync::Notify,
    terminal_committed: tokio::sync::Notify,
    cancelled_renewals: std::sync::atomic::AtomicUsize,
    terminal_calls: std::sync::atomic::AtomicUsize,
    renew_calls: Arc<std::sync::atomic::AtomicUsize>,
    release_renew_ack: tokio::sync::Notify,
    poll_contract: Option<PollContractJournal>,
}

impl TestStore {
    fn new(inner: InMemoryOutboxStore, fault: Scenario) -> Self {
        Self {
            inner,
            one_connection: tokio::sync::Mutex::new(()),
            fault,
            renew_committed: tokio::sync::Notify::new(),
            terminal_committed: tokio::sync::Notify::new(),
            cancelled_renewals: std::sync::atomic::AtomicUsize::new(0),
            terminal_calls: std::sync::atomic::AtomicUsize::new(0),
            renew_calls: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
            release_renew_ack: tokio::sync::Notify::new(),
            poll_contract: None,
        }
    }

    fn with_poll_contract(mut self, journal: PollContractJournal) -> Self {
        self.poll_contract = Some(journal);
        self
    }

    fn record_poll_contract(&self, event: PollContractEvent) {
        if let Some(journal) = &self.poll_contract {
            record_poll_contract(journal, event);
        }
    }
}

struct DroppedRenewal<'a>(&'a std::sync::atomic::AtomicUsize);

impl Drop for DroppedRenewal<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }
}

impl OutboxStore for TestStore {
    type Error = InMemoryOutboxError;

    fn enqueue(
        &self,
        r: NewOutboxRequest,
    ) -> BoxFuture<'_, Result<OutboxEnqueueResult, Self::Error>> {
        self.inner.enqueue(r)
    }

    fn claim_due(
        &self,
        w: OutboxWorkerId,
        now: SystemTime,
        d: Duration,
        n: NonZeroUsize,
    ) -> BoxFuture<'_, Result<Vec<ClaimedOutboxRequest>, Self::Error>> {
        self.record_poll_contract(PollContractEvent::ClaimRequest);
        if self.fault == Scenario::WrongClaimOwner {
            return Box::pin(async move {
                let mut claimed = self.inner.claim_due(w, now, d, n).await?;
                for record in &mut claimed {
                    record.lease.worker = OutboxWorkerId::new(9);
                }
                Ok(claimed)
            });
        }
        self.inner.claim_due(w, now, d, n)
    }

    fn renew_lease(
        &self,
        id: OutboxId,
        l: OutboxLease,
        until: SystemTime,
    ) -> BoxFuture<'_, Result<OutboxLease, Self::Error>> {
        Box::pin(async move {
            self.record_poll_contract(PollContractEvent::RenewalRequest(l, until));
            let _connection = self.one_connection.lock().await;
            if let Scenario::TerminalRenewalFailure { invalid_ack } = self.fault {
                self.renew_calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                if invalid_ack {
                    // Same fence, but not a live acknowledged expiry.
                    let invalid = OutboxLease { until: outbox_wall_now(), ..l };
                    self.record_poll_contract(PollContractEvent::RenewalReply(invalid));
                    return Ok(invalid);
                }
                self.record_poll_contract(PollContractEvent::RenewalRejected);
                return Err(InMemoryOutboxError::LeaseMismatch { id });
            }
            if matches!(self.fault, Scenario::Lost | Scenario::Unknown | Scenario::WriteError) {
                self.record_poll_contract(PollContractEvent::RenewalRejected);
                return Err(InMemoryOutboxError::LeaseMismatch { id });
            }
            if self.fault == Scenario::ShortRenewalExpiryAck {
                self.renew_calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                // Malformed same-fence reply, not a change to the stored lease.
                // Still live, yet shorter than its last acknowledged expiry.
                let shortened = OutboxLease { until: l.until - Duration::from_secs(1), ..l };
                assert!(shortened.until > outbox_wall_now());
                self.record_poll_contract(PollContractEvent::RenewalReply(shortened));
                return Ok(shortened);
            }
            if matches!(self.fault, Scenario::WrongRenewalOwner | Scenario::WrongRenewalToken) {
                self.renew_calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                let mut renewed = self.inner.renew_lease(id, l, until).await?;
                self.record_poll_contract(PollContractEvent::RenewalCommitted(renewed));
                if self.fault == Scenario::WrongRenewalOwner {
                    renewed.worker = OutboxWorkerId::new(9);
                } else {
                    renewed.token += 1;
                }
                self.record_poll_contract(PollContractEvent::RenewalReply(renewed));
                return Ok(renewed);
            }
            let renewed = match self.inner.renew_lease(id, l, until).await {
                Ok(renewed) => renewed,
                Err(error) => {
                    self.record_poll_contract(PollContractEvent::RenewalRejected);
                    return Err(error);
                }
            };
            self.record_poll_contract(PollContractEvent::RenewalCommitted(renewed));
            if self.fault == Scenario::RenewAck {
                assert!(renewed.until > l.until);
                assert_eq!((renewed.worker, renewed.token), (l.worker, l.token));
                // The store has already committed the renewal; the reply
                // never arrives. Cancellation cannot undo the mutation.
                let _guard = DroppedRenewal(&self.cancelled_renewals);
                self.renew_committed.notify_one();
                std::future::pending::<()>().await;
            }
            if matches!(self.fault, Scenario::DelayedRenewAck | Scenario::DelayedBeginWallRollback)
            {
                let call = self.renew_calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                if call == 0 {
                    // Renewal commits while begin is in flight, then the
                    // operation wins the race and drops its pending reply.
                    std::future::pending::<()>().await;
                } else if call == 1 {
                    // The explicit renewal before executor admission
                    // commits, but its successful reply is independently delayed.
                    self.renew_committed.notify_one();
                    self.release_renew_ack.notified().await;
                }
            }
            if let Scenario::AckLag(lag) = self.fault {
                tokio::time::sleep(Duration::from_secs(lag)).await;
            }
            if matches!(
                self.fault,
                Scenario::NoReply | Scenario::HungBeginAndRenew | Scenario::HungTerminalAndRenew
            ) {
                std::future::pending::<()>().await;
            }
            if self.fault == Scenario::SlowRenewReturn {
                tokio::time::sleep(Duration::from_secs(40)).await;
            }
            self.record_poll_contract(PollContractEvent::RenewalReply(renewed));
            Ok(renewed)
        })
    }

    fn begin_attempt(
        &self,
        id: OutboxId,
        l: OutboxLease,
    ) -> BoxFuture<'_, Result<OutboxAttemptStart, Self::Error>> {
        if matches!(self.fault, Scenario::SlowRenewReturn | Scenario::NoReply) {
            return Box::pin(async move {
                let started = self.inner.begin_attempt(id, l).await?;
                tokio::time::sleep(Duration::from_secs(31)).await;
                Ok(started)
            });
        }
        if matches!(self.fault, Scenario::Lost | Scenario::HungBeginAndRenew) {
            return Box::pin(std::future::pending());
        }
        if self.fault == Scenario::Begin {
            return Box::pin(async move { Err(InMemoryOutboxError::LeaseMismatch { id }) });
        }
        if matches!(self.fault, Scenario::DelayedRenewAck | Scenario::DelayedBeginWallRollback) {
            return Box::pin(async move {
                let decision = self.inner.begin_attempt(id, l).await?;
                // This reply outlives the original lease snapshot. The
                // store still accepts the first renewal at t=10.
                tokio::time::sleep(Duration::from_secs(31)).await;
                if self.fault == Scenario::DelayedBeginWallRollback {
                    // The initial snapshot now appears wall-live despite
                    // the elapsed duration. Revalidate under the same token.
                    PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                        clock.set(Some((
                            l.until - Duration::from_secs(1),
                            tokio::time::Instant::now(),
                        )));
                    });
                }
                Ok(decision)
            });
        }
        if self.fault == Scenario::BeforeSend {
            return Box::pin(async move {
                let _connection = self.one_connection.lock().await;
                let decision = self.inner.begin_attempt(id, l).await?;
                tokio::time::sleep(Duration::from_secs(20)).await;
                Ok(decision)
            });
        }
        self.inner.begin_attempt(id, l)
    }

    fn complete(
        &self,
        id: OutboxId,
        l: OutboxLease,
        now: SystemTime,
    ) -> BoxFuture<'_, Result<(), Self::Error>> {
        self.terminal_calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        Box::pin(async move {
            match self.fault {
                Scenario::Unknown | Scenario::HungTerminalAndRenew => std::future::pending().await,
                Scenario::WriteError => {
                    tokio::time::sleep(Duration::from_secs(20)).await;
                    Err(InMemoryOutboxError::InjectedFailure)
                }
                Scenario::Pool => {
                    let _connection = self.one_connection.lock().await;
                    tokio::time::sleep(Duration::from_secs(20)).await;
                    self.inner.complete(id, l, now).await
                }
                Scenario::LateAck => {
                    self.inner.complete(id, l, now).await?;
                    self.terminal_committed.notify_one();
                    tokio::time::sleep(Duration::from_secs(20)).await;
                    Ok(())
                }
                Scenario::RenewAck => {
                    self.renew_committed.notified().await;
                    // The lease snapshot is old, but the token is unchanged.
                    self.inner.complete(id, l, now).await
                }
                _ => self.inner.complete(id, l, now).await,
            }
        })
    }

    fn reschedule(
        &self,
        id: OutboxId,
        l: OutboxLease,
        r: OutboxRetry,
    ) -> BoxFuture<'_, Result<(), Self::Error>> {
        Box::pin(async move {
            self.inner.reschedule(id, l, r).await?;
            if self.fault == Scenario::RetryAck {
                tokio::time::sleep(Duration::from_secs(20)).await;
            }
            Ok(())
        })
    }

    fn fail(
        &self,
        id: OutboxId,
        l: OutboxLease,
        f: OutboxFailure,
    ) -> BoxFuture<'_, Result<(), Self::Error>> {
        Box::pin(async move {
            self.inner.fail(id, l, f).await?;
            if self.fault == Scenario::FailAck {
                tokio::time::sleep(Duration::from_secs(20)).await;
            }
            Ok(())
        })
    }
}

async fn check_transition(fault: Scenario) {
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) = inner
        .enqueue(if fault == Scenario::BeforeSend {
            request("probe").with_max_attempts(NonZeroU32::new(1).unwrap())
        } else {
            request("probe")
        })
        .await
        .unwrap()
    else {
        unreachable!()
    };
    let store = TestStore::new(inner.clone(), fault);
    let started = Arc::new(Mutex::new(Vec::new()));
    let (execution, status) = match fault {
        Scenario::FailAck => (
            Err(OutboxExecutionError::Permanent),
            OutboxStatus::Failed(OutboxFailureKind::Permanent),
        ),
        Scenario::RetryAck => (Err(OutboxExecutionError::Transient), OutboxStatus::Pending),
        _ => (Ok(()), OutboxStatus::Completed),
    };
    let executor = RecordingExecutor {
        started: started.clone(),
        result: Mutex::new(VecDeque::from([execution])),
    };
    // Tokio time drives the 10s heartbeat and 20s store delay. The in-memory
    // store checks wall time, so use an explicit future timestamp for reclaim.
    let settings =
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() };
    let queue = limited_queue();
    let worker = OutboundOutbox::new(store, executor, queue.clone(), settings);
    let result = tokio::time::timeout(Duration::from_secs(85), worker.run_once()).await;
    let snap = inner.get(id).unwrap().unwrap();
    if matches!(fault, Scenario::Begin | Scenario::Lost) {
        assert!(matches!(result, Ok(Err(OutboxWorkerError::Store(_)))));
        assert_eq!(snap.attempt, 0);
        assert!(started.lock().unwrap().is_empty());
        let start = tokio::time::Instant::now();
        let _permit = queue.handle().acquire(metadata()).await.unwrap();
        assert!(
            start.elapsed() < Duration::from_secs(1),
            "no executor call, next permit waited {:?}",
            start.elapsed()
        );
        return;
    }
    assert_eq!(snap.attempt, 1);
    if fault == Scenario::WriteError {
        assert!(matches!(
            result,
            Ok(Err(OutboxWorkerError::Store(InMemoryOutboxError::InjectedFailure)))
        ));
        return;
    }
    if fault == Scenario::Unknown {
        assert_eq!(*started.lock().unwrap(), vec![id]);
        assert!(matches!(
            result,
            Ok(Err(OutboxWorkerError::Store(InMemoryOutboxError::LeaseMismatch { .. })))
        ));
        return;
    }
    assert_eq!(*started.lock().unwrap(), vec![id]);
    assert_eq!(snap.status, status);
    let reclaimed = inner
        .claim_due(
            OutboxWorkerId::new(2),
            SystemTime::now() + Duration::from_secs(100),
            Duration::from_secs(30),
            NonZeroUsize::new(1).unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(reclaimed.len(), usize::from(fault == Scenario::RetryAck));
    assert!(
        matches!(result, Ok(Ok(1))),
        "committed status {:?}, worker returned {result:?}",
        snap.status
    );
}

// The terminal observation policy is independent of which terminal
// mutation was already issued. Each row has one synthetic claim,
// one begin and one terminal future, and a bounded local clock.
#[tokio::test(start_paused = true)]
async fn terminal_observation_preserves_definite_reply_after_either_renewal_error() {
    #[derive(Clone, Copy, Debug)]
    enum Kind {
        Complete,
        Fail,
        Reschedule,
    }
    #[derive(Clone, Copy, Debug)]
    enum Reply {
        BeforeCutoff,
        AtCutoff,
        AfterCutoff,
        Rejected,
        Missing,
    }
    let _clock = PausedOutboxWallClock::start();
    let mut failures = Vec::new();
    for invalid_ack in [false, true] {
        for kind in [Kind::Complete, Kind::Fail, Kind::Reschedule] {
            for reply in [
                Reply::BeforeCutoff,
                Reply::AtCutoff,
                Reply::AfterCutoff,
                Reply::Rejected,
                Reply::Missing,
            ] {
                let inner = InMemoryOutboxStore::new();
                let OutboxEnqueueResult::Inserted(id) =
                    inner.enqueue(request("terminal-observation")).await.unwrap()
                else {
                    unreachable!()
                };
                let started_at = tokio::time::Instant::now();
                let now = outbox_wall_now();
                let lease_for = Duration::from_secs(30);
                let lease = inner
                    .claim_due(
                        OutboxWorkerId::new(1),
                        now,
                        lease_for,
                        NonZeroUsize::new(1).unwrap(),
                    )
                    .await
                    .unwrap()
                    .pop()
                    .unwrap()
                    .lease;
                assert_eq!(
                    inner.begin_attempt(id, lease).await.unwrap(),
                    OutboxAttemptStart::Started { attempt: 1 }
                );
                let store = Arc::new(TestStore::new(
                    inner.clone(),
                    Scenario::TerminalRenewalFailure { invalid_ack },
                ));
                let mut heartbeat =
                    LeaseHeartbeat::new(store.clone(), id, lease, lease_for, started_at).unwrap();
                // Construct this one terminal write under the original
                // fence. Its reply is delayed independently of the write.
                let operation = match kind {
                    Kind::Complete => inner.complete(id, lease, now),
                    Kind::Fail => {
                        inner.fail(id, lease, OutboxFailure::new(OutboxFailureKind::Permanent))
                    }
                    Kind::Reschedule => inner.reschedule(
                        id,
                        lease,
                        OutboxRetry {
                            available_at: now + Duration::from_secs(60),
                            failure: OutboxFailure::new(OutboxFailureKind::Transient),
                        },
                    ),
                };
                let starts = AtomicUsize::new(0);
                let commits = AtomicUsize::new(0);
                let replies = AtomicUsize::new(0);
                let mutation = async {
                    starts.fetch_add(1, Ordering::SeqCst);
                    if matches!(reply, Reply::Rejected) {
                        tokio::time::sleep(Duration::from_secs(20)).await;
                        replies.fetch_add(1, Ordering::SeqCst);
                        return Err(InMemoryOutboxError::InjectedFailure);
                    }
                    operation.await?;
                    commits.fetch_add(1, Ordering::SeqCst);
                    let delay = match reply {
                        Reply::BeforeCutoff => 20,
                        Reply::AtCutoff => 30,
                        Reply::AfterCutoff => 31,
                        Reply::Missing => std::future::pending::<u64>().await,
                        Reply::Rejected => unreachable!(),
                    };
                    tokio::time::sleep(Duration::from_secs(delay)).await;
                    replies.fetch_add(1, Ordering::SeqCst);
                    Ok(())
                };
                let result =
                    tokio::time::timeout(Duration::from_secs(40), heartbeat.finish(mutation)).await;
                let snap = inner.get(id).unwrap().unwrap();
                let expected_status = if matches!(reply, Reply::Rejected) {
                    OutboxStatus::Claimed
                } else {
                    match kind {
                        Kind::Complete => OutboxStatus::Completed,
                        Kind::Fail => OutboxStatus::Failed(OutboxFailureKind::Permanent),
                        Kind::Reschedule => OutboxStatus::Pending,
                    }
                };
                let expected_reply =
                    matches!(reply, Reply::BeforeCutoff | Reply::AtCutoff | Reply::Rejected);
                let correct_result = match (reply, result) {
                    (Reply::BeforeCutoff | Reply::AtCutoff, Ok(Ok(()))) => true,
                    (
                        Reply::Rejected,
                        Ok(Err(OutboxWorkerError::Store(InMemoryOutboxError::InjectedFailure))),
                    ) => true,
                    (
                        Reply::AfterCutoff | Reply::Missing,
                        Ok(Err(OutboxWorkerError::InvalidLeaseDuration)),
                    ) if invalid_ack => true,
                    (
                        Reply::AfterCutoff | Reply::Missing,
                        Ok(Err(OutboxWorkerError::Store(InMemoryOutboxError::LeaseMismatch {
                            id: actual,
                        }))),
                    ) if !invalid_ack => actual == id,
                    _ => false,
                };
                let expected_elapsed =
                    if matches!(reply, Reply::BeforeCutoff | Reply::Rejected) { 20 } else { 30 };
                // A definite reply already ready at the cutoff is observed:
                // Tokio's timeout polls the original future first. This
                // cannot authorize new execution or adopt a renewal.
                let correct_state = snap.status == expected_status
                    && snap.attempt == 1
                    && snap.claim_count == 1
                    && heartbeat.lease() == lease
                    && store.renew_calls.load(Ordering::SeqCst) == 1
                    && starts.load(Ordering::SeqCst) == 1
                    && commits.load(Ordering::SeqCst)
                        == usize::from(!matches!(reply, Reply::Rejected))
                    && replies.load(Ordering::SeqCst) == usize::from(expected_reply)
                    && started_at.elapsed() == Duration::from_secs(expected_elapsed);
                if !correct_result || !correct_state {
                    failures.push((invalid_ack, kind, reply, correct_result, correct_state));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} incorrect terminal observations: {:?}",
        failures.len(),
        failures
    );
}

// Unlike a sleep-racing-timeout fixture, this test owns the only
// polling handle and withholds it while advancing past either boundary.
// The terminal store operation is issued once, with its reply availability
// independently controlled by a local channel.
#[tokio::test(start_paused = true)]
async fn terminal_observation_checks_actual_poll_time_when_reply_and_timer_are_ready() {
    let _clock = PausedOutboxWallClock::start();
    let mut failures = Vec::new();
    for invalid_ack in [false, true] {
        for rejected in [false, true] {
            for observed_at in [29, 30, 31] {
                let inner = InMemoryOutboxStore::new();
                let OutboxEnqueueResult::Inserted(id) =
                    inner.enqueue(request("terminal-observation-cut")).await.unwrap()
                else {
                    unreachable!()
                };
                let started_at = tokio::time::Instant::now();
                let now = outbox_wall_now();
                let lease_for = Duration::from_secs(30);
                let lease = inner
                    .claim_due(
                        OutboxWorkerId::new(1),
                        now,
                        lease_for,
                        NonZeroUsize::new(1).unwrap(),
                    )
                    .await
                    .unwrap()
                    .pop()
                    .unwrap()
                    .lease;
                assert_eq!(
                    inner.begin_attempt(id, lease).await.unwrap(),
                    OutboxAttemptStart::Started { attempt: 1 }
                );
                let store = Arc::new(TestStore::new(
                    inner.clone(),
                    Scenario::TerminalRenewalFailure { invalid_ack },
                ));
                let mut heartbeat =
                    LeaseHeartbeat::new(store.clone(), id, lease, lease_for, started_at).unwrap();
                if rejected {
                    inner.fail_next_complete().unwrap();
                }
                let operation = inner.complete(id, lease, now);
                let (release, received) = tokio::sync::oneshot::channel::<()>();
                let starts = AtomicUsize::new(0);
                let commits = AtomicUsize::new(0);
                let settled_errors = AtomicUsize::new(0);
                let replies = AtomicUsize::new(0);
                let polls = AtomicUsize::new(0);
                let mutation = async {
                    starts.fetch_add(1, Ordering::SeqCst);
                    let result = operation.await;
                    if result.is_ok() {
                        commits.fetch_add(1, Ordering::SeqCst);
                    } else {
                        settled_errors.fetch_add(1, Ordering::SeqCst);
                    }
                    received.await.expect("controlled reply release");
                    replies.fetch_add(1, Ordering::SeqCst);
                    result
                };
                tokio::pin!(mutation);
                let observed = std::future::poll_fn(|cx| {
                    polls.fetch_add(1, Ordering::SeqCst);
                    mutation.as_mut().poll(cx)
                });
                let mut finish = Box::pin(heartbeat.finish(observed));
                assert!(futures::poll!(finish.as_mut()).is_pending());
                assert_eq!(starts.load(Ordering::SeqCst), 1);
                assert_eq!(commits.load(Ordering::SeqCst), usize::from(!rejected));
                assert_eq!(settled_errors.load(Ordering::SeqCst), usize::from(rejected));

                // Explicitly observe renewal failure at t=10 and park the
                // already-started terminal future in its observation window.
                tokio::time::advance(Duration::from_secs(10)).await;
                assert!(futures::poll!(finish.as_mut()).is_pending());
                assert_eq!(store.renew_calls.load(Ordering::SeqCst), 1);
                assert_eq!(replies.load(Ordering::SeqCst), 0);
                let polls_before = polls.load(Ordering::SeqCst);

                // Do not spawn or poll finish during this advance. At 30
                // and 31 the timer and independently released reply can
                // both be ready for the very first subsequent poll.
                tokio::time::advance(Duration::from_secs(observed_at - 10)).await;
                assert_eq!(started_at.elapsed(), Duration::from_secs(observed_at));
                assert_eq!(polls.load(Ordering::SeqCst), polls_before);
                release.send(()).unwrap();
                let outcome = match futures::poll!(finish.as_mut()) {
                    std::task::Poll::Ready(result) => Some(result),
                    std::task::Poll::Pending => None,
                };
                drop(finish);

                let permitted = observed_at <= 30;
                let correct_result = match (permitted, rejected, invalid_ack, outcome) {
                    (true, false, _, Some(Ok(()))) => true,
                    (
                        true,
                        true,
                        _,
                        Some(Err(OutboxWorkerError::Store(InMemoryOutboxError::InjectedFailure))),
                    ) => true,
                    (false, _, true, Some(Err(OutboxWorkerError::InvalidLeaseDuration))) => true,
                    (
                        false,
                        _,
                        false,
                        Some(Err(OutboxWorkerError::Store(InMemoryOutboxError::LeaseMismatch {
                            id: actual,
                        }))),
                    ) => actual == id,
                    _ => false,
                };
                let snap = inner.get(id).unwrap().unwrap();
                let expected_status =
                    if rejected { OutboxStatus::Claimed } else { OutboxStatus::Completed };
                // Result error does not undo a committed write. No
                // additional write, renewal, or invalid lease adoption.
                let correct_state = snap.status == expected_status
                    && snap.claim_count == 1
                    && snap.attempt == 1
                    && heartbeat.lease() == lease
                    && store.renew_calls.load(Ordering::SeqCst) == 1
                    && starts.load(Ordering::SeqCst) == 1
                    && commits.load(Ordering::SeqCst) == usize::from(!rejected)
                    && settled_errors.load(Ordering::SeqCst) == usize::from(rejected)
                    && replies.load(Ordering::SeqCst) == usize::from(permitted)
                    && polls.load(Ordering::SeqCst) == polls_before + usize::from(permitted)
                    && started_at.elapsed() == Duration::from_secs(observed_at);
                if !correct_result || !correct_state {
                    failures.push((
                        invalid_ack,
                        rejected,
                        observed_at,
                        correct_result,
                        correct_state,
                    ));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{} incorrect observation cuts: {:?}", failures.len(), failures);
}

// The renewal's connection is held while the original terminal write is
// already settled but its reply is Pending. The first poll of that reply
// after renewal rejection is separately controlled; no runtime task can
// poll either future in between the explicit clock cuts.
#[expect(clippy::print_stdout, reason = "CI captures completed lease horizon class assertions")]
#[tokio::test(start_paused = true)]
async fn independent_terminal_observation_uses_original_acknowledged_horizon() {
    let _clock = PausedOutboxWallClock::start();
    let mut failures = Vec::new();
    for (sample_gap, early_wall, cutoff) in [(0, 0, 30), (3, 0, 30), (0, 3, 27)] {
        for failed_at in [cutoff - 1, cutoff, cutoff + 1] {
            for observed_at in [cutoff - 1, cutoff, cutoff + 1] {
                if observed_at < failed_at {
                    // A ready reply before rejection wins the biased drive
                    // poll, not its post-rejection observation path.
                    continue;
                }
                for invalid_ack in [false, true] {
                    for rejected in [false, true] {
                        let inner = InMemoryOutboxStore::new();
                        let OutboxEnqueueResult::Inserted(id) =
                            inner.enqueue(request("original-observation-horizon")).await.unwrap()
                        else {
                            unreachable!()
                        };
                        let started_at = tokio::time::Instant::now();
                        tokio::time::advance(Duration::from_secs(sample_gap)).await;
                        let wall = outbox_wall_now();
                        let lease_for = Duration::from_secs(30);
                        let lease = inner
                            .claim_due(
                                OutboxWorkerId::new(1),
                                wall,
                                lease_for,
                                NonZeroUsize::new(1).unwrap(),
                            )
                            .await
                            .unwrap()
                            .pop()
                            .unwrap()
                            .lease;
                        assert_eq!(
                            inner.begin_attempt(id, lease).await.unwrap(),
                            OutboxAttemptStart::Started { attempt: 1 }
                        );
                        if early_wall != 0 {
                            PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                                clock.set(Some((
                                    wall + Duration::from_secs(early_wall),
                                    tokio::time::Instant::now(),
                                )));
                            });
                        }
                        let store = Arc::new(TestStore::new(
                            inner.clone(),
                            Scenario::TerminalRenewalFailure { invalid_ack },
                        ));
                        let mut heartbeat =
                            LeaseHeartbeat::new(store.clone(), id, lease, lease_for, started_at)
                                .unwrap();
                        // A rollback after acknowledgment cannot move the
                        // earlier bound (27), even if wall time appears live.
                        if early_wall != 0 {
                            PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                                clock.set(Some((wall, tokio::time::Instant::now())));
                            });
                        }
                        if rejected {
                            inner.fail_next_complete().unwrap();
                        }
                        let operation = inner.complete(id, lease, wall);
                        let connection = store.one_connection.lock().await;
                        let starts = AtomicUsize::new(0);
                        let commits = AtomicUsize::new(0);
                        let settled_errors = AtomicUsize::new(0);
                        let replies = AtomicUsize::new(0);
                        let polls = AtomicUsize::new(0);
                        let reply_ready = std::cell::Cell::new(false);
                        let mutation = async {
                            starts.fetch_add(1, Ordering::SeqCst);
                            let result = operation.await;
                            if result.is_ok() {
                                commits.fetch_add(1, Ordering::SeqCst);
                            } else {
                                settled_errors.fetch_add(1, Ordering::SeqCst);
                            }
                            std::future::poll_fn(|_| {
                                if store.renew_calls.load(Ordering::SeqCst) != 0
                                    && reply_ready.get()
                                {
                                    std::task::Poll::Ready(())
                                } else {
                                    std::task::Poll::Pending
                                }
                            })
                            .await;
                            replies.fetch_add(1, Ordering::SeqCst);
                            result
                        };
                        tokio::pin!(mutation);
                        let observed = std::future::poll_fn(|cx| {
                            polls.fetch_add(1, Ordering::SeqCst);
                            mutation.as_mut().poll(cx)
                        });
                        let mut finish = Box::pin(heartbeat.finish(observed));
                        assert!(futures::poll!(finish.as_mut()).is_pending());
                        assert_eq!(starts.load(Ordering::SeqCst), 1);
                        assert_eq!(commits.load(Ordering::SeqCst), usize::from(!rejected));
                        assert_eq!(settled_errors.load(Ordering::SeqCst), usize::from(rejected));
                        tokio::time::advance(Duration::from_secs(10 - sample_gap)).await;
                        assert!(futures::poll!(finish.as_mut()).is_pending());
                        assert_eq!(store.renew_calls.load(Ordering::SeqCst), 0);
                        tokio::time::advance(Duration::from_secs(failed_at - 10)).await;
                        assert_eq!(started_at.elapsed(), Duration::from_secs(failed_at));
                        let polls_before = polls.load(Ordering::SeqCst);
                        reply_ready.set(observed_at == failed_at);
                        drop(connection);
                        let first_poll = futures::poll!(finish.as_mut());
                        assert_eq!(store.renew_calls.load(Ordering::SeqCst), 1);
                        let failure_live = failed_at <= cutoff;
                        // The biased drive polls once before rejection;
                        // only a still-live horizon allows a fallback poll.
                        let first_count = polls.load(Ordering::SeqCst);
                        let correct_first_count =
                            first_count == polls_before + 1 + usize::from(failure_live);
                        let (outcome, correct_second_count) = match first_poll {
                            std::task::Poll::Ready(result) => {
                                (Some(result), observed_at == failed_at || failed_at == cutoff)
                            }
                            std::task::Poll::Pending => {
                                // No hidden polls while the caller waits.
                                tokio::time::advance(Duration::from_secs(observed_at - failed_at))
                                    .await;
                                assert_eq!(polls.load(Ordering::SeqCst), first_count);
                                reply_ready.set(true);
                                let result = match futures::poll!(finish.as_mut()) {
                                    std::task::Poll::Ready(result) => Some(result),
                                    std::task::Poll::Pending => None,
                                };
                                (
                                    result,
                                    polls.load(Ordering::SeqCst)
                                        == first_count + usize::from(observed_at <= cutoff),
                                )
                            }
                        };
                        drop(finish);
                        let permitted = observed_at <= cutoff;
                        let correct_result = match (permitted, rejected, invalid_ack, outcome) {
                            (true, false, _, Some(Ok(()))) => true,
                            (
                                true,
                                true,
                                _,
                                Some(Err(OutboxWorkerError::Store(
                                    InMemoryOutboxError::InjectedFailure,
                                ))),
                            ) => true,
                            (
                                false,
                                _,
                                true,
                                Some(Err(OutboxWorkerError::InvalidLeaseDuration)),
                            ) => true,
                            (
                                false,
                                _,
                                false,
                                Some(Err(OutboxWorkerError::Store(
                                    InMemoryOutboxError::LeaseMismatch { id: actual },
                                ))),
                            ) => actual == id,
                            _ => false,
                        };
                        let snapshot = inner.get(id).unwrap().unwrap();
                        let expected_status =
                            if rejected { OutboxStatus::Claimed } else { OutboxStatus::Completed };
                        let correct_state = snapshot.status == expected_status
                            && snapshot.attempt == 1
                            && snapshot.claim_count == 1
                            && heartbeat.lease() == lease
                            && store.renew_calls.load(Ordering::SeqCst) == 1
                            && starts.load(Ordering::SeqCst) == 1
                            && commits.load(Ordering::SeqCst) == usize::from(!rejected)
                            && settled_errors.load(Ordering::SeqCst) == usize::from(rejected)
                            && replies.load(Ordering::SeqCst) == usize::from(permitted);
                        if !correct_result
                            || !correct_state
                            || !correct_first_count
                            || !correct_second_count
                        {
                            failures.push((
                                sample_gap,
                                early_wall,
                                cutoff,
                                failed_at,
                                observed_at,
                                invalid_ack,
                                rejected,
                                correct_result,
                                correct_state,
                                correct_first_count,
                                correct_second_count,
                            ));
                        } else {
                            println!(
                                "F13_LEASE_HORIZON_CLASS\t{sample_gap}/{early_wall}/{cutoff}/\
                                 {failed_at}/{observed_at}/{invalid_ack}/{rejected}\ttrue"
                            );
                        }
                    }
                }
            }
        }
    }
    if !failures.is_empty() {
        eprintln!("{} incorrect original horizons: {:?}", failures.len(), failures);
    }
    assert!(failures.is_empty(), "original acknowledged horizon observation mismatch");
}

// Only the real timer can wake this probe while the terminal reply remains
// blocked. The test owns the sole polling handle; paused time does not run
// the terminal future on a different task.
#[derive(Default)]
struct TerminalHorizonWake(AtomicUsize);

impl std::task::Wake for TerminalHorizonWake {
    fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

#[expect(clippy::print_stdout, reason = "CI captures completed lease horizon class assertions")]
#[tokio::test(start_paused = true)]
async fn independent_terminal_observation_retains_every_pending_wall_tightening() {
    let _clock = PausedOutboxWallClock::start();
    let mut failures = Vec::new();
    // Literal independent cutoffs: no adjustment (30), one adjustment (16),
    // or two progressively tighter adjustments (18 then 16).
    for (first_wall, second_wall, cutoff) in [(14, 15, 30), (28, 15, 16), (26, 29, 16)] {
        for reply_at in [Some(15), Some(16), Some(17), None] {
            for invalid_ack in [false, true] {
                for rejected in [false, true] {
                    let inner = InMemoryOutboxStore::new();
                    let OutboxEnqueueResult::Inserted(id) =
                        inner.enqueue(request("pending-horizon-tightening")).await.unwrap()
                    else {
                        unreachable!()
                    };
                    let start = tokio::time::Instant::now();
                    let wall = outbox_wall_now();
                    let lease_for = Duration::from_secs(30);
                    let lease = inner
                        .claim_due(
                            OutboxWorkerId::new(1),
                            wall,
                            lease_for,
                            NonZeroUsize::new(1).unwrap(),
                        )
                        .await
                        .unwrap()
                        .pop()
                        .unwrap()
                        .lease;
                    assert_eq!(
                        inner.begin_attempt(id, lease).await.unwrap(),
                        OutboxAttemptStart::Started { attempt: 1 }
                    );
                    let store = Arc::new(TestStore::new(
                        inner.clone(),
                        Scenario::TerminalRenewalFailure { invalid_ack },
                    ));
                    let mut heartbeat =
                        LeaseHeartbeat::new(store.clone(), id, lease, lease_for, start).unwrap();
                    if rejected {
                        inner.fail_next_complete().unwrap();
                    }
                    let operation = inner.complete(id, lease, wall);
                    let (release, received) = tokio::sync::oneshot::channel::<()>();
                    let starts = AtomicUsize::new(0);
                    let commits = AtomicUsize::new(0);
                    let settled_errors = AtomicUsize::new(0);
                    let replies = AtomicUsize::new(0);
                    let polls = AtomicUsize::new(0);
                    let mutation = async {
                        starts.fetch_add(1, Ordering::SeqCst);
                        let result = operation.await;
                        if result.is_ok() {
                            commits.fetch_add(1, Ordering::SeqCst);
                        } else {
                            settled_errors.fetch_add(1, Ordering::SeqCst);
                        }
                        received.await.expect("controlled pending reply");
                        replies.fetch_add(1, Ordering::SeqCst);
                        result
                    };
                    tokio::pin!(mutation);
                    let observed = std::future::poll_fn(|cx| {
                        polls.fetch_add(1, Ordering::SeqCst);
                        mutation.as_mut().poll(cx)
                    });
                    let mut finish = Box::pin(heartbeat.finish(observed));
                    let wake = Arc::new(TerminalHorizonWake::default());
                    let waker = std::task::Waker::from(wake.clone());
                    let mut cx = std::task::Context::from_waker(&waker);
                    assert!(finish.as_mut().poll(&mut cx).is_pending());
                    assert_eq!(starts.load(Ordering::SeqCst), 1);
                    assert_eq!(commits.load(Ordering::SeqCst), usize::from(!rejected));
                    assert_eq!(settled_errors.load(Ordering::SeqCst), usize::from(rejected));

                    tokio::time::advance(Duration::from_secs(10)).await;
                    assert!(finish.as_mut().poll(&mut cx).is_pending());
                    assert_eq!(store.renew_calls.load(Ordering::SeqCst), 1);
                    assert_eq!(replies.load(Ordering::SeqCst), 0);
                    let before_tighten = polls.load(Ordering::SeqCst);

                    // Each wall sample is observed by a genuine Pending poll.
                    // Neither crosses raw expiry; rollback cannot undo a cut
                    // already established by either one.
                    for (step, wall_at) in [(4, first_wall), (1, second_wall)] {
                        tokio::time::advance(Duration::from_secs(step)).await;
                        PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                            clock.set(Some((
                                wall + Duration::from_secs(wall_at),
                                tokio::time::Instant::now(),
                            )));
                        });
                        assert!(finish.as_mut().poll(&mut cx).is_pending());
                    }
                    assert_eq!(start.elapsed(), Duration::from_secs(15));
                    let correct_intermediate = polls.load(Ordering::SeqCst) == before_tighten + 2;
                    PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                        clock.set(Some((
                            wall + Duration::from_secs(15),
                            tokio::time::Instant::now(),
                        )));
                    });
                    let polls_before = polls.load(Ordering::SeqCst);
                    let final_at = reply_at.unwrap_or(cutoff + 1);
                    let permitted = reply_at.is_some() && final_at <= cutoff;
                    // Drain prior notifications while actual time is still t15.
                    // No reply release occurs in the timer-only branch.
                    tokio::task::yield_now().await;
                    wake.0.store(0, Ordering::SeqCst);
                    let (correct_timer, outcome) = if reply_at.is_some() {
                        tokio::time::advance(Duration::from_secs(final_at - 15)).await;
                        release.send(()).unwrap();
                        let result = match finish.as_mut().poll(&mut cx) {
                            std::task::Poll::Ready(result) => Some(result),
                            std::task::Poll::Pending => None,
                        };
                        (true, result)
                    } else {
                        // No task polls finish or releases the reply. A genuine
                        // timer notification is required by shortly after the
                        // effective cutoff, not by the abandoned old horizon.
                        tokio::time::advance(Duration::from_secs(17 - 15)).await;
                        tokio::task::yield_now().await;
                        let early_wake = wake.0.load(Ordering::SeqCst) != 0;
                        if final_at > 17 {
                            tokio::time::advance(Duration::from_secs(final_at - 17)).await;
                            tokio::task::yield_now().await;
                        }
                        let timer_woke = wake.0.load(Ordering::SeqCst) != 0;
                        let result = match finish.as_mut().poll(&mut cx) {
                            std::task::Poll::Ready(result) => Some(result),
                            std::task::Poll::Pending => None,
                        };
                        drop(release);
                        (timer_woke && early_wake == (cutoff == 16), result)
                    };
                    let correct_polls =
                        polls.load(Ordering::SeqCst) == polls_before + usize::from(permitted);
                    let correct_time = start.elapsed() == Duration::from_secs(final_at);
                    drop(finish);
                    let correct_result = match (permitted, rejected, invalid_ack, outcome) {
                        (true, false, _, Some(Ok(()))) => true,
                        (
                            true,
                            true,
                            _,
                            Some(Err(OutboxWorkerError::Store(
                                InMemoryOutboxError::InjectedFailure,
                            ))),
                        ) => true,
                        (false, _, true, Some(Err(OutboxWorkerError::InvalidLeaseDuration))) => {
                            true
                        }
                        (
                            false,
                            _,
                            false,
                            Some(Err(OutboxWorkerError::Store(
                                InMemoryOutboxError::LeaseMismatch { id: actual },
                            ))),
                        ) => actual == id,
                        _ => false,
                    };
                    let snapshot = inner.get(id).unwrap().unwrap();
                    let expected_status =
                        if rejected { OutboxStatus::Claimed } else { OutboxStatus::Completed };
                    let correct_state = snapshot.status == expected_status
                        && snapshot.attempt == 1
                        && snapshot.claim_count == 1
                        && heartbeat.lease() == lease
                        && store.renew_calls.load(Ordering::SeqCst) == 1
                        && starts.load(Ordering::SeqCst) == 1
                        && commits.load(Ordering::SeqCst) == usize::from(!rejected)
                        && settled_errors.load(Ordering::SeqCst) == usize::from(rejected)
                        && replies.load(Ordering::SeqCst) == usize::from(permitted);
                    if !correct_result
                        || !correct_state
                        || !correct_intermediate
                        || !correct_polls
                        || !correct_timer
                        || !correct_time
                    {
                        failures.push((
                            (first_wall, second_wall, cutoff, reply_at, invalid_ack, rejected),
                            (
                                correct_result,
                                correct_state,
                                correct_intermediate,
                                correct_polls,
                                correct_timer,
                                correct_time,
                            ),
                        ));
                    } else {
                        println!(
                            "F13_PENDING_WALL_CLASS\t{first_wall}/{second_wall}/{cutoff}/\
                             {reply_at:?}/{invalid_ack}/{rejected}\ttrue"
                        );
                    }
                }
            }
        }
    }
    if !failures.is_empty() {
        eprintln!("{} incorrect pending horizon cuts: {:?}", failures.len(), failures);
    }
    assert!(failures.is_empty(), "pending wall horizon observation mismatch");
}

#[tokio::test(start_paused = true)]
async fn one_connection_can_finish_commit() {
    check_transition(Scenario::Pool).await;
}

// Supplemental coverage: the wall observation changes *inside* the actual
// terminal future poll, after it has returned its Poll value but before the
// caller handles that value. Pre-poll-only sampling cannot see this cut.
#[expect(clippy::print_stdout, reason = "CI captures completed lease horizon class assertions")]
#[tokio::test(start_paused = true)]
async fn independent_terminal_observation_checks_wall_sample_after_pending_and_ready() {
    let _clock = PausedOutboxWallClock::start();
    let mut failures = Vec::new();
    // pending-wall / reply time / ready-wall / accepted reply / actual final poll
    // Wall offsets are relative to the original sample; expiry is +30.
    // The t15 Pending wall+29 cut sets effective deadline16, independently
    // of later rollback. Ready-wall +30 is equality, +31 is strict expiry.
    let cases = [
        (Some(29), Some(15), None, true, true),
        (Some(29), Some(16), None, true, true),
        (Some(29), Some(17), None, false, false),
        (Some(29), None, None, false, false),
        (None, Some(17), None, true, true),
        (Some(29), Some(16), Some(31), false, true),
        (Some(29), Some(16), Some(30), true, true),
        (None, Some(15), Some(31), false, true),
    ];
    for (pending_wall, reply_at, ready_wall, accepted, final_poll_expected) in cases {
        for invalid_ack in [false, true] {
            for rejected in [false, true] {
                let inner = InMemoryOutboxStore::new();
                let OutboxEnqueueResult::Inserted(id) =
                    inner.enqueue(request("horizon-post-poll-sample")).await.unwrap()
                else {
                    unreachable!()
                };
                let start = tokio::time::Instant::now();
                let wall = outbox_wall_now();
                let lease_for = Duration::from_secs(30);
                let lease = inner
                    .claim_due(
                        OutboxWorkerId::new(1),
                        wall,
                        lease_for,
                        NonZeroUsize::new(1).unwrap(),
                    )
                    .await
                    .unwrap()
                    .pop()
                    .unwrap()
                    .lease;
                assert_eq!(
                    inner.begin_attempt(id, lease).await.unwrap(),
                    OutboxAttemptStart::Started { attempt: 1 }
                );
                let store = Arc::new(TestStore::new(
                    inner.clone(),
                    Scenario::TerminalRenewalFailure { invalid_ack },
                ));
                let mut heartbeat =
                    LeaseHeartbeat::new(store.clone(), id, lease, lease_for, start).unwrap();
                if rejected {
                    inner.fail_next_complete().unwrap();
                }
                let operation = inner.complete(id, lease, wall);
                let (release, received) = tokio::sync::oneshot::channel::<()>();
                let starts = AtomicUsize::new(0);
                let replies = AtomicUsize::new(0);
                let commits = AtomicUsize::new(0);
                let settled_errors = AtomicUsize::new(0);
                let polls = AtomicUsize::new(0);
                let hook = std::cell::Cell::new(None);
                let hook_count = std::cell::Cell::new(0);
                let mutation = async {
                    starts.fetch_add(1, Ordering::SeqCst);
                    let result = operation.await;
                    if result.is_ok() {
                        commits.fetch_add(1, Ordering::SeqCst);
                    } else {
                        settled_errors.fetch_add(1, Ordering::SeqCst);
                    }
                    received.await.expect("controlled pending reply");
                    replies.fetch_add(1, Ordering::SeqCst);
                    result
                };
                tokio::pin!(mutation);
                let observed = std::future::poll_fn(|cx| {
                    polls.fetch_add(1, Ordering::SeqCst);
                    let result = mutation.as_mut().poll(cx);
                    if let Some(wall_at) = hook.take() {
                        hook_count.set(hook_count.get() + 1);
                        PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                            clock.set(Some((
                                wall + Duration::from_secs(wall_at),
                                tokio::time::Instant::now(),
                            )));
                        });
                    }
                    result
                });
                let mut finish = Box::pin(heartbeat.finish(observed));
                let wake = Arc::new(TerminalHorizonWake::default());
                let waker = std::task::Waker::from(wake.clone());
                let mut cx = std::task::Context::from_waker(&waker);
                assert!(finish.as_mut().poll(&mut cx).is_pending());
                assert_eq!(starts.load(Ordering::SeqCst), 1);
                tokio::time::advance(Duration::from_secs(10)).await;
                assert!(finish.as_mut().poll(&mut cx).is_pending());
                assert_eq!(store.renew_calls.load(Ordering::SeqCst), 1);
                assert_eq!(replies.load(Ordering::SeqCst), 0);
                tokio::time::advance(Duration::from_secs(5)).await;

                let prior_polls = polls.load(Ordering::SeqCst);
                hook.set(pending_wall);
                assert!(finish.as_mut().poll(&mut cx).is_pending());
                assert_eq!(start.elapsed(), Duration::from_secs(15));
                let correct_pending = polls.load(Ordering::SeqCst) == prior_polls + 1
                    && hook_count.get() == usize::from(pending_wall.is_some());
                // Before the next real poll, wall time rolls back to normal.
                PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                    clock.set(Some((wall + Duration::from_secs(15), tokio::time::Instant::now())));
                });
                hook.set(ready_wall);
                let polls_before = polls.load(Ordering::SeqCst);
                tokio::task::yield_now().await;
                wake.0.store(0, Ordering::SeqCst);
                let final_at = reply_at.unwrap_or(17);
                tokio::time::advance(Duration::from_secs(final_at - 15)).await;
                tokio::task::yield_now().await;
                let correct_timer = reply_at.is_some() || wake.0.load(Ordering::SeqCst) != 0;
                // Keep sender alive in the no-release case, including the
                // actual final poll: Drop cannot act as notification.
                let still_pending = if reply_at.is_some() {
                    release.send(()).unwrap();
                    None
                } else {
                    Some(release)
                };
                let outcome = match finish.as_mut().poll(&mut cx) {
                    std::task::Poll::Ready(result) => Some(result),
                    std::task::Poll::Pending => None,
                };
                let correct_final_poll =
                    polls.load(Ordering::SeqCst) == polls_before + usize::from(final_poll_expected);
                let correct_hooks = hook_count.get()
                    == usize::from(pending_wall.is_some())
                        + usize::from(ready_wall.is_some() && final_poll_expected);
                // A reply may be returned by the real future yet be unusable
                // after the post-Ready clock sample. Count it independently.
                let actual_reply_expected = reply_at.is_some() && final_poll_expected;
                let correct_time = start.elapsed() == Duration::from_secs(final_at);
                drop(finish);
                drop(still_pending);
                let correct_result = match (accepted, rejected, invalid_ack, outcome) {
                    (true, false, _, Some(Ok(()))) => true,
                    (
                        true,
                        true,
                        _,
                        Some(Err(OutboxWorkerError::Store(InMemoryOutboxError::InjectedFailure))),
                    ) => true,
                    (false, _, true, Some(Err(OutboxWorkerError::InvalidLeaseDuration))) => true,
                    (
                        false,
                        _,
                        false,
                        Some(Err(OutboxWorkerError::Store(InMemoryOutboxError::LeaseMismatch {
                            id: actual,
                        }))),
                    ) => actual == id,
                    _ => false,
                };
                let snapshot = inner.get(id).unwrap().unwrap();
                let expected_status =
                    if rejected { OutboxStatus::Claimed } else { OutboxStatus::Completed };
                let correct_state = snapshot.status == expected_status
                    && snapshot.attempt == 1
                    && snapshot.claim_count == 1
                    && heartbeat.lease() == lease
                    && store.renew_calls.load(Ordering::SeqCst) == 1
                    && starts.load(Ordering::SeqCst) == 1
                    && commits.load(Ordering::SeqCst) == usize::from(!rejected)
                    && settled_errors.load(Ordering::SeqCst) == usize::from(rejected)
                    && replies.load(Ordering::SeqCst) == usize::from(actual_reply_expected);
                if !correct_result
                    || !correct_state
                    || !correct_pending
                    || !correct_final_poll
                    || !correct_hooks
                    || !correct_timer
                    || !correct_time
                {
                    failures.push((
                        (pending_wall, reply_at, ready_wall, invalid_ack, rejected),
                        (
                            correct_result,
                            correct_state,
                            correct_pending,
                            correct_final_poll,
                            correct_hooks,
                            correct_timer,
                            correct_time,
                        ),
                    ));
                } else {
                    println!(
                        "F13_POST_POLL_WALL_CLASS\t{pending_wall:?}/{reply_at:?}/{ready_wall:?}/\
                         {invalid_ack}/{rejected}\ttrue"
                    );
                }
            }
        }
    }
    if !failures.is_empty() {
        eprintln!("{} incorrect post-poll horizon cuts: {:?}", failures.len(), failures);
    }
    assert!(failures.is_empty(), "post-poll wall horizon observation mismatch");
}

#[tokio::test(start_paused = true)]
async fn completed_record_is_not_a_lease_failure() {
    check_transition(Scenario::LateAck).await;
}

#[tokio::test(start_paused = true)]
async fn begin_error_refunds_unused_permit() {
    check_transition(Scenario::Begin).await;
}

#[tokio::test(start_paused = true)]
async fn uncontended_completion_control() {
    check_transition(Scenario::Normal).await;
}

#[tokio::test(start_paused = true)]
async fn one_connection_can_finish_begin_attempt() {
    check_transition(Scenario::BeforeSend).await;
}

#[tokio::test(start_paused = true)]
async fn lost_lease_during_begin_refunds_unused_permit() {
    check_transition(Scenario::Lost).await;
}

#[tokio::test(start_paused = true)]
async fn missing_commit_reply_preserves_renewal_error() {
    check_transition(Scenario::Unknown).await;
}

#[tokio::test(start_paused = true)]
async fn cancelling_during_begin_refunds_only_before_execution() {
    for fault in [Scenario::BeforeSend, Scenario::Pool] {
        let inner = InMemoryOutboxStore::new();
        inner.enqueue(request("cancel")).await.unwrap();
        let store = TestStore::new(inner, fault);
        let started = Arc::new(Mutex::new(Vec::new()));
        let executor =
            RecordingExecutor { started: started.clone(), result: Mutex::new(VecDeque::new()) };
        let queue = limited_queue();
        let worker = OutboundOutbox::new(
            store,
            executor,
            queue.clone(),
            OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
        );
        assert!(tokio::time::timeout(Duration::from_secs(1), worker.run_once()).await.is_err());
        let before_start = fault == Scenario::BeforeSend;
        assert_eq!(started.lock().unwrap().is_empty(), before_start);
        let start = tokio::time::Instant::now();
        let _permit = queue.handle().acquire(metadata()).await.unwrap();
        assert_eq!(start.elapsed() < Duration::from_secs(1), before_start);
    }
}

#[tokio::test(start_paused = true)]
async fn late_fail_and_retry_acks_survive_lease_retirement() {
    check_transition(Scenario::FailAck).await;
    check_transition(Scenario::RetryAck).await;
}

#[tokio::test(start_paused = true)]
async fn late_write_error_is_preserved() {
    check_transition(Scenario::WriteError).await;
}

fn limited_queue() -> OutboundQueue {
    limited_queue_with_window(Duration::from_secs(60))
}

fn limited_queue_with_window(window: Duration) -> OutboundQueue {
    OutboundQueue::new_spawn(OutboundSettings {
        queue_capacity: 8,
        limits: crate::outbound::OutboundLimits {
            global: vec![WindowLimit::new(1, window)],
            chat: vec![],
        },
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap()
}

#[tokio::test(start_paused = true)]
async fn concurrent_reclaimer_observes_terminal_commit_before_acknowledgement() {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) = inner.enqueue(request("concurrent-ack")).await.unwrap()
    else {
        unreachable!()
    };
    let started = Arc::new(Mutex::new(Vec::new()));
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::LateAck),
        RecordingExecutor { started: started.clone(), result: Mutex::new(VecDeque::new()) },
        limited_queue(),
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    let running = worker.run_once();
    tokio::pin!(running);
    tokio::select! {
        result = &mut running => panic!("terminal acknowledgement returned prematurely: {result:?}"),
        _ = worker.store().terminal_committed.notified() => {},
        _ = tokio::time::sleep(Duration::from_secs(5)) => panic!("terminal commit notification missing"),
    }
    let snapshot = inner.get(id).unwrap().unwrap();
    assert_eq!(snapshot.status, OutboxStatus::Completed);
    assert_eq!(snapshot.claim_count, 1);
    let contender_started = Arc::new(Mutex::new(Vec::new()));
    let contender = OutboundOutbox::new(
        inner.clone(),
        RecordingExecutor {
            started: contender_started.clone(),
            result: Mutex::new(VecDeque::new()),
        },
        limited_queue(),
        OutboxWorkerSettings {
            worker: OutboxWorkerId::new(2),
            lease_for: Duration::from_secs(30),
            ..Default::default()
        },
    );
    // A real second worker sees the same wall clock while the first
    // worker's reply is still outstanding.
    assert_eq!(
        tokio::time::timeout(Duration::from_secs(5), contender.run_once()).await.unwrap().unwrap(),
        0
    );
    assert!(contender_started.lock().unwrap().is_empty());
    // Check beyond nominal original expiry using the same wall clock.
    // The first worker still has not received its terminal reply.
    let after_expiry = inner
        .claim_due(
            OutboxWorkerId::new(3),
            outbox_wall_now() + Duration::from_secs(31),
            Duration::from_secs(30),
            NonZeroUsize::new(1).unwrap(),
        )
        .await
        .unwrap();
    assert!(after_expiry.is_empty());
    assert_eq!(tokio::time::timeout(Duration::from_secs(85), running).await.unwrap().unwrap(), 1);
    assert_eq!(*started.lock().unwrap(), vec![id]);
    let snapshot = inner.get(id).unwrap().unwrap();
    assert_eq!(snapshot.status, OutboxStatus::Completed);
    assert_eq!(snapshot.claim_count, 1);
    assert_eq!(snapshot.attempt, 1);
}

#[tokio::test(start_paused = true)]
async fn cancellation_of_committed_renewal_ack_preserves_fenced_terminal_write() {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) = inner.enqueue(request("renew-ack")).await.unwrap()
    else {
        unreachable!()
    };
    let started = Arc::new(Mutex::new(Vec::new()));
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::RenewAck),
        RecordingExecutor { started: started.clone(), result: Mutex::new(VecDeque::new()) },
        limited_queue(),
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    assert_eq!(
        tokio::time::timeout(Duration::from_secs(85), worker.run_once()).await.unwrap().unwrap(),
        1
    );
    assert_eq!(worker.store().cancelled_renewals.load(std::sync::atomic::Ordering::SeqCst), 1);
    assert_eq!(inner.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
    assert_eq!(inner.get(id).unwrap().unwrap().attempt, 1);
    assert_eq!(*started.lock().unwrap(), vec![id]);
}

#[tokio::test(start_paused = true)]
async fn cancellation_while_executor_is_pending_retains_started_charge() {
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) =
        inner.enqueue(request("cancel-executor")).await.unwrap()
    else {
        unreachable!()
    };
    let started = Arc::new(tokio::sync::Notify::new());
    let release = Arc::new(tokio::sync::Notify::new());
    let queue = limited_queue();
    let worker = OutboundOutbox::new(
        inner.clone(),
        BlockingExecutor { started: started.clone(), release },
        queue.clone(),
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    {
        let running = worker.run_once();
        tokio::pin!(running);
        tokio::select! {
            result = &mut running => panic!("pending executor returned prematurely: {result:?}"),
            _ = started.notified() => {},
            _ = tokio::time::sleep(Duration::from_secs(5)) => panic!("executor never started"),
        }
    }
    let snapshot = inner.get(id).unwrap().unwrap();
    assert_eq!(snapshot.attempt, 1);
    assert_eq!(snapshot.status, OutboxStatus::Claimed);
    let start = tokio::time::Instant::now();
    let handle = queue.handle();
    let _permit = tokio::time::timeout(Duration::from_secs(61), handle.acquire(metadata()))
        .await
        .unwrap()
        .unwrap();
    assert!(start.elapsed() >= Duration::from_secs(60), "started charge was refunded");
}

// Count synchronous execute invocations, not just polls of the returned
// future: application executors may perform work before creating that future.
struct InvocationCounter(Arc<std::sync::atomic::AtomicUsize>);

impl OutboxExecutor for InvocationCounter {
    fn execute(
        &self,
        _request: ClaimedOutboxRequest,
    ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
        self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        Box::pin(async { Ok(()) })
    }
}

// Distinguish the bounded pre-invocation renewal from the periodic
// heartbeat that is due immediately after a delayed but live reply.
struct AdmissionWitness {
    calls: Arc<std::sync::atomic::AtomicUsize>,
    renew_calls: Arc<std::sync::atomic::AtomicUsize>,
}

impl OutboxExecutor for AdmissionWitness {
    fn execute(
        &self,
        _request: ClaimedOutboxRequest,
    ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
        assert_eq!(
            self.renew_calls.load(std::sync::atomic::Ordering::SeqCst),
            2,
            "exactly one explicit pre-execution revalidation"
        );
        self.calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        Box::pin(async { Ok(()) })
    }
}

#[derive(Clone, Copy, Debug)]
enum AckTiming {
    Live,
    ExactExpiry,
    AfterReclaim,
    AfterReclaimWallRollback,
    BeginWallRollback,
}

async fn check_delayed_renew_ack(timing: AckTiming) {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) =
        inner.enqueue(request("delayed-renew-ack")).await.unwrap()
    else {
        unreachable!()
    };
    let invocations = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let queue = limited_queue_with_window(Duration::from_secs(120));
    let store = TestStore::new(
        inner.clone(),
        if matches!(timing, AckTiming::BeginWallRollback) {
            Scenario::DelayedBeginWallRollback
        } else {
            Scenario::DelayedRenewAck
        },
    );
    let witness =
        AdmissionWitness { calls: invocations.clone(), renew_calls: store.renew_calls.clone() };
    let first = OutboundOutbox::new(
        store,
        witness,
        queue.clone(),
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    let running = first.run_once();
    tokio::pin!(running);
    tokio::select! {
        result = &mut running => panic!("worker finished before delayed renewal: {result:?}"),
        _ = first.store().renew_committed.notified() => {},
        _ = tokio::time::sleep(Duration::from_secs(35)) => panic!("explicit renewal not committed"),
    }
    let snapshot = inner.get(id).unwrap().unwrap();
    assert_eq!(snapshot.attempt, 1);
    assert_eq!(snapshot.status, OutboxStatus::Claimed);
    assert_eq!(invocations.load(std::sync::atomic::Ordering::SeqCst), 0);
    let remaining = snapshot.lease.unwrap().until.duration_since(outbox_wall_now()).unwrap();
    let second_invocations = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let second = OutboundOutbox::new(
        inner.clone(),
        InvocationCounter(second_invocations.clone()),
        limited_queue(),
        OutboxWorkerSettings {
            worker: OutboxWorkerId::new(2),
            lease_for: Duration::from_secs(30),
            ..Default::default()
        },
    );
    let delay = match timing {
        AckTiming::Live | AckTiming::BeginWallRollback => remaining - Duration::from_secs(1),
        AckTiming::ExactExpiry => remaining,
        AckTiming::AfterReclaim | AckTiming::AfterReclaimWallRollback => {
            remaining + Duration::from_secs(1)
        }
    };
    tokio::time::advance(delay).await;
    let reclaimed = matches!(timing, AckTiming::AfterReclaim | AckTiming::AfterReclaimWallRollback);
    if reclaimed {
        assert_eq!(second.run_once().await.unwrap(), 1);
        assert_eq!(second_invocations.load(std::sync::atomic::Ordering::SeqCst), 1);
        let snap = inner.get(id).unwrap().unwrap();
        assert_eq!(snap.status, OutboxStatus::Completed);
        assert_eq!(snap.attempt, 2);
    }
    if matches!(timing, AckTiming::AfterReclaimWallRollback) {
        let until = snapshot.lease.unwrap().until;
        PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
            clock.set(Some((until - Duration::from_secs(1), tokio::time::Instant::now())));
        });
        // The wall-only gate from the first proposed fix would admit this
        // stale reply, even though the next worker has already completed.
        assert!(outbox_wall_now() < until);
    }
    // Deliver the genuine old owner's successful store reply *after* the
    // chosen elapsed interval, without asking the store to mutate again.
    assert_eq!(first.store().renew_calls.load(std::sync::atomic::Ordering::SeqCst), 2);
    first.store().release_renew_ack.notify_one();
    let result = tokio::time::timeout(Duration::from_secs(5), running).await.unwrap();
    let completed_renew_calls = first.store().renew_calls.load(std::sync::atomic::Ordering::SeqCst);
    let count = invocations.load(std::sync::atomic::Ordering::SeqCst);
    if matches!(timing, AckTiming::Live | AckTiming::BeginWallRollback) {
        assert_eq!(count, 1, "an unexpired successful reply must not be rejected");
        // Invocation itself witnessed exactly two renewals. After invocation,
        // at most one immediately due periodic heartbeat can race completion.
        assert!((2..=3).contains(&completed_renew_calls));
        assert_eq!(result.unwrap(), 1);
        assert_eq!(inner.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
    } else {
        assert_eq!(completed_renew_calls, 2, "expired ACK must not trigger another renewal");
        assert_eq!(count, 0, "expired successful renewal invoked executor: {timing:?}");
        assert!(matches!(result, Err(OutboxWorkerError::InvalidLeaseDuration)));
        let snap = inner.get(id).unwrap().unwrap();
        assert_eq!(
            snap.status,
            if reclaimed { OutboxStatus::Completed } else { OutboxStatus::Claimed }
        );
        // A pre-execution refusal refunds the unused scheduler charge.
        let handle = queue.handle();
        let _permit = tokio::time::timeout(Duration::from_secs(1), handle.acquire(metadata()))
            .await
            .expect("stale renewal consumed an unused scheduler grant")
            .unwrap();
    }
}

#[tokio::test(start_paused = true)]
async fn renewal_ack_at_exact_expiration_never_invokes_executor() {
    check_delayed_renew_ack(AckTiming::ExactExpiry).await;
}

#[tokio::test(start_paused = true)]
async fn renewal_ack_after_another_worker_finished_never_invokes_executor() {
    check_delayed_renew_ack(AckTiming::AfterReclaim).await;
}

#[tokio::test(start_paused = true)]
async fn delayed_but_current_renewal_ack_still_executes() {
    check_delayed_renew_ack(AckTiming::Live).await;
}

#[tokio::test(start_paused = true)]
async fn renewal_ack_after_reclaim_and_wall_rollback_never_invokes_executor() {
    check_delayed_renew_ack(AckTiming::AfterReclaimWallRollback).await;
}

#[tokio::test(start_paused = true)]
async fn elapsed_begin_with_wall_rollback_revalidates_once_and_executes() {
    check_delayed_renew_ack(AckTiming::BeginWallRollback).await;
}

async fn check_inconsistent_renewal_reply(fault: Scenario) {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) =
        inner.enqueue(request("inconsistent-renewal-reply")).await.unwrap()
    else {
        unreachable!()
    };
    let invocations = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    // Keep this worker waiting for admission long enough that accepting the
    // inconsistent reply would drive a second renewal under a foreign fence.
    let queue = limited_queue_with_window(Duration::from_secs(120));
    let mut previous = queue.handle().acquire(metadata()).await.unwrap();
    previous.start();
    previous.complete_and_await(OutboundCompletion::Success).await;
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), fault),
        InvocationCounter(invocations.clone()),
        queue,
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    let result = tokio::time::timeout(Duration::from_secs(25), worker.run_once()).await.unwrap();
    assert_eq!(
        worker.store().renew_calls.load(std::sync::atomic::Ordering::SeqCst),
        1,
        "an inconsistent acknowledgement must not drive another store renewal"
    );
    assert!(matches!(result, Err(OutboxWorkerError::InvalidLeaseDuration)));
    let snapshot = inner.get(id).unwrap().unwrap();
    assert_eq!(snapshot.status, OutboxStatus::Claimed);
    assert_eq!(snapshot.lease.unwrap().worker, OutboxWorkerId::new(1));
    assert_eq!(snapshot.attempt, 0);
    assert_eq!(snapshot.claim_count, 1);
    assert_eq!(invocations.load(std::sync::atomic::Ordering::SeqCst), 0);
}

#[tokio::test(start_paused = true)]
async fn renewal_ack_with_wrong_owner_is_not_published() {
    check_inconsistent_renewal_reply(Scenario::WrongRenewalOwner).await;
}

#[tokio::test(start_paused = true)]
async fn renewal_ack_with_wrong_token_is_not_published() {
    check_inconsistent_renewal_reply(Scenario::WrongRenewalToken).await;
}

// An acknowledged store expiry is monotonic for one fence. Test malformed
// still-live shortening alongside real InMemory renewal with ordinary
// extension and unchanged expiry after wall rollback.
#[tokio::test(start_paused = true)]
async fn renewal_ack_does_not_shorten_raw_expiry() {
    let _clock = PausedOutboxWallClock::start();
    for (fault, rollback, expected_delta) in [
        (Scenario::Normal, false, 10),
        (Scenario::Normal, true, 0),
        (Scenario::ShortRenewalExpiryAck, false, 0),
        (Scenario::ShortRenewalExpiryAck, true, 0),
    ] {
        let wall = outbox_wall_now();
        let start = tokio::time::Instant::now();
        let lease_for = Duration::from_secs(30);
        let inner = InMemoryOutboxStore::new();
        let OutboxEnqueueResult::Inserted(id) =
            inner.enqueue(request("nonshortening-renewal-ack")).await.unwrap()
        else {
            unreachable!()
        };
        let lease = inner
            .claim_due(OutboxWorkerId::new(1), wall, lease_for, NonZeroUsize::new(1).unwrap())
            .await
            .unwrap()
            .pop()
            .unwrap()
            .lease;
        let journal = Arc::new(Mutex::new(Vec::new()));
        let store =
            Arc::new(TestStore::new(inner.clone(), fault).with_poll_contract(journal.clone()));
        let mut heartbeat =
            LeaseHeartbeat::new(store.clone(), id, lease, lease_for, start).unwrap();
        let previous_cutoff = heartbeat.terminal_deadline;
        let previous_timer = heartbeat.timer.deadline();
        tokio::time::advance(Duration::from_secs(10)).await;
        if rollback {
            PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                clock.set(Some((wall - Duration::from_secs(1), tokio::time::Instant::now())));
            });
        }
        let renewed_at = tokio::time::Instant::now();
        let rejected = fault == Scenario::ShortRenewalExpiryAck;
        let result = heartbeat.renew().await;
        if rejected {
            assert!(
                matches!(result, Err(OutboxWorkerError::InvalidLeaseDuration)),
                "shorter raw renewal acknowledgement must be rejected"
            );
            assert_eq!(heartbeat.lease(), lease);
            assert_eq!(heartbeat.lease_started_at, start);
            assert_eq!(heartbeat.terminal_deadline, previous_cutoff);
            assert_eq!(heartbeat.timer.deadline(), previous_timer);
        } else {
            assert!(result.is_ok());
            assert_eq!(heartbeat.lease_started_at, renewed_at);
            assert_eq!(heartbeat.terminal_deadline, Some(renewed_at + lease_for));
            assert_eq!(heartbeat.timer.deadline(), renewed_at + Duration::from_secs(10));
        }
        let expected =
            OutboxLease { until: lease.until + Duration::from_secs(expected_delta), ..lease };
        assert_eq!(heartbeat.lease(), expected);
        let snapshot = inner.get(id).unwrap().unwrap();
        assert_eq!(snapshot.lease, Some(expected));
        assert_eq!(snapshot.status, OutboxStatus::Claimed);
        assert_eq!(snapshot.claim_count, 1);
        assert_eq!(snapshot.attempt, 0);
        let trace = journal.lock().unwrap();
        assert_eq!(trace.len(), if rejected { 2 } else { 3 });
        assert!(matches!(trace[0].event, PollContractEvent::RenewalRequest(l, _) if l == lease));
        if rejected {
            assert!(matches!(
                trace[1].event,
                PollContractEvent::RenewalReply(l)
                    if l.has_same_fence(lease) && l.until + Duration::from_secs(1) == lease.until
            ));
        } else {
            assert!(
                matches!(trace[1].event, PollContractEvent::RenewalCommitted(l) if l == expected)
            );
            assert!(matches!(trace[2].event, PollContractEvent::RenewalReply(l) if l == expected));
        }
    }
}

#[tokio::test(start_paused = true)]
async fn foreign_claim_ack_never_starts_scheduler_or_durable_attempt() {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) =
        inner.enqueue(request("foreign-claim-reply")).await.unwrap()
    else {
        unreachable!()
    };
    let invocations = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let queue = limited_queue();
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::WrongClaimOwner),
        InvocationCounter(invocations.clone()),
        queue.clone(),
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    assert!(matches!(worker.run_once().await, Err(OutboxWorkerError::InvalidLeaseDuration)));
    let snapshot = inner.get(id).unwrap().unwrap();
    assert_eq!(snapshot.status, OutboxStatus::Claimed);
    assert_eq!(snapshot.lease.unwrap().worker, OutboxWorkerId::new(1));
    assert_eq!(snapshot.attempt, 0);
    assert_eq!(snapshot.claim_count, 1);
    assert_eq!(invocations.load(std::sync::atomic::Ordering::SeqCst), 0);
    assert_eq!(worker.store().renew_calls.load(std::sync::atomic::Ordering::SeqCst), 0);
    let handle = queue.handle();
    let _permit = tokio::time::timeout(Duration::from_secs(1), handle.acquire(metadata()))
        .await
        .expect("foreign claim consumed a scheduler grant")
        .unwrap();
}

#[tokio::test(start_paused = true)]
async fn stale_renew_reply_must_not_start_after_another_worker_completed() {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) = inner.enqueue(request("stale-ack")).await.unwrap()
    else {
        unreachable!()
    };
    let calls = Arc::new(Mutex::new(Vec::new()));
    let record =
        || RecordingExecutor { started: calls.clone(), result: Mutex::new(VecDeque::new()) };
    let first = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::SlowRenewReturn),
        record(),
        limited_queue(),
        OutboxWorkerSettings {
            worker: OutboxWorkerId::new(1),
            lease_for: Duration::from_secs(30),
            ..Default::default()
        },
    );
    let second = OutboundOutbox::new(
        inner.clone(),
        record(),
        limited_queue(),
        OutboxWorkerSettings {
            worker: OutboxWorkerId::new(2),
            lease_for: Duration::from_secs(30),
            ..Default::default()
        },
    );
    let (result, ()) = tokio::join!(first.run_once(), async {
        // t=10 renewal to 40; t=31 delayed begin reply cancels that acknowledgement.
        // A forced renewal commits until t=61. Its reply is due only at t=71.
        tokio::time::sleep(Duration::from_secs(65)).await;
        assert!(calls.lock().unwrap().is_empty());
        assert_eq!(second.run_once().await.unwrap(), 1);
        assert_eq!(inner.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
        assert_eq!(calls.lock().unwrap().as_slice(), &[id]);
    });
    let calls = calls.lock().unwrap().clone();
    assert_eq!(calls, vec![id], "worker 1 started after worker 2 completed, result={result:?}");
}

struct TimedCall(Arc<Mutex<Vec<OutboxId>>>);

impl OutboxExecutor for TimedCall {
    fn execute(
        &self,
        req: ClaimedOutboxRequest,
    ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
        self.0.lock().unwrap().push(req.id);
        Box::pin(async move {
            tokio::time::sleep(Duration::from_secs(45)).await;
            Ok(())
        })
    }
}

async fn check_renewal_schedule(lag: u64) {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) = inner.enqueue(request("lag")).await.unwrap() else {
        unreachable!()
    };
    let calls = Arc::new(Mutex::new(Vec::new()));
    let first = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::AckLag(lag)),
        TimedCall(calls.clone()),
        limited_queue(),
        OutboxWorkerSettings {
            worker: OutboxWorkerId::new(1),
            lease_for: Duration::from_secs(30),
            ..Default::default()
        },
    );
    let second = OutboundOutbox::new(
        inner.clone(),
        RecordingExecutor { started: calls.clone(), result: Mutex::new(VecDeque::new()) },
        limited_queue(),
        OutboxWorkerSettings {
            worker: OutboxWorkerId::new(2),
            lease_for: Duration::from_secs(30),
            ..Default::default()
        },
    );
    let (result, count) = tokio::join!(first.run_once(), async {
        tokio::time::sleep(Duration::from_secs(35)).await;
        assert_eq!(calls.lock().unwrap().as_slice(), &[id]);
        let lease = inner.get(id).unwrap().unwrap().lease.unwrap();
        assert!(lease.until > outbox_wall_now());
        tokio::time::sleep(Duration::from_secs(6)).await;
        second.run_once().await.unwrap()
    });
    let calls = calls.lock().unwrap().clone();
    assert_eq!(calls, vec![id], "renew reply lag={lag}, reclaimer={count}, first={result:?}");
    assert_eq!(count, 0);
    assert_eq!(result.unwrap(), 1);
}

#[tokio::test(start_paused = true)]
async fn renewal_ack_before_expiry_must_not_schedule_next_tick_after_expiry() {
    check_renewal_schedule(22).await;
}

#[tokio::test(start_paused = true)]
async fn shorter_renewal_ack_control() {
    check_renewal_schedule(19).await;
}

#[tokio::test(start_paused = true)]
async fn missing_prestart_renewal_reply_cannot_hold_batch_forever() {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) = inner
        .enqueue(request("no-reply").with_max_attempts(NonZeroU32::new(1).unwrap()))
        .await
        .unwrap()
    else {
        unreachable!()
    };
    let calls = Arc::new(Mutex::new(Vec::new()));
    let first = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::NoReply),
        RecordingExecutor { started: calls.clone(), result: Mutex::new(VecDeque::new()) },
        limited_queue(),
        OutboxWorkerSettings {
            worker: OutboxWorkerId::new(1),
            lease_for: Duration::from_secs(30),
            ..Default::default()
        },
    );
    let (result, ()) =
        tokio::join!(tokio::time::timeout(Duration::from_secs(180), first.run_once()), async {
            tokio::time::sleep(Duration::from_secs(65)).await;
            assert!(inner
                .claim_due(
                    OutboxWorkerId::new(2),
                    outbox_wall_now(),
                    Duration::from_secs(30),
                    NonZeroUsize::new(1).unwrap()
                )
                .await
                .unwrap()
                .is_empty());
        });
    let snap = inner.get(id).unwrap().unwrap();
    let count = calls.lock().unwrap().len();
    assert!(
        matches!(result, Ok(Err(OutboxWorkerError::InvalidLeaseDuration))),
        "waiting 180s for a 30s lease; status={:?}, attempts={}, calls={count}",
        snap.status,
        snap.attempt
    );
    assert_eq!(count, 0);
    assert_eq!(snap.attempt, 1);
    assert_eq!(snap.status, OutboxStatus::Failed(OutboxFailureKind::Exhausted));
}

// Contract: a missing renewal acknowledgement must not leave the worker
// waiting forever. Before execution, no side effect or scheduler charge is
// allowed. After execution starts, cancellation is ambiguous, not success.
// A pending terminal mutation is not repeated to resolve uncertainty.
#[tokio::test(start_paused = true)]
async fn missing_periodic_ack_while_begin_pending_is_bounded() {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) = inner.enqueue(request("pending-begin")).await.unwrap()
    else {
        unreachable!()
    };
    let calls = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let queue = limited_queue();
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::HungBeginAndRenew),
        InvocationCounter(calls.clone()),
        queue.clone(),
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    let start = tokio::time::Instant::now();
    let result = tokio::time::timeout(Duration::from_secs(70), worker.run_once()).await;
    assert!(matches!(result, Ok(Err(_))), "periodic renewal must have a bounded error: {result:?}");
    assert!(start.elapsed() <= Duration::from_secs(41));
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 0);
    assert_eq!(inner.get(id).unwrap().unwrap().attempt, 0);
    let _permit = tokio::time::timeout(Duration::from_secs(1), queue.handle().acquire(metadata()))
        .await
        .unwrap()
        .unwrap();
}

#[tokio::test(start_paused = true)]
async fn missing_periodic_ack_while_executor_pending_is_bounded() {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) =
        inner.enqueue(request("pending-execution")).await.unwrap()
    else {
        unreachable!()
    };
    let started = Arc::new(tokio::sync::Notify::new());
    let queue = limited_queue();
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::RenewAck),
        BlockingExecutor {
            started: started.clone(),
            release: Arc::new(tokio::sync::Notify::new()),
        },
        queue.clone(),
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    let start = tokio::time::Instant::now();
    let result = tokio::time::timeout(Duration::from_secs(70), worker.run_once()).await;
    assert!(matches!(result, Ok(Err(_))), "periodic renewal must have a bounded error: {result:?}");
    assert!(start.elapsed() <= Duration::from_secs(41));
    assert!(tokio::time::timeout(Duration::from_secs(1), started.notified()).await.is_ok());
    let state = inner.get(id).unwrap().unwrap();
    assert_eq!(state.attempt, 1);
    assert_eq!(state.status, OutboxStatus::Claimed);
    assert!(
        tokio::time::timeout(Duration::from_secs(1), queue.handle().acquire(metadata()))
            .await
            .is_err(),
        "started charge was refunded"
    );
}

#[tokio::test(start_paused = true)]
async fn missing_periodic_ack_while_terminal_pending_is_bounded() {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) =
        inner.enqueue(request("pending-terminal")).await.unwrap()
    else {
        unreachable!()
    };
    let calls = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::HungTerminalAndRenew),
        InvocationCounter(calls.clone()),
        limited_queue(),
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    let result = tokio::time::timeout(Duration::from_secs(70), worker.run_once()).await;
    assert!(matches!(result, Ok(Err(_))), "periodic renewal must have a bounded error: {result:?}");
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 1);
    assert_eq!(worker.store().terminal_calls.load(std::sync::atomic::Ordering::SeqCst), 1);
    let state = inner.get(id).unwrap().unwrap();
    assert_eq!(state.attempt, 1);
    assert_eq!(state.status, OutboxStatus::Claimed);
}

#[tokio::test(start_paused = true)]
async fn missing_periodic_ack_while_scheduler_waits_is_bounded() {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) =
        inner.enqueue(request("pending-scheduler")).await.unwrap()
    else {
        unreachable!()
    };
    let calls = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let queue = limited_queue_with_window(Duration::from_secs(600));
    let mut previous = queue.handle().acquire(metadata()).await.unwrap();
    previous.start();
    previous.complete_and_await(OutboundCompletion::Success).await;
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::RenewAck),
        InvocationCounter(calls.clone()),
        queue,
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    let start = tokio::time::Instant::now();
    let result = tokio::time::timeout(Duration::from_secs(70), worker.run_once()).await;
    assert!(matches!(result, Ok(Err(_))), "periodic renewal must have a bounded error: {result:?}");
    assert!(start.elapsed() <= Duration::from_secs(41));
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 0);
    assert_eq!(inner.get(id).unwrap().unwrap().attempt, 0);
    assert_eq!(worker.store().cancelled_renewals.load(std::sync::atomic::Ordering::SeqCst), 1);
}

// The scheduler charge is refundable before any durable attempt or executor
// starts, even if the actor has already delivered a grant into the channel.
#[tokio::test(start_paused = true)]
async fn cancelling_worker_after_buffered_grant_refunds_without_start() {
    for with_lane in [false, true] {
        let inner = InMemoryOutboxStore::new();
        let OutboxEnqueueResult::Inserted(id) = inner.enqueue(request("buffered")).await.unwrap()
        else {
            unreachable!()
        };
        let started = Arc::new(Mutex::new(Vec::new()));
        let queue = limited_queue();
        let handle = queue.handle();
        let settings = OutboxWorkerSettings {
            lease_for: Duration::from_secs(30),
            lane: with_lane.then(|| handle.serial_lane()),
            ..Default::default()
        };
        let worker = OutboundOutbox::new(
            inner.clone(),
            RecordingExecutor { started: started.clone(), result: Mutex::new(VecDeque::new()) },
            queue.clone(),
            settings,
        );
        let mut running = Box::pin(worker.run_once());
        assert!(futures::poll!(&mut running).is_pending());
        // Do not poll the worker again. The snapshot proves the actor has
        // granted the slot, not merely that the future returned Pending.
        let mut granted = false;
        for _ in 0..32 {
            let snap = handle.snapshot().await.unwrap();
            if snap.in_flight == 1 {
                granted = true;
                break;
            }
            tokio::task::yield_now().await;
        }
        assert!(granted, "worker never received a buffered grant");
        assert_eq!(inner.get(id).unwrap().unwrap().attempt, 0);
        assert!(started.lock().unwrap().is_empty());
        drop(running);
        let start = tokio::time::Instant::now();
        let permit = tokio::time::timeout(Duration::from_secs(1), handle.acquire(metadata()))
            .await
            .expect("pre-executor cancellation must refund grant")
            .unwrap();
        assert!(start.elapsed() < Duration::from_secs(1));
        assert!(started.lock().unwrap().is_empty());
        permit.complete(OutboundCompletion::NoRequest);
    }
}

// A renewal ACK is evidence of a past write, not proof it remains live at
// observation. Poll the actual heartbeat at either side of the deadline;
// Tokio may choose the inner future when both it and timeout are ready.
#[tokio::test(start_paused = true)]
async fn renewal_ack_at_or_after_deadline_is_not_adopted() {
    for (lag, expected) in [(29, true), (30, false), (31, false)] {
        let _clock = PausedOutboxWallClock::start();
        let inner = InMemoryOutboxStore::new();
        let OutboxEnqueueResult::Inserted(id) =
            inner.enqueue(request("renew-deadline")).await.unwrap()
        else {
            unreachable!()
        };
        let started_at = tokio::time::Instant::now();
        let lease = inner
            .claim_due(
                OutboxWorkerId::new(1),
                outbox_wall_now(),
                Duration::from_secs(30),
                NonZeroUsize::new(1).unwrap(),
            )
            .await
            .unwrap()
            .pop()
            .unwrap()
            .lease;
        let store = Arc::new(TestStore::new(inner.clone(), Scenario::AckLag(lag)));
        let mut heartbeat =
            LeaseHeartbeat::new(store, id, lease, Duration::from_secs(30), started_at).unwrap();
        tokio::time::advance(Duration::from_secs(1)).await;
        let result = heartbeat.renew().await;
        assert_eq!(result.is_ok(), expected, "ack lag {lag}: {result:?}");
        if expected {
            assert!(heartbeat.lease().until > lease.until);
            assert!(heartbeat.before_local_deadline());
        } else {
            assert_eq!(
                heartbeat.lease().until,
                lease.until,
                "expired ACK must not update snapshot"
            );
        }
    }
}

// Frozen independent LeaseProtocol: receipt at the new deadline is expired,
// receipt before it is live; do not infer freshness from the historical write.
#[expect(
    clippy::print_stdout,
    reason = "CI captures the independent model trace emitted by this test"
)]
#[tokio::test(start_paused = true)]
async fn independent_lease_ack_boundary_scale_matrix() {
    let mut traces = 0;
    for row in include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/async-protocol-traces.tsv"
    ))
    .lines()
    .filter(|x| x.starts_with("lease_ack\t"))
    {
        let cols: Vec<_> = row.split('\t').collect();
        assert_eq!(cols.len(), 4);
        let ttl: u64 = cols[1].parse().unwrap();
        let lag: u64 = cols[2].parse().unwrap();
        let expected = match cols[3] {
            "0" => false,
            "1" => true,
            _ => panic!("invalid model boolean"),
        };
        let _clock = PausedOutboxWallClock::start();
        let inner = InMemoryOutboxStore::new();
        let OutboxEnqueueResult::Inserted(id) =
            inner.enqueue(request("independent-deadline")).await.unwrap()
        else {
            unreachable!()
        };
        let started_at = tokio::time::Instant::now();
        let duration = Duration::from_secs(ttl);
        let lease = inner
            .claim_due(
                OutboxWorkerId::new(1),
                outbox_wall_now(),
                duration,
                NonZeroUsize::new(1).unwrap(),
            )
            .await
            .unwrap()
            .pop()
            .unwrap()
            .lease;
        let store = Arc::new(TestStore::new(inner.clone(), Scenario::AckLag(lag)));
        let mut heartbeat = LeaseHeartbeat::new(store, id, lease, duration, started_at).unwrap();
        tokio::time::advance(Duration::from_secs(1)).await;
        let result = heartbeat.renew().await;
        assert_eq!(
            result.is_ok(),
            expected,
            "independent lease deadline TTL={ttl} lag={lag}: {result:?}"
        );
        if expected {
            assert!(heartbeat.lease().until > lease.until);
            assert!(heartbeat.before_local_deadline());
        } else {
            assert_eq!(heartbeat.lease().until, lease.until);
        }
        // Keep ordinary parallel libtest result rows separate from trace output.
        println!("TRACE {row}");
        traces += 1;
    }
    assert_eq!(traces, 29);
    println!("independent lease ACK boundary traces: {traces}");
}

#[expect(
    clippy::print_stdout,
    reason = "CI captures the independent model trace emitted by this test"
)]
#[tokio::test(start_paused = true)]
async fn independent_lease_heartbeat_scheduling_matrix() {
    let mut count = 0;
    for row in include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/async-protocol-traces.tsv"
    ))
    .lines()
    .filter(|x| x.starts_with("lease_heartbeat\t"))
    {
        let cols: Vec<_> = row.split('\t').collect();
        assert_eq!(cols.len(), 4);
        assert_eq!(cols[1], "30");
        assert_eq!(cols[3], "1");
        check_renewal_schedule(cols[2].parse().unwrap()).await;
        println!("TRACE {row}");
        count += 1;
    }
    assert_eq!(count, 13);
    println!("independent lease heartbeat scheduling traces: {count}");
}

// Independent contract: a locally confirmed lease permits polls only before
// its expiry; an in-flight renewal is not yet confirmation. A successful,
// fresh acknowledgement resumes the *same* local executor future; no reply
// does not. These probes only record a synthetic timestamp, never I/O.
struct ExecutorProgressProbe {
    ready_after: Duration,
    progress: Arc<Mutex<Vec<tokio::time::Instant>>>,
}

impl OutboxExecutor for ExecutorProgressProbe {
    fn execute(
        &self,
        _request: ClaimedOutboxRequest,
    ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
        Box::pin(async move {
            tokio::time::sleep(self.ready_after).await;
            self.progress.lock().unwrap().push(tokio::time::Instant::now());
            Ok(())
        })
    }
}

async fn check_executor_poll_contract(fault: Scenario, ready_at: u64, completion_at: Option<u64>) {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) =
        inner.enqueue(request("executor-progress-contract")).await.unwrap()
    else {
        unreachable!()
    };
    let progress = Arc::new(Mutex::new(Vec::new()));
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), fault),
        ExecutorProgressProbe {
            ready_after: Duration::from_secs(ready_at),
            progress: progress.clone(),
        },
        limited_queue(),
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    let started = tokio::time::Instant::now();
    let result = tokio::time::timeout(Duration::from_secs(60), worker.run_once()).await.unwrap();
    let observed = progress.lock().unwrap();
    if let Some(expected) = completion_at {
        assert_eq!(result.unwrap(), 1);
        assert_eq!(observed.len(), 1);
        let elapsed = observed[0].duration_since(started);
        assert!(elapsed >= Duration::from_secs(expected), "progress too early: {elapsed:?}");
        assert!(
            elapsed < Duration::from_secs(expected + 1),
            "progress unexpectedly delayed: {elapsed:?}"
        );
        assert_eq!(inner.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
    } else {
        assert!(matches!(result, Err(OutboxWorkerError::InvalidLeaseDuration)));
        assert!(observed.is_empty(), "progress without locally confirmed lease");
        assert_ne!(inner.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
    }
}

#[tokio::test(start_paused = true)]
async fn executor_poll_waits_for_fresh_lease_ack() {
    // The first renewal is requested at 10 and acknowledged at 32.
    // The prior confirmation expires at 30. Readiness before 30 is
    // unaffected; equality and subsequent readiness must await the ACK.
    for (ready, expected) in [(29, 29), (30, 32), (31, 32), (32, 32), (33, 33)] {
        check_executor_poll_contract(Scenario::AckLag(22), ready, Some(expected)).await;
    }
}

#[tokio::test(start_paused = true)]
async fn executor_poll_stays_paused_without_renewal_ack() {
    for ready in [30, 31, 39] {
        check_executor_poll_contract(Scenario::RenewAck, ready, None).await;
    }
    // Before expiry the same in-flight renewal need not stall progress.
    check_executor_poll_contract(Scenario::RenewAck, 29, Some(29)).await;
}

#[tokio::test(start_paused = true)]
async fn executor_poll_with_timely_renewal_preserves_progress() {
    for ready in [29, 30, 31] {
        check_executor_poll_contract(Scenario::AckLag(2), ready, Some(ready)).await;
    }
}

// Retain the registered waker so the wall rollback case delivers a second
// genuine wake even though the executor's earlier eligible wake was refused.
// Otherwise FuturesUnordered could leave the test silently unpolled.
struct ExecutorWakeProbe {
    ready: Arc<std::sync::atomic::AtomicBool>,
    waker: Arc<Mutex<Option<std::task::Waker>>>,
    progress: Arc<Mutex<Vec<tokio::time::Instant>>>,
}

impl OutboxExecutor for ExecutorWakeProbe {
    fn execute(
        &self,
        _request: ClaimedOutboxRequest,
    ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
        Box::pin(std::future::poll_fn(|cx| {
            *self.waker.lock().unwrap() = Some(cx.waker().clone());
            if self.ready.load(std::sync::atomic::Ordering::SeqCst) {
                self.progress.lock().unwrap().push(tokio::time::Instant::now());
                std::task::Poll::Ready(Ok(()))
            } else {
                std::task::Poll::Pending
            }
        }))
    }
}

fn wake_executor_probe(waker: &Mutex<Option<std::task::Waker>>) {
    let wake = waker.lock().unwrap().clone().expect("executor never registered a waker");
    wake.wake();
}

// The two clocks are independent inputs to the contract. Deliberately
// advance only one to expiry; a live reading of the other is insufficient.
async fn check_executor_poll_independent_clocks(wall_only: bool) {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) =
        inner.enqueue(request("executor-progress-clock-contract")).await.unwrap()
    else {
        unreachable!()
    };
    let progress = Arc::new(Mutex::new(Vec::new()));
    let ready = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let waker = Arc::new(Mutex::new(None));
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), Scenario::RenewAck),
        ExecutorWakeProbe {
            ready: ready.clone(),
            waker: waker.clone(),
            progress: progress.clone(),
        },
        limited_queue(),
        OutboxWorkerSettings { lease_for: Duration::from_secs(30), ..Default::default() },
    );
    let (result, ()) =
        tokio::join!(tokio::time::timeout(Duration::from_secs(60), worker.run_once()), async {
            if wall_only {
                tokio::time::sleep(Duration::from_secs(12)).await;
                // Wall expiry is observed while elapsed time remains live.
                PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                    clock.set(Some((
                        SystemTime::UNIX_EPOCH + Duration::from_secs(131),
                        tokio::time::Instant::now(),
                    )));
                });
                ready.store(true, std::sync::atomic::Ordering::SeqCst);
                wake_executor_probe(&waker);
                tokio::time::sleep(Duration::from_secs(2)).await;
                assert!(progress.lock().unwrap().is_empty(), "wall expiry allowed progress");
                // A rollback is not an acknowledgement; poll eligibility
                // remains closed even while both clock samples appear live.
                PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                    clock.set(Some((
                        SystemTime::UNIX_EPOCH + Duration::from_secs(110),
                        tokio::time::Instant::now(),
                    )));
                });
                wake_executor_probe(&waker);
                tokio::task::yield_now().await;
                tokio::time::sleep(Duration::from_secs(2)).await;
                assert!(progress.lock().unwrap().is_empty(), "rollback reopened executor");
            } else {
                tokio::time::sleep(Duration::from_secs(29)).await;
                // Wall remains live while local elapsed time reaches expiry.
                PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                    clock.set(Some((
                        SystemTime::UNIX_EPOCH + Duration::from_secs(100),
                        tokio::time::Instant::now(),
                    )));
                });
                tokio::time::sleep(Duration::from_secs(2)).await;
                ready.store(true, std::sync::atomic::Ordering::SeqCst);
                wake_executor_probe(&waker);
                tokio::time::sleep(Duration::from_secs(1)).await;
                assert!(progress.lock().unwrap().is_empty(), "elapsed expiry allowed progress");
            }
        },);
    assert!(matches!(result, Ok(Err(OutboxWorkerError::InvalidLeaseDuration))));
    assert!(progress.lock().unwrap().is_empty());
    assert_ne!(inner.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
}

#[tokio::test(start_paused = true)]
async fn executor_poll_wall_expiry_and_rollback_need_fresh_ack() {
    check_executor_poll_independent_clocks(true).await;
}

#[tokio::test(start_paused = true)]
async fn executor_poll_elapsed_expiry_with_live_wall_needs_fresh_ack() {
    check_executor_poll_independent_clocks(false).await;
}

// Independent ExecutorPollingContract/LeaseContinuation observer. Every entry
// into the ACTUAL supplied executor future is recorded before its readiness
// branch (including Pending). Waking it or committing a renewal is not a poll
// observation or a lease confirmation. The journal is test-only and contains
// synthetic timestamps and lease identity, never request bodies.
struct PollContractDrop(PollContractJournal);

impl Drop for PollContractDrop {
    fn drop(&mut self) {
        record_poll_contract(&self.0, PollContractEvent::Dropped);
    }
}

struct JournaledExecutor {
    ready: Arc<std::sync::atomic::AtomicBool>,
    waker: Arc<Mutex<Option<std::task::Waker>>>,
    journal: PollContractJournal,
}

impl OutboxExecutor for JournaledExecutor {
    fn execute(
        &self,
        request: ClaimedOutboxRequest,
    ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
        record_poll_contract(&self.journal, PollContractEvent::Created(request.lease));
        let drop_guard = PollContractDrop(self.journal.clone());
        Box::pin(std::future::poll_fn(move |cx| {
            let ready = self.ready.load(std::sync::atomic::Ordering::SeqCst);
            record_poll_contract(&drop_guard.0, PollContractEvent::PollEntry { ready });
            *self.waker.lock().unwrap() = Some(cx.waker().clone());
            if ready {
                std::task::Poll::Ready(Ok(()))
            } else {
                std::task::Poll::Pending
            }
        }))
    }
}

fn gate_attempt_count(journal: &PollContractJournal) -> usize {
    journal
        .lock()
        .unwrap()
        .iter()
        .filter(|entry| matches!(entry.event, PollContractEvent::GateDecision { .. }))
        .count()
}

fn actual_poll_count(journal: &PollContractJournal) -> usize {
    journal
        .lock()
        .unwrap()
        .iter()
        .filter(|entry| matches!(entry.event, PollContractEvent::PollEntry { .. }))
        .count()
}

async fn demand_executor_poll(
    journal: &PollContractJournal,
    waker: &Mutex<Option<std::task::Waker>>,
    should_poll: bool,
    label: &'static str,
) {
    let before = actual_poll_count(journal);
    let gates_before = gate_attempt_count(journal);
    record_poll_contract(journal, PollContractEvent::WakeDemand);
    // Retain a genuine registered Waker even if the gate previously refused it.
    wake_executor_probe(waker);
    tokio::task::yield_now().await;
    // Under the existing paused current-thread runtime this timer gives
    // runnable work a chance to process the wake before the next checkpoint.
    tokio::time::sleep(Duration::from_millis(1)).await;
    let after = actual_poll_count(journal);
    assert_eq!(
        after > before,
        should_poll,
        "{label}: actual Pending/Ready poll on demanded wake violated contract"
    );
    // No executor poll alone is insufficient: the worker must actually
    // have evaluated admission while this live checkpoint was active.
    assert!(
        gate_attempt_count(journal) > gates_before,
        "{label}: no executor gate decision observed on demanded wake"
    );
    record_checkpoint(journal, label, gates_before, before);
}

async fn assert_terminal_executor(
    journal: &PollContractJournal,
    waker: &Mutex<Option<std::task::Waker>>,
    label: &'static str,
) {
    assert!(
        journal
            .lock()
            .unwrap()
            .iter()
            .any(|entry| matches!(entry.event, PollContractEvent::Dropped)),
        "{label}: executor future not observed dropped at terminal checkpoint"
    );
    // A stale wake is a negative control, never a requirement that a
    // completed worker still evaluates admission.
    let gates_before = gate_attempt_count(journal);
    let polls_before = actual_poll_count(journal);
    wake_executor_probe(waker);
    tokio::task::yield_now().await;
    tokio::time::sleep(Duration::from_millis(1)).await;
    assert_eq!(actual_poll_count(journal), polls_before, "{label}: terminal executor polled again");
    assert_eq!(gate_attempt_count(journal), gates_before, "{label}: terminal gate evaluated again");
    record_checkpoint(journal, label, gates_before, polls_before);
}

fn record_checkpoint(
    journal: &PollContractJournal,
    label: &'static str,
    gates_before: usize,
    polls_before: usize,
) {
    let gate_attempted = gate_attempt_count(journal) > gates_before;
    let polled = actual_poll_count(journal) > polls_before;
    let entries = journal.lock().unwrap();
    let allowed = entries
        .iter()
        .filter_map(|entry| match entry.event {
            PollContractEvent::GateDecision { allowed } => Some(allowed),
            _ => None,
        })
        .skip(gates_before)
        .any(|allowed| allowed);
    let ready_polled = entries
        .iter()
        .filter_map(|entry| match entry.event {
            PollContractEvent::PollEntry { ready } => Some(ready),
            _ => None,
        })
        .skip(polls_before)
        .any(|ready| ready);
    let dropped = entries.iter().any(|entry| matches!(entry.event, PollContractEvent::Dropped));
    let committed =
        entries.iter().any(|entry| matches!(entry.event, PollContractEvent::RenewalCommitted(_)));
    let replied =
        entries.iter().any(|entry| matches!(entry.event, PollContractEvent::RenewalReply(_)));
    let rejected =
        entries.iter().any(|entry| matches!(entry.event, PollContractEvent::RenewalRejected));
    drop(entries);
    record_poll_contract(
        journal,
        PollContractEvent::Checkpoint {
            label,
            gate_attempted,
            polled,
            dropped,
            allowed,
            ready_polled,
            committed,
            replied,
            rejected,
        },
    );
}

// Replay the independent transition rules against the externally observed
// request/commit/reply journal. In particular a store mutation is not a
// new locally confirmed interval until a valid receipt; renewals keep the
// worker/token fence but create distinct local confirmation epochs.
fn assert_poll_contract_trace(
    journal: &PollContractJournal,
    ttl: Duration,
    expected_ready: bool,
    expected_invalid_reply: bool,
    expect_no_reply: bool,
    expected_store_rejection: bool,
) {
    let entries = journal.lock().unwrap();
    let mut origin = None;
    let mut confirmed = None::<OutboxLease>;
    let mut request = None::<(tokio::time::Instant, OutboxLease, SystemTime)>;
    let mut committed = None::<OutboxLease>;
    let mut open = false;
    let mut epoch = 0;
    let mut polled_epochs = Vec::new();
    let mut created = 0;
    let mut dropped = 0;
    let mut ready_polls = 0;
    let mut pending_polls = 0;
    let mut valid_replies = 0;
    let mut invalid_replies = 0;
    let mut store_rejections = 0;
    let mut commits = 0;
    let mut awaiting_poll = false;

    for entry in entries.iter() {
        if awaiting_poll {
            assert!(
                matches!(entry.event, PollContractEvent::PollEntry { .. }),
                "allowed gate did not immediately poll the same executor"
            );
        }
        match entry.event {
            PollContractEvent::ClaimRequest => {
                assert!(origin.replace(entry.at).is_none(), "one synthetic claim");
            }
            PollContractEvent::Created(lease) => {
                created += 1;
                assert_eq!(created, 1, "same future must survive confirmation changes");
                assert!(origin.is_some());
                confirmed = Some(lease);
                open = true;
                epoch = 1;
            }
            PollContractEvent::RenewalRequest(previous, requested_until) => {
                assert_eq!(Some(previous), confirmed, "request uses last observed confirmation");
                request = Some((entry.at, previous, requested_until));
                committed = None;
            }
            PollContractEvent::RenewalCommitted(lease) => {
                let (_, previous, until) = request.expect("commit without request");
                assert_eq!((lease.worker, lease.token), (previous.worker, previous.token));
                assert!(lease.until >= previous.until);
                assert!(lease.until >= until);
                committed = Some(lease);
                commits += 1;
                // No local permission changes on commit.
            }
            PollContractEvent::RenewalReply(lease) => {
                let (requested_at, previous, _) = request.take().expect("reply without request");
                let authentic = committed == Some(lease)
                    && (lease.worker, lease.token) == (previous.worker, previous.token);
                let live = entry.wall < lease.until && entry.at.duration_since(requested_at) < ttl;
                if authentic && live {
                    confirmed = Some(lease);
                    origin = Some(requested_at);
                    open = true;
                    epoch += 1;
                    valid_replies += 1;
                } else {
                    open = false;
                    invalid_replies += 1;
                }
            }
            PollContractEvent::RenewalRejected => {
                assert!(request.take().is_some(), "rejection without request");
                open = false;
                store_rejections += 1;
            }
            PollContractEvent::WakeDemand | PollContractEvent::Checkpoint { .. } => {
                // A wake is neither an admission attempt nor a receipt.
            }
            PollContractEvent::GateDecision { allowed } => {
                assert_eq!(dropped + ready_polls, 0, "terminal executor gate evaluated again");
                let live = confirmed.is_some_and(|lease| entry.wall < lease.until)
                    && origin.is_some_and(|started| entry.at.duration_since(started) < ttl);
                open &= live;
                assert_eq!(
                    allowed, open,
                    "gate decision disagrees with independently confirmed live window"
                );
                awaiting_poll = open;
            }
            PollContractEvent::PollEntry { ready } => {
                assert_eq!(dropped + ready_polls, 0, "terminal future polled again");
                assert!(awaiting_poll, "actual executor poll without an allowed gate decision");
                awaiting_poll = false;
                polled_epochs.push(epoch);
                if ready {
                    ready_polls += 1;
                } else {
                    pending_polls += 1;
                }
            }
            PollContractEvent::Dropped => {
                dropped += 1;
                assert_eq!(dropped, 1);
            }
        }
    }

    assert!(!awaiting_poll, "allowed gate missing its executor poll");
    assert_eq!(created, 1);
    assert_eq!(dropped, 1);
    assert!(pending_polls > 0);
    assert_eq!(ready_polls, usize::from(expected_ready));
    assert!(polled_epochs.contains(&1));
    if expected_ready {
        assert!(valid_replies > 0, "missing fresh acknowledgement");
        assert!(polled_epochs.contains(&2), "same future never polled in renewed interval");
    } else {
        assert_eq!(valid_replies, 0);
        assert!(polled_epochs.iter().all(|epoch| *epoch == 1));
    }
    assert_eq!(invalid_replies, usize::from(expected_invalid_reply));
    assert_eq!(store_rejections, usize::from(expected_store_rejection));
    if expect_no_reply {
        assert!(commits > 0, "missing-ACK control must commit renewal");
        assert!(request.is_some(), "missing-ACK control unexpectedly received a reply");
    }
}

#[derive(Clone, Copy)]
enum PollContractCase {
    Elapsed,
    Wall,
    WallEqual,
    Rejected,
}

async fn check_actual_executor_poll_entries(
    fault: Scenario,
    case: PollContractCase,
) -> Vec<serde_json::Value> {
    let _clock = PausedOutboxWallClock::start();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) =
        inner.enqueue(request("all-executor-poll-entries")).await.unwrap()
    else {
        unreachable!()
    };
    let journal = Arc::new(Mutex::new(Vec::new()));
    let ready = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let waker = Arc::new(Mutex::new(None));
    let ttl = Duration::from_secs(30);
    let worker = OutboundOutbox::new(
        TestStore::new(inner.clone(), fault).with_poll_contract(journal.clone()),
        JournaledExecutor { ready: ready.clone(), waker: waker.clone(), journal: journal.clone() },
        limited_queue(),
        OutboxWorkerSettings { lease_for: ttl, ..Default::default() },
    );
    let started = tokio::time::Instant::now();
    let fresh = matches!(fault, Scenario::AckLag(22));
    let rejected = matches!(case, PollContractCase::Rejected);
    let gate_journal = journal.clone();
    let observed_worker = EXECUTOR_GATE_OBSERVER.scope(
        Box::new(move |allowed| {
            record_poll_contract(&gate_journal, PollContractEvent::GateDecision { allowed });
        }),
        worker.run_once(),
    );
    let (result, ()) =
        tokio::join!(tokio::time::timeout(Duration::from_secs(60), observed_worker), async {
            let at = |seconds| tokio::time::sleep_until(started + Duration::from_secs(seconds));
            at(1).await;
            demand_executor_poll(&journal, &waker, true, "initial pending future").await;
            if rejected {
                // The first renewal is requested at t=10 and immediately
                // returns an invalid fence or store rejection, not a grant.
                at(11).await;
                ready.store(true, std::sync::atomic::Ordering::SeqCst);
                assert_terminal_executor(&journal, &waker, "rejected receipt is terminal").await;
                return;
            }

            at(11).await;
            demand_executor_poll(&journal, &waker, true, "committed but unacknowledged renewal")
                .await;
            match case {
                PollContractCase::Elapsed => {
                    // Wall time remains live; equality at the original local
                    // elapsed deadline t=30 closes the interval independently.
                    at(29).await;
                    PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                        clock.set(Some((
                            SystemTime::UNIX_EPOCH + Duration::from_secs(100),
                            tokio::time::Instant::now(),
                        )));
                    });
                    demand_executor_poll(&journal, &waker, true, "elapsed just before expiry")
                        .await;
                    at(30).await;
                    demand_executor_poll(&journal, &waker, false, "elapsed-only exact expiry")
                        .await;
                    at(31).await;
                    demand_executor_poll(&journal, &waker, false, "elapsed-only after expiry")
                        .await;
                }
                PollContractCase::Wall | PollContractCase::WallEqual => {
                    at(12).await;
                    // Wall expiry is observed while the monotonic interval is
                    // still live, and the Pending future is genuinely woken.
                    PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                        clock.set(Some((
                            SystemTime::UNIX_EPOCH
                                + Duration::from_secs(
                                    if matches!(case, PollContractCase::WallEqual) {
                                        130
                                    } else {
                                        131
                                    },
                                ),
                            tokio::time::Instant::now(),
                        )));
                    });
                    demand_executor_poll(&journal, &waker, false, "wall-only expiry").await;
                    at(14).await;
                    PAUSED_OUTBOX_WALL_CLOCK.with(|clock| {
                        clock.set(Some((
                            SystemTime::UNIX_EPOCH + Duration::from_secs(110),
                            tokio::time::Instant::now(),
                        )));
                    });
                    demand_executor_poll(&journal, &waker, false, "wall rollback without receipt")
                        .await;
                    at(15).await;
                    demand_executor_poll(&journal, &waker, false, "rollback remains closed").await;
                }
                PollContractCase::Rejected => unreachable!(),
            }

            // Valid delayed receipt arrives at t=32. The missing ACK
            // control must remain closed even though the renewal committed.
            at(33).await;
            demand_executor_poll(&journal, &waker, fresh, "pending after receipt decision").await;
            at(34).await;
            ready.store(true, std::sync::atomic::Ordering::SeqCst);
            demand_executor_poll(&journal, &waker, fresh, "ready after receipt decision").await;
            at(41).await;
            assert_terminal_executor(&journal, &waker, "terminal or timed-out future").await;
        },);

    let result = result.expect("bounded synthetic run");
    if fresh {
        assert_eq!(result.unwrap(), 1);
        assert_eq!(inner.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
    } else {
        if fault == Scenario::WriteError {
            assert!(matches!(result, Err(OutboxWorkerError::Store(_))));
        } else {
            assert!(matches!(result, Err(OutboxWorkerError::InvalidLeaseDuration)));
        }
        assert_ne!(inner.get(id).unwrap().unwrap().status, OutboxStatus::Completed);
    }
    assert_poll_contract_trace(
        &journal,
        ttl,
        fresh,
        matches!(fault, Scenario::WrongRenewalOwner | Scenario::WrongRenewalToken),
        fault == Scenario::RenewAck,
        fault == Scenario::WriteError,
    );
    let checkpoints = journal
        .lock()
        .unwrap()
        .iter()
        .filter_map(|entry| match entry.event {
            PollContractEvent::Checkpoint {
                label,
                gate_attempted,
                polled,
                dropped,
                allowed,
                ready_polled,
                committed,
                replied,
                rejected,
            } => Some(serde_json::json!([
                label,
                gate_attempted,
                polled,
                dropped,
                allowed,
                ready_polled,
                committed,
                replied,
                rejected
            ])),
            _ => None,
        })
        .collect();
    checkpoints
}

#[tokio::test(start_paused = true)]
async fn positive_poll_interval_empty_worker_stops_at_shutdown_boundary() {
    // No zero-interval loop or resource pressure: one empty synthetic
    // store with a positive deadline and a finite shutdown horizon.
    let _clock = PausedOutboxWallClock::start();
    let journal = Arc::new(Mutex::new(Vec::new()));
    let store = TestStore::new(InMemoryOutboxStore::new(), Scenario::Normal)
        .with_poll_contract(journal.clone());
    let started = Arc::new(Mutex::new(Vec::new()));
    let executor =
        RecordingExecutor { started: started.clone(), result: Mutex::new(VecDeque::new()) };
    let worker = OutboundOutbox::new(
        store,
        executor,
        queue(),
        OutboxWorkerSettings { poll_interval: Duration::from_secs(2), ..Default::default() },
    );
    let origin = tokio::time::Instant::now();
    assert!(tokio::time::timeout(
        Duration::from_secs(6),
        worker.run_until(tokio::time::sleep(Duration::from_secs(5))),
    )
    .await
    .unwrap()
    .is_ok());
    let observations = journal.lock().unwrap();
    let claim_at: Vec<_> = observations
        .iter()
        .filter_map(|entry| {
            if matches!(entry.event, PollContractEvent::ClaimRequest) {
                Some(entry.at.duration_since(origin))
            } else {
                None
            }
        })
        .collect();
    assert_eq!(claim_at, vec![Duration::ZERO, Duration::from_secs(2), Duration::from_secs(4)]);
    assert_eq!(observations.len(), 3);
    assert_eq!(origin.elapsed(), Duration::from_secs(5));
    assert!(started.lock().unwrap().is_empty());
}

#[tokio::test(start_paused = true)]
async fn executor_every_poll_requires_live_confirmation_including_pending() {
    let _ =
        check_actual_executor_poll_entries(Scenario::AckLag(22), PollContractCase::Elapsed).await;
}

#[tokio::test(start_paused = true)]
async fn executor_every_poll_stays_closed_until_fresh_ack_and_terminal_is_absorbing() {
    let _ = check_actual_executor_poll_entries(Scenario::AckLag(22), PollContractCase::Wall).await;
    let _ = check_actual_executor_poll_entries(Scenario::RenewAck, PollContractCase::Wall).await;
    for fault in [Scenario::WrongRenewalOwner, Scenario::WrongRenewalToken, Scenario::WriteError] {
        let _ = check_actual_executor_poll_entries(fault, PollContractCase::Rejected).await;
    }
}

// The independent generator selects feasible cross-products of receipt and
// clock classes; the actual observer, not the fixture, writes the result.
#[expect(clippy::print_stdout, reason = "CI captures actual outbound class observations")]
#[tokio::test(start_paused = true)]
async fn independent_outbox_class_traces() {
    let mut count = 0;
    for line in include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/outbound-class-traces.jsonl"
    ))
    .lines()
    {
        let row: serde_json::Value = serde_json::from_str(line).unwrap();
        if row["domain"] != "outbox" {
            continue;
        }
        let id = row["id"].as_str().unwrap();
        let case = match row["inputs"][0].as_str().unwrap() {
            "elapsed" => PollContractCase::Elapsed,
            "wall" => PollContractCase::Wall,
            "wall_equal" => PollContractCase::WallEqual,
            "rejected" => PollContractCase::Rejected,
            other => panic!("unknown clock class {other}"),
        };
        let fault = match row["inputs"][1].as_str().unwrap() {
            "valid" => Scenario::AckLag(22),
            "missing" => Scenario::RenewAck,
            "wrong_owner" => Scenario::WrongRenewalOwner,
            "wrong_token" => Scenario::WrongRenewalToken,
            "store_error" => Scenario::WriteError,
            other => panic!("unknown receipt class {other}"),
        };
        let observed = check_actual_executor_poll_entries(fault, case).await;
        let observed = serde_json::to_value(observed).unwrap();
        assert_eq!(observed, row["expected"], "{id}: independent checkpoint trace");
        println!("CLASS_TRACE_RAW\toutbox\t{id}\t{}", serde_json::to_string(&observed).unwrap());
        count += 1;
    }
    assert_eq!(count, 9);
}
