use super::*;
use serde_json::{json, Value};

type LifecycleJournal = Arc<Mutex<Vec<Value>>>;
type LifecycleFences = Arc<Mutex<Vec<OutboxLease>>>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Cut {
    Ack,
    ClaimReceipt,
    BeginBeforeWrite,
    BeginAfterWrite,
    ExecutorPending,
    TerminalBeforeWrite,
    TerminalAfterWrite,
}

impl Cut {
    fn parse(value: &str) -> Self {
        match value {
            "terminal_ack" => Self::Ack,
            "claim_receipt_drop" => Self::ClaimReceipt,
            "begin_before_write_drop" => Self::BeginBeforeWrite,
            "begin_after_write_drop" => Self::BeginAfterWrite,
            "executor_pending_drop" => Self::ExecutorPending,
            "terminal_before_write_drop" => Self::TerminalBeforeWrite,
            "terminal_after_write_drop" => Self::TerminalAfterWrite,
            other => panic!("unknown lifecycle cut {other}"),
        }
    }
}

#[derive(Clone, Copy)]
enum Outcome {
    Success,
    Transient,
    RetryAfter,
    Permanent,
    Pending,
}

impl Outcome {
    fn parse(value: &str) -> Self {
        match value {
            "success" => Self::Success,
            "transient" => Self::Transient,
            "retry_after" => Self::RetryAfter,
            "permanent" => Self::Permanent,
            "pending" => Self::Pending,
            other => panic!("unknown mock outcome {other}"),
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Success => "success",
            Self::Transient => "transient",
            Self::RetryAfter => "retry_after",
            Self::Permanent => "permanent",
            Self::Pending => "pending",
        }
    }
}

fn record(journal: &LifecycleJournal, row: Value) {
    journal.lock().unwrap().push(row);
}

fn failure_label(failure: OutboxFailureKind) -> &'static str {
    match failure {
        OutboxFailureKind::Transient => "transient",
        OutboxFailureKind::RetryAfter => "retry_after",
        OutboxFailureKind::Permanent => "permanent",
        OutboxFailureKind::Exhausted => "exhausted",
        OutboxFailureKind::SchedulerUnavailable => "scheduler_unavailable",
    }
}

fn snapshot_value(snapshot: &OutboxSnapshot, epoch: SystemTime) -> Value {
    let status = match snapshot.status {
        OutboxStatus::Pending => "pending".to_owned(),
        OutboxStatus::Claimed => "claimed".to_owned(),
        OutboxStatus::Completed => "completed".to_owned(),
        OutboxStatus::Failed(kind) => format!("failed-{}", failure_label(kind)),
    };
    json!([
        status,
        snapshot.attempt,
        snapshot.claim_count,
        snapshot.available_at.duration_since(epoch).unwrap().as_secs(),
        snapshot.lease.map(|lease| lease.worker.get()),
        snapshot.lease.map(|lease| lease.until.duration_since(epoch).unwrap().as_secs()),
        snapshot.last_failure.map(failure_label)
    ])
}

// Held mock future is dropped by the caller's bounded timeout. The drop is
// actual evidence, not inferred from absence of another method invocation.
struct Suspended {
    journal: LifecycleJournal,
    phase: &'static str,
    event: &'static str,
}

impl Drop for Suspended {
    fn drop(&mut self) {
        record(&self.journal, json!([self.phase, self.event]));
    }
}

async fn suspend(journal: &LifecycleJournal, phase: &'static str, event: &'static str) {
    let _guard = Suspended { journal: journal.clone(), phase, event };
    std::future::pending::<()>().await;
}

struct LifecycleStore {
    inner: InMemoryOutboxStore,
    queue: OutboundQueue,
    id: OutboxId,
    epoch: SystemTime,
    phase: &'static str,
    cut: Cut,
    journal: LifecycleJournal,
    fences: LifecycleFences,
}

impl LifecycleStore {
    fn snapshot(&self) -> OutboxSnapshot {
        self.inner.get(self.id).unwrap().unwrap()
    }

    fn fenced(&self, id: OutboxId, lease: OutboxLease) {
        assert_eq!(id, self.id);
        assert!(self.snapshot().lease.is_some_and(|active| active.has_same_fence(lease)));
    }

    async fn terminal_before(&self, id: OutboxId, lease: OutboxLease, action: &str) {
        self.fenced(id, lease);
        // Actual actor state, after the worker's completion barrier, not a
        // locally fabricated "permit completed" marker.
        let queue = self.queue.handle().snapshot().await.unwrap();
        record(
            &self.journal,
            json!([
                self.phase,
                "terminal-request",
                action,
                queue.pending,
                queue.in_flight,
                snapshot_value(&self.snapshot(), self.epoch)
            ]),
        );
        if self.cut == Cut::TerminalBeforeWrite {
            suspend(&self.journal, self.phase, "terminal-drop").await;
        }
    }

    async fn terminal_after(&self, action: &str) {
        record(
            &self.journal,
            json!([
                self.phase,
                "terminal-write",
                action,
                snapshot_value(&self.snapshot(), self.epoch)
            ]),
        );
        if self.cut == Cut::TerminalAfterWrite {
            suspend(&self.journal, self.phase, "terminal-drop").await;
        }
        record(&self.journal, json!([self.phase, "terminal-reply"]));
    }
}

impl OutboxStore for LifecycleStore {
    type Error = InMemoryOutboxError;

    fn enqueue(
        &self,
        r: NewOutboxRequest,
    ) -> BoxFuture<'_, Result<OutboxEnqueueResult, Self::Error>> {
        self.inner.enqueue(r)
    }

    fn claim_due(
        &self,
        worker: OutboxWorkerId,
        now: SystemTime,
        lease_for: Duration,
        limit: NonZeroUsize,
    ) -> BoxFuture<'_, Result<Vec<ClaimedOutboxRequest>, Self::Error>> {
        Box::pin(async move {
            record(&self.journal, json!([self.phase, "claim-request"]));
            let claimed = self.inner.claim_due(worker, now, lease_for, limit).await?;
            if claimed.is_empty() {
                record(
                    &self.journal,
                    json!([
                        self.phase,
                        "claim-empty",
                        claimed.len(),
                        snapshot_value(&self.snapshot(), self.epoch)
                    ]),
                );
                return Ok(claimed);
            }
            assert_eq!(claimed.len(), 1);
            let request = &claimed[0];
            self.fenced(request.id, request.lease);
            assert_eq!(request.lease.worker, worker);
            let fresh_fence = {
                let mut fences = self.fences.lock().unwrap();
                let fresh = fences.iter().all(|previous| !previous.has_same_fence(request.lease));
                fences.push(request.lease);
                fresh
            };
            record(
                &self.journal,
                json!([
                    self.phase,
                    "claim-write",
                    snapshot_value(&self.snapshot(), self.epoch),
                    fresh_fence
                ]),
            );
            if self.cut == Cut::ClaimReceipt {
                suspend(&self.journal, self.phase, "claim-drop").await;
            }
            record(&self.journal, json!([self.phase, "claim-reply", claimed.len()]));
            Ok(claimed)
        })
    }

    fn renew_lease(
        &self,
        id: OutboxId,
        lease: OutboxLease,
        until: SystemTime,
    ) -> BoxFuture<'_, Result<OutboxLease, Self::Error>> {
        record(&self.journal, json!([self.phase, "unexpected-renew"]));
        self.inner.renew_lease(id, lease, until)
    }

    fn begin_attempt(
        &self,
        id: OutboxId,
        lease: OutboxLease,
    ) -> BoxFuture<'_, Result<OutboxAttemptStart, Self::Error>> {
        Box::pin(async move {
            self.fenced(id, lease);
            // Begin is after a real grant. One record, one owner, one permit;
            // this snapshot is an actual independent actor observation.
            let queue = self.queue.handle().snapshot().await.unwrap();
            record(
                &self.journal,
                json!([self.phase, "permit-at-begin", queue.pending, queue.in_flight]),
            );
            record(
                &self.journal,
                json!([self.phase, "begin-request", snapshot_value(&self.snapshot(), self.epoch)]),
            );
            if self.cut == Cut::BeginBeforeWrite {
                suspend(&self.journal, self.phase, "begin-drop").await;
            }
            let started = self.inner.begin_attempt(id, lease).await?;
            let label = match started {
                OutboxAttemptStart::Started { attempt } => {
                    assert_eq!(self.snapshot().attempt, attempt);
                    "started"
                }
                OutboxAttemptStart::Exhausted => "exhausted",
            };
            record(
                &self.journal,
                json!([
                    self.phase,
                    "begin-write",
                    label,
                    snapshot_value(&self.snapshot(), self.epoch)
                ]),
            );
            if self.cut == Cut::BeginAfterWrite {
                suspend(&self.journal, self.phase, "begin-drop").await;
            }
            record(&self.journal, json!([self.phase, "begin-reply"]));
            Ok(started)
        })
    }

    fn complete(
        &self,
        id: OutboxId,
        lease: OutboxLease,
        now: SystemTime,
    ) -> BoxFuture<'_, Result<(), Self::Error>> {
        Box::pin(async move {
            self.terminal_before(id, lease, "complete").await;
            self.inner.complete(id, lease, now).await?;
            self.terminal_after("complete").await;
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
            let action = format!("reschedule-{}", failure_label(retry.failure.kind));
            self.terminal_before(id, lease, &action).await;
            self.inner.reschedule(id, lease, retry).await?;
            self.terminal_after(&action).await;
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
            let action = format!("fail-{}", failure_label(failure.kind));
            self.terminal_before(id, lease, &action).await;
            self.inner.fail(id, lease, failure).await?;
            self.terminal_after(&action).await;
            Ok(())
        })
    }
}

struct LifecycleExecutor {
    inner: InMemoryOutboxStore,
    id: OutboxId,
    phase: &'static str,
    outcome: Outcome,
    journal: LifecycleJournal,
}

impl OutboxExecutor for LifecycleExecutor {
    fn execute(
        &self,
        request: ClaimedOutboxRequest,
    ) -> BoxFuture<'_, Result<(), OutboxExecutionError>> {
        assert_eq!(request.id, self.id);
        assert_eq!(request.payload, vec![1, 2, 3]);
        record(
            &self.journal,
            json!([
                self.phase,
                "executor-created",
                request.attempt,
                request.claim_count,
                request.lease.worker.get()
            ]),
        );
        Box::pin(async move {
            // Actual executor future entry, distinct from constructing it.
            let durable = self.inner.get(request.id).unwrap().unwrap();
            assert_eq!(durable.attempt, request.attempt);
            assert_eq!(durable.claim_count, request.claim_count);
            assert!(durable.lease.is_some_and(|active| active.has_same_fence(request.lease)));
            record(
                &self.journal,
                json!([
                    self.phase,
                    "executor-poll",
                    request.attempt,
                    request.claim_count,
                    request.lease.worker.get()
                ]),
            );
            if matches!(self.outcome, Outcome::Pending) {
                suspend(&self.journal, self.phase, "executor-drop").await;
            }
            record(&self.journal, json!([self.phase, "executor-result", self.outcome.label()]));
            match self.outcome {
                Outcome::Success => Ok(()),
                Outcome::Transient => Err(OutboxExecutionError::Transient),
                Outcome::RetryAfter => Err(OutboxExecutionError::RetryAfter {
                    scope: OutboundScope::Global,
                    duration: Duration::from_secs(5),
                }),
                Outcome::Permanent => Err(OutboxExecutionError::Permanent),
                Outcome::Pending => unreachable!(),
            }
        })
    }
}

fn lifecycle_queue() -> OutboundQueue {
    OutboundQueue::new_spawn(OutboundSettings {
        queue_capacity: 8,
        limits: crate::outbound::OutboundLimits {
            global: vec![WindowLimit::new(1, Duration::from_secs(60))],
            chat: vec![],
        },
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap()
}

async fn run_once(store: LifecycleStore, outcome: Outcome, worker: u64) {
    let executor = LifecycleExecutor {
        inner: store.inner.clone(),
        id: store.id,
        phase: store.phase,
        outcome,
        journal: store.journal.clone(),
    };
    let journal = store.journal.clone();
    let phase = store.phase;
    let queue = store.queue.clone();
    let runtime = OutboundOutbox::new(
        store,
        executor,
        queue,
        OutboxWorkerSettings {
            worker: OutboxWorkerId::new(worker),
            max_in_flight: NonZeroUsize::new(1).unwrap(),
            lease_for: Duration::from_secs(30),
            transient_backoff_base: Duration::from_secs(4),
            transient_backoff_max: Duration::from_secs(16),
            ..Default::default()
        },
    );
    let outcome = tokio::time::timeout(Duration::from_secs(1), runtime.run_once()).await;
    match outcome {
        Ok(Ok(processed)) => record(&journal, json!([phase, "run-result", "done", processed])),
        Err(_) => record(&journal, json!([phase, "run-result", "dropped", null])),
        Ok(Err(error)) => panic!("unexpected local worker error at {phase}: {error:?}"),
    }
}

// A different synthetic job probes remaining capacity after the first
// worker's permit dropped or completed. No request is sent by the probe.
async fn probe(queue: &OutboundQueue, journal: &LifecycleJournal, phase: &'static str) {
    let state = queue.handle().snapshot().await.unwrap();
    record(journal, json!([phase, "queue-after", state.pending, state.in_flight]));
    let acquired =
        tokio::time::timeout(Duration::from_secs(1), queue.handle().acquire(metadata())).await;
    let refunded = match acquired {
        Ok(Ok(permit)) => {
            permit.complete_and_await(OutboundCompletion::NoRequest).await;
            true
        }
        Err(_) => false,
        Ok(Err(error)) => panic!("unexpected local probe error: {error:?}"),
    };
    record(journal, json!([phase, "refund-probe", refunded]));
}

async fn lifecycle_trace(cut: Cut, outcome: Outcome, prior: u32, budget: u32) -> Vec<Value> {
    let _clock = PausedOutboxWallClock::start();
    let epoch = outbox_wall_now();
    let mono = tokio::time::Instant::now();
    let inner = InMemoryOutboxStore::new();
    let OutboxEnqueueResult::Inserted(id) = inner
        .enqueue(
            request("bounded-lifecycle")
                .with_available_at(epoch)
                .with_max_attempts(NonZeroU32::new(prior + budget).unwrap()),
        )
        .await
        .unwrap()
    else {
        unreachable!()
    };
    let journal = Arc::new(Mutex::new(Vec::new()));
    let fences = Arc::new(Mutex::new(Vec::<OutboxLease>::new()));

    // Seed a real historical attempt using only the ordinary store API.
    if prior == 1 {
        let seed = inner
            .claim_due(
                OutboxWorkerId::new(3),
                epoch,
                Duration::from_secs(30),
                NonZeroUsize::new(1).unwrap(),
            )
            .await
            .unwrap()
            .pop()
            .unwrap();
        fences.lock().unwrap().push(seed.lease);
        assert_eq!(
            inner.begin_attempt(id, seed.lease).await.unwrap(),
            OutboxAttemptStart::Started { attempt: 1 }
        );
        inner
            .reschedule(
                id,
                seed.lease,
                OutboxRetry {
                    available_at: epoch,
                    failure: OutboxFailure::new(OutboxFailureKind::Transient),
                },
            )
            .await
            .unwrap();
    }
    let snapshot = || inner.get(id).unwrap().unwrap();
    let store = |phase, cut, queue: &OutboundQueue| LifecycleStore {
        inner: inner.clone(),
        queue: queue.clone(),
        id,
        epoch,
        phase,
        cut,
        journal: journal.clone(),
        fences: fences.clone(),
    };
    record(&journal, json!(["initial", "snapshot", snapshot_value(&snapshot(), epoch)]));
    let first_queue = lifecycle_queue();
    run_once(store("first", cut, &first_queue), outcome, 1).await;
    let first = snapshot();
    let first_lease = *fences.lock().unwrap().last().unwrap();
    record(&journal, json!(["first", "snapshot", snapshot_value(&first, epoch)]));
    probe(&first_queue, &journal, "first").await;

    // Recovery uses a new worker's independent local queue, not a claim
    // that the first worker's local rate budget moves with durable records.
    let cutoff = match first.status {
        OutboxStatus::Pending => first.available_at.duration_since(epoch).unwrap().as_secs(),
        OutboxStatus::Claimed => {
            first.lease.unwrap().until.duration_since(epoch).unwrap().as_secs()
        }
        OutboxStatus::Completed | OutboxStatus::Failed(_) => 30,
    };
    let recovery_queue = lifecycle_queue();
    for (phase, tick) in [("before", cutoff - 1), ("recover", cutoff)] {
        assert!(tokio::time::Instant::now() <= mono + Duration::from_secs(tick));
        tokio::time::sleep_until(mono + Duration::from_secs(tick)).await;
        record(&journal, json!([phase, "time-cut", mono.elapsed().as_secs()]));
        run_once(store(phase, Cut::Ack, &recovery_queue), Outcome::Success, 2).await;
    }
    record(&journal, json!(["recover", "snapshot", snapshot_value(&snapshot(), epoch)]));
    probe(&recovery_queue, &journal, "recover").await;
    let stale = inner.complete(id, first_lease, outbox_wall_now()).await;
    record(
        &journal,
        json!([
            "final",
            "stale-fence-rejected",
            matches!(stale, Err(InMemoryOutboxError::LeaseMismatch { .. })),
            snapshot_value(&snapshot(), epoch)
        ]),
    );
    tokio::time::sleep_until(mono + Duration::from_secs(cutoff + 31)).await;
    record(&journal, json!(["after", "time-cut", mono.elapsed().as_secs()]));
    run_once(store("after", Cut::Ack, &recovery_queue), Outcome::Success, 2).await;
    record(&journal, json!(["final", "snapshot", snapshot_value(&snapshot(), epoch)]));
    let result = journal.lock().unwrap().clone();
    result
}

#[expect(clippy::print_stdout, reason = "captures actual bounded outbox lifecycle observations")]
#[tokio::test(start_paused = true)]
async fn independent_outbox_lifecycle_class_traces() {
    // Diagnostic-only exact ID selection; the CI verifier still requires
    // all 64 ordinary markers and rejects diagnostic output as evidence.
    let diagnostic = match std::env::var("TELORITE_OUTBOX_LIFECYCLE_DIAGNOSTIC_ID") {
        Ok(id) => Some(id),
        Err(std::env::VarError::NotPresent) => None,
        Err(error) => panic!("invalid diagnostic selector: {error}"),
    };
    let mut seen = std::collections::BTreeSet::new();
    let mut mismatches = Vec::new();
    let mut count = 0;
    for line in include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/outbox-lifecycle-traces-v2.jsonl"
    ))
    .lines()
    {
        let row: Value = serde_json::from_str(line).unwrap();
        assert_eq!(row["domain"], "outbox_lifecycle");
        let id = row["id"].as_str().unwrap();
        assert!(seen.insert(id.to_owned()), "duplicate fixture witness {id}");
        if diagnostic.as_deref().is_some_and(|selected| selected != id) {
            continue;
        }
        let input = row["inputs"].as_array().unwrap();
        let cut = Cut::parse(input[0].as_str().unwrap());
        let outcome = Outcome::parse(input[1].as_str().unwrap());
        let prior = u32::try_from(input[2].as_u64().unwrap()).unwrap();
        let budget = u32::try_from(input[3].as_u64().unwrap()).unwrap();
        let actual =
            serde_json::to_value(lifecycle_trace(cut, outcome, prior, budget).await).unwrap();
        // Preserve actual observations even when wrong, then reject at the
        // end so ordinary row mismatches do not hide later class witnesses.
        let marker = if diagnostic.is_some() {
            "OUTBOX_LIFECYCLE_DIAGNOSTIC_RAW"
        } else {
            "OUTBOX_LIFECYCLE_TRACE_RAW"
        };
        println!("{marker}\t{id}\t{}", serde_json::to_string(&actual).unwrap());
        if actual != row["expected"] {
            let got = actual.as_array().unwrap();
            let want = row["expected"].as_array().unwrap();
            let first =
                got.iter().zip(want).position(|(a, b)| a != b).unwrap_or(got.len().min(want.len()));
            mismatches.push(format!(
                "{id}: exact Outbox lifecycle trace at observation {first}: actual {:?}; expected \
                 {:?}",
                got.get(first),
                want.get(first)
            ));
        }
        count += 1;
    }
    assert_eq!(seen.len(), 64, "complete frozen fixture inventory");
    assert_eq!(
        count,
        if diagnostic.is_some() { 1 } else { 64 },
        "exact executed witness inventory"
    );
    assert!(mismatches.is_empty(), "{} mismatch(es):\n{}", mismatches.len(), mismatches.join("\n"));
}
