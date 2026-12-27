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
}

struct TestStore {
    inner: InMemoryOutboxStore,
    one_connection: tokio::sync::Mutex<()>,
    fault: Scenario,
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
        self.inner.claim_due(w, now, d, n)
    }

    fn renew_lease(
        &self,
        id: OutboxId,
        l: OutboxLease,
        until: SystemTime,
    ) -> BoxFuture<'_, Result<OutboxLease, Self::Error>> {
        Box::pin(async move {
            let _connection = self.one_connection.lock().await;
            if matches!(self.fault, Scenario::Lost | Scenario::Unknown | Scenario::WriteError) {
                return Err(InMemoryOutboxError::LeaseMismatch { id });
            }
            self.inner.renew_lease(id, l, until).await
        })
    }

    fn begin_attempt(
        &self,
        id: OutboxId,
        l: OutboxLease,
    ) -> BoxFuture<'_, Result<OutboxAttemptStart, Self::Error>> {
        if self.fault == Scenario::Lost {
            return Box::pin(std::future::pending());
        }
        if self.fault == Scenario::Begin {
            return Box::pin(async move { Err(InMemoryOutboxError::LeaseMismatch { id }) });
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
        Box::pin(async move {
            match self.fault {
                Scenario::Unknown => std::future::pending().await,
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
                    tokio::time::sleep(Duration::from_secs(20)).await;
                    Ok(())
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
    let store =
        TestStore { inner: inner.clone(), one_connection: tokio::sync::Mutex::new(()), fault };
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

#[tokio::test(start_paused = true)]
async fn one_connection_can_finish_commit() {
    check_transition(Scenario::Pool).await;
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
        let store = TestStore { inner, one_connection: tokio::sync::Mutex::new(()), fault };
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
