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
        DeliveryCertainty, DraftAbortError, DraftCommitError, DraftConfig, DraftFinishError,
        Drafter, DrafterAcquireError, DrafterBackend, DrafterCapabilities, DrafterErrorClass,
        DrafterErrorDisposition, DrafterErrorEvent, DrafterEvent, DrafterEventKind,
        DrafterMetricsCollector, DrafterMode, DrafterObserver, DrafterOperation,
        DrafterOutboundLimiter, DrafterPermit, DrafterPriority, DrafterRateLimitKey,
        DrafterRateLimitScope, DrafterRateLimiter, DrafterRequestClass, DrafterRequestContext,
        DrafterRequestError, PreviewAck,
    },
    outbound::{AgingPolicy, OutboundLimits, OutboundQueue, OutboundSettings},
    types::MessageId,
    ApiError, RequestError,
};

#[derive(Clone, Copy, Debug)]
enum Cleanup {
    Refused(DrafterAcquireError),
    AdmissionTimeout,
    BackendTimeout,
    Success,
}

#[derive(Default)]
struct Calls {
    primary_started: AtomicBool,
    cleanup_admission: AtomicUsize,
    cleanup_grants: AtomicUsize,
    backend_cleanup: AtomicUsize,
    cleanup_requests: AtomicUsize,
}

struct Limiter {
    outbound: DrafterOutboundLimiter,
    calls: Arc<Calls>,
    cleanup: Cleanup,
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
                Cleanup::BackendTimeout | Cleanup::Success => {}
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

struct Backend {
    calls: Arc<Calls>,
    cleanup: Cleanup,
    rejected: bool,
    preview: bool,
    context: Option<DrafterRequestContext>,
}

impl Backend {
    async fn primary(&mut self, payload: &str) -> Result<String, DrafterRequestError> {
        self.calls.primary_started.store(true, Ordering::SeqCst);
        let mut context = self.context.take().expect("primary context");
        let rejected = self.rejected;
        context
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
        self.calls.backend_cleanup.fetch_add(1, Ordering::SeqCst);
        let mut context = self.context.take().expect("cleanup context");
        let calls = self.calls.clone();
        let hang = matches!(self.cleanup, Cleanup::BackendTimeout);
        let result = context
            .execute(DrafterRequestClass::Mutation, || async move {
                calls.cleanup_requests.fetch_add(1, Ordering::SeqCst);
                if hang {
                    pending::<Result<(), RequestError>>().await
                } else {
                    Ok(())
                }
            })
            .await;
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
        true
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
        let mut context = self.context.take().expect("preview context");
        context.execute(DrafterRequestClass::Mutation, || async { Ok(()) }).await?;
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

async fn check(commit: bool, rejected: bool, cleanup: Cleanup, explicit_abort: bool) {
    let queue = OutboundQueue::new_spawn(OutboundSettings {
        limits: OutboundLimits { global: Vec::new(), chat: Vec::new() },
        queue_capacity: 16,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    })
    .unwrap();
    let calls = Arc::new(Calls::default());
    let observer = Arc::new(Observer::default());
    let (owner, sink) = Drafter::snapshots_with_observer(
        Backend { calls: calls.clone(), cleanup, rejected, preview: false, context: None },
        Limiter {
            outbound: DrafterOutboundLimiter::new(queue.clone()),
            calls: calls.clone(),
            cleanup,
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

    if explicit_abort {
        // Switch the synthetic limiter to its cleanup script only after a
        // confirmed preview. Explicit abort has no primary backend operation.
        calls.primary_started.store(true, Ordering::SeqCst);
        let result = owner.take().unwrap().abort().await;
        match cleanup {
            Cleanup::Refused(expected) => assert!(
                matches!(result, Err(DraftAbortError::RateLimiter(actual)) if actual == expected)
            ),
            Cleanup::AdmissionTimeout | Cleanup::BackendTimeout => {
                assert!(matches!(result, Err(DraftAbortError::RequestTimeout)))
            }
            Cleanup::Success => assert!(result.is_ok()),
        }
    } else if commit {
        let result = owner.as_mut().unwrap().commit_segment("payload".to_owned()).await;
        if rejected {
            assert!(
                matches!(
                    result,
                    Err(DraftCommitError::Backend {
                        class: DrafterErrorClass::Permanent,
                        delivery: DeliveryCertainty::Rejected,
                        ..
                    })
                ),
                "primary commit outcome changed"
            );
        } else {
            assert_eq!(result.unwrap(), "payload");
        }
    } else {
        let result = owner.take().unwrap().finish("payload".to_owned()).await;
        if rejected {
            assert!(
                matches!(
                    result,
                    Err(DraftFinishError::Backend {
                        class: DrafterErrorClass::Permanent,
                        delivery: DeliveryCertainty::Rejected,
                        ..
                    })
                ),
                "primary finish outcome changed"
            );
        } else {
            assert_eq!(result.unwrap(), "payload");
        }
    }
    let disposition = DrafterErrorDisposition {
        class: DrafterErrorClass::Ambiguous,
        delivery: DeliveryCertainty::Unknown,
    };
    let mut expected = match cleanup {
        Cleanup::Refused(_) => vec![(DrafterEventKind::CleanupError, None)],
        Cleanup::AdmissionTimeout => vec![
            (DrafterEventKind::OperationDeadlineExceeded, None),
            (DrafterEventKind::CleanupError, None),
        ],
        Cleanup::BackendTimeout => vec![
            (DrafterEventKind::BackendTimeout, Some(disposition)),
            (DrafterEventKind::CleanupError, Some(disposition)),
        ],
        Cleanup::Success => Vec::new(),
    };
    if explicit_abort {
        expected.insert(0, (DrafterEventKind::Abort, None));
    }
    let attempted = usize::from(matches!(cleanup, Cleanup::BackendTimeout | Cleanup::Success));
    assert_eq!(calls.cleanup_admission.load(Ordering::SeqCst), 1);
    assert_eq!(calls.cleanup_grants.load(Ordering::SeqCst), attempted);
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
    let snapshot = queue.handle().snapshot().await.unwrap();
    assert_eq!(snapshot.pending, 0);
    assert_eq!(snapshot.in_flight, 0);
    drop(owner);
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
