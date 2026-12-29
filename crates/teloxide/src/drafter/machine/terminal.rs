use std::sync::atomic::Ordering;

use tokio::{sync::oneshot, time::Instant};

use super::super::confirmation_policy::{classify_rate_limit_retry, RateLimitRetryDecision};

use super::{
    acquire_request_context, apply_retry_feedback, await_terminal_call, checked_timer_deadline,
    complete_optional_permit, enclosing_deadline_allows_start, request_scheduler_enabled,
    split_request_context, terminal_delivery_certainty, wait_for_terminal_permit,
    CleanupOperationReceipts, DeliveryCertainty, DraftAbortError, DraftCommitError,
    DraftFinishError, DraftFlushError, DrafterBackend, DrafterErrorClass, DrafterErrorDisposition,
    DrafterEventKind, DrafterOperation, DrafterPermitCompletion, DrafterPriority,
    DrafterRateLimitKey, DrafterRateLimiter, DrafterRequestContext, DrafterTerminalOutcome,
    PreviewSource, TerminalCall, TerminalFailure, TerminalOutcome, TerminalWait, Worker,
};

impl<S, B, L> Worker<S, B, L>
where
    S: PreviewSource,
    B: DrafterBackend<Preview = S::Preview>,
    L: DrafterRateLimiter,
{
    /// Admission failure is a local observation, not a backend disposition.
    /// No request was attempted; retry/error classification belongs to the
    /// backend and must not be invented for a scheduler refusal.
    pub(super) fn record_cleanup_admission_failure(&self, deadline: bool) {
        if deadline {
            self.record(
                DrafterEventKind::OperationDeadlineExceeded,
                None,
                Some(DrafterOperation::Cleanup),
            );
        }
        self.record(DrafterEventKind::CleanupError, None, Some(DrafterOperation::Cleanup));
    }

    async fn run_failed_terminal_cleanup(
        &mut self,
        key: DrafterRateLimitKey,
    ) -> Option<CleanupOperationReceipts> {
        let mut receipts = None;
        let request_scheduling = request_scheduler_enabled(&self.limiter, self.backend.as_ref())
            && self.backend.as_ref().is_some_and(DrafterBackend::abort_request_possible);
        if !request_scheduling {
            self.backend.as_mut().expect("backend exists for cleanup").set_request_context(None);
        }
        let Some(deadline) = checked_timer_deadline(Instant::now(), self.config.request_timeout)
        else {
            self.record_cleanup_admission_failure(true);
            return None;
        };
        if request_scheduling {
            match tokio::time::timeout_at(
                deadline,
                acquire_request_context(
                    &self.limiter,
                    key,
                    DrafterPriority::ChangedPreview,
                    self.cleanup_request_class(),
                    self.config.request_timeout,
                ),
            )
            .await
            {
                Ok(Ok(mut context)) => {
                    if !enclosing_deadline_allows_start(Some(deadline)) {
                        context.cancel_unused().await;
                        self.record_cleanup_admission_failure(true);
                        return None;
                    }
                    receipts = Some(CleanupOperationReceipts {
                        feedback: context.track_retry_feedback(),
                        progress: context.track_request_progress(),
                    });
                    self.backend
                        .as_mut()
                        .expect("backend exists for cleanup")
                        .set_request_context(Some(context.with_enclosing_deadline(deadline)));
                }
                Ok(Err(_)) => {
                    self.record_cleanup_admission_failure(false);
                    return None;
                }
                Err(_) => {
                    self.record_cleanup_admission_failure(true);
                    return None;
                }
            }
        }
        // Scheduler-aware contexts check again at the actual typed callback.
        // For a legacy operation, this is its last observable start boundary.
        if !request_scheduling && !enclosing_deadline_allows_start(Some(deadline)) {
            self.record_cleanup_admission_failure(true);
            return None;
        }
        // Backend entry alone is not evidence that a typed request started.
        let result = {
            let backend = self.backend.as_mut().expect("backend exists for cleanup");
            tokio::time::timeout_at(deadline, backend.abort()).await
        };
        self.observe_success_cleanup_result(
            result,
            receipts.as_ref().map(|r| &r.feedback),
            receipts.as_ref().map(|r| &r.progress),
        );
        receipts
    }

    pub(super) async fn handle_commit(
        &mut self,
        final_payload: B::Final,
        mut reply: oneshot::Sender<Result<B::SegmentOutput, DraftCommitError<B::Error>>>,
    ) -> bool {
        if self.preview_state.accepted_without_id() {
            let _ = reply.send(Err(DraftCommitError::AcceptedWithoutId));
            return true;
        }
        self.source.begin_transition();
        self.flush_waiters.drain(..).for_each(|waiter| {
            let _ = waiter.reply.send(Err(DraftFlushError::WorkerStopped));
        });
        let key = match self.backend.as_ref() {
            Some(backend) => backend.rate_limit_key(),
            None => {
                let _ = reply.send(Err(DraftCommitError::WorkerStoppedAfterCommand {
                    delivery: DeliveryCertainty::NotAttempted,
                }));
                return false;
            }
        };
        let mut payload_invalid = false;
        // Retry-history disposition only: the final outcome carries its
        // own disposition in the variant (#263). This remembers the last
        // classified failure across retries for the permit-wait deadline
        // delivery computation and the finish FinalError event.
        let mut last_failure_disposition: Option<DrafterErrorDisposition> = None;
        let operation_deadline =
            checked_timer_deadline(Instant::now(), self.config.terminal_timeout);
        let mut retry_not_before = None;
        let mut retry_count = 0;
        let mut cleanup_feedback = None;
        let mut primary_progress = None;
        let result = loop {
            // A prior attempt can change the backend's first operation.
            // Admission must describe this attempt, not the initial one.
            let request_class = self
                .backend
                .as_ref()
                .expect("backend exists for commit")
                .first_request_class(DrafterOperation::SegmentCommit);
            let (permit, operation_deadline) = match wait_for_terminal_permit(
                &self.limiter,
                key,
                DrafterPriority::SegmentCommit,
                request_class,
                &mut reply,
                operation_deadline,
                retry_not_before,
            )
            .await
            {
                TerminalWait::Permit(permit, deadline) => (permit, deadline),
                TerminalWait::AcquireError(error) => {
                    break TerminalOutcome::RateLimiter(error);
                }
                TerminalWait::Deadline => {
                    let delivery = last_failure_disposition
                        .map_or(DeliveryCertainty::NotAttempted, |d| d.delivery);
                    let disposition =
                        DrafterErrorDisposition { class: DrafterErrorClass::Ambiguous, delivery };
                    self.record_error(
                        DrafterEventKind::OperationDeadlineExceeded,
                        None,
                        Some(DrafterOperation::SegmentCommit),
                        disposition,
                    );
                    break TerminalOutcome::Synthetic {
                        failure: TerminalFailure::Deadline(disposition.delivery),
                        disposition,
                    };
                }
                TerminalWait::Cancelled => {
                    self.record(
                        DrafterEventKind::CallerCancelled,
                        None,
                        Some(DrafterOperation::SegmentCommit),
                    );
                    return false;
                }
            };
            let request_scheduling =
                request_scheduler_enabled(&self.limiter, self.backend.as_ref());
            let (mut permit, mut request_context) = if request_scheduling {
                split_request_context(
                    &self.limiter,
                    permit,
                    key,
                    DrafterPriority::SegmentCommit,
                    self.config.request_timeout,
                )
            } else {
                (Some(permit), None)
            };
            let operation_request_timeout =
                request_context.is_none().then_some(self.config.request_timeout);
            let primary_feedback =
                request_context.as_mut().map(DrafterRequestContext::track_retry_feedback);
            if let Some(context) = request_context.as_mut() {
                context.share_request_progress(&mut primary_progress);
            }
            if request_scheduling {
                self.backend
                    .as_mut()
                    .expect("backend exists for commit permit")
                    .set_request_context(
                        request_context
                            .map(|context| context.with_enclosing_deadline(operation_deadline)),
                    );
            }

            let attempt = {
                let backend = self.backend.as_mut().expect("backend exists for commit");
                await_terminal_call(
                    Box::pin(backend.commit_segment_outcome(&final_payload)),
                    operation_request_timeout,
                    operation_deadline,
                    &mut reply,
                )
                .await
            };
            match attempt {
                TerminalCall::Completed(Ok(outcome)) => {
                    let output = match outcome {
                        DrafterTerminalOutcome::Acknowledged(output) => Ok(output),
                        DrafterTerminalOutcome::AcknowledgedWithoutOutput { message_id } => {
                            Err(message_id)
                        }
                        DrafterTerminalOutcome::AcceptedWithoutId => {
                            complete_optional_permit(
                                &self.limiter,
                                &mut permit,
                                DrafterPermitCompletion::NoRequest,
                                primary_feedback.as_ref(),
                            )
                            .await;
                            break TerminalOutcome::AcceptedWithoutId;
                        }
                    };
                    complete_optional_permit(
                        &self.limiter,
                        &mut permit,
                        DrafterPermitCompletion::Success,
                        primary_feedback.as_ref(),
                    )
                    .await;
                    cleanup_feedback = self.run_success_cleanup(key).await;
                    break TerminalOutcome::Success(output);
                }
                TerminalCall::Completed(Err(error)) => {
                    if self
                        .backend
                        .as_ref()
                        .expect("backend exists after commit")
                        .is_request_timeout(&error)
                    {
                        complete_optional_permit(
                            &self.limiter,
                            &mut permit,
                            DrafterPermitCompletion::Failed,
                            primary_feedback.as_ref(),
                        )
                        .await;
                        if let Some(delivery) = primary_progress.as_ref().and_then(|progress| {
                            progress.terminal_deadline_delivery(
                                last_failure_disposition.map(|d| d.delivery),
                            )
                        }) {
                            let disposition = DrafterErrorDisposition {
                                class: DrafterErrorClass::Ambiguous,
                                delivery,
                            };
                            self.record_error(
                                DrafterEventKind::OperationDeadlineExceeded,
                                None,
                                Some(DrafterOperation::SegmentCommit),
                                disposition,
                            );
                            break TerminalOutcome::Synthetic {
                                failure: TerminalFailure::Deadline(delivery),
                                disposition,
                            };
                        }
                        let disposition = DrafterErrorDisposition {
                            class: DrafterErrorClass::Ambiguous,
                            delivery: DeliveryCertainty::Unknown,
                        };
                        self.record_error(
                            DrafterEventKind::BackendTimeout,
                            None,
                            Some(DrafterOperation::SegmentCommit),
                            disposition,
                        );
                        break TerminalOutcome::Synthetic {
                            failure: TerminalFailure::RequestTimeout,
                            disposition,
                        };
                    }
                    let disposition = self
                        .backend
                        .as_ref()
                        .expect("backend exists after commit")
                        .classify_error(DrafterOperation::SegmentCommit, &error);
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
                    last_failure_disposition = Some(disposition);
                    if let DrafterErrorClass::RetryAfter { delay, scope: _scope } =
                        disposition.class
                    {
                        self.record(
                            DrafterEventKind::RetryAfter,
                            None,
                            Some(DrafterOperation::SegmentCommit),
                        );
                        match classify_rate_limit_retry(
                            matches!(
                                disposition.delivery,
                                DeliveryCertainty::NotAttempted | DeliveryCertainty::Rejected
                            ),
                            retry_count >= self.config.terminal_retry_budget,
                        ) {
                            RateLimitRetryDecision::Uncertain => {
                                break TerminalOutcome::Backend { error, disposition };
                            }
                            RateLimitRetryDecision::Exhausted => {
                                self.record(
                                    DrafterEventKind::RetryExhausted,
                                    None,
                                    Some(DrafterOperation::SegmentCommit),
                                );
                                break TerminalOutcome::Backend { error, disposition };
                            }
                            RateLimitRetryDecision::Retry => {}
                        }
                        retry_count += 1;
                        // The overall deadline wins ties in the permit wait. A
                        // delay beyond it must time out, not panic or retry early.
                        retry_not_before = Some(
                            checked_timer_deadline(Instant::now(), delay)
                                .map_or(operation_deadline, |retry| retry.min(operation_deadline)),
                        );
                        continue;
                    }
                    payload_invalid =
                        matches!(disposition.class, DrafterErrorClass::InvalidPayload);
                    break TerminalOutcome::Backend { error, disposition };
                }
                TerminalCall::RequestTimeout => {
                    complete_optional_permit(
                        &self.limiter,
                        &mut permit,
                        DrafterPermitCompletion::Failed,
                        primary_feedback.as_ref(),
                    )
                    .await;
                    let disposition = DrafterErrorDisposition {
                        class: DrafterErrorClass::Ambiguous,
                        delivery: DeliveryCertainty::Unknown,
                    };
                    self.record_error(
                        DrafterEventKind::BackendTimeout,
                        None,
                        Some(DrafterOperation::SegmentCommit),
                        disposition,
                    );
                    break TerminalOutcome::Synthetic {
                        failure: TerminalFailure::RequestTimeout,
                        disposition,
                    };
                }
                TerminalCall::Deadline => {
                    complete_optional_permit(
                        &self.limiter,
                        &mut permit,
                        DrafterPermitCompletion::Failed,
                        primary_feedback.as_ref(),
                    )
                    .await;
                    let delivery = primary_progress
                        .as_ref()
                        .and_then(|progress| {
                            progress.terminal_deadline_delivery(
                                last_failure_disposition.map(|d| d.delivery),
                            )
                        })
                        .unwrap_or(DeliveryCertainty::Unknown);
                    let disposition =
                        DrafterErrorDisposition { class: DrafterErrorClass::Ambiguous, delivery };
                    self.record_error(
                        DrafterEventKind::OperationDeadlineExceeded,
                        None,
                        Some(DrafterOperation::SegmentCommit),
                        disposition,
                    );
                    break TerminalOutcome::Synthetic {
                        failure: TerminalFailure::Deadline(delivery),
                        disposition,
                    };
                }
                TerminalCall::Cancelled => {
                    self.record(
                        DrafterEventKind::CallerCancelled,
                        None,
                        Some(DrafterOperation::SegmentCommit),
                    );
                    return false;
                }
            }
        };
        let cleanup_delivery = terminal_delivery_certainty(&result);
        let should_cleanup = matches!(
            cleanup_delivery,
            Some(DeliveryCertainty::NotAttempted | DeliveryCertainty::Rejected)
        ) && !payload_invalid;
        if should_cleanup {
            cleanup_feedback = self.run_failed_terminal_cleanup(key).await;
        }
        let cleanup_failure =
            self.backend.as_mut().expect("backend exists after commit").take_cleanup_failure();
        if let Some(failure) = cleanup_failure {
            self.observe_cleanup_failure(
                failure,
                cleanup_feedback.as_ref().map(|r| &r.feedback),
                cleanup_feedback.as_ref().map(|r| &r.progress),
            );
        }
        self.observe_unreported_cleanup_deadline(cleanup_feedback.as_ref().map(|r| &r.progress));
        match result {
            TerminalOutcome::Success(output) => {
                let output = output.map_err(|message_id| {
                    DraftCommitError::AcknowledgedWithoutOutput { message_id }
                });
                self.record(
                    DrafterEventKind::SegmentCommit,
                    None,
                    Some(DrafterOperation::SegmentCommit),
                );
                self.reset_segment_state();
                self.segment = self.segment.saturating_add(1);
                self.segment_counter.store(self.segment, Ordering::Release);
                self.record(DrafterEventKind::SegmentRotate, None, None);
                self.source.reopen_segment();
                if self.source_failed() {
                    // The segment was acknowledged; a failed accumulator reset
                    // must stop future work without inviting a duplicate commit.
                    *self.generation.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = None;
                    let _ = reply.send(output);
                    return false;
                }
                self.sync_generation();
                let _ = reply.send(output);
                true
            }
            TerminalOutcome::AcceptedWithoutId => {
                self.source.close();
                let _ = reply.send(Err(DraftCommitError::AcceptedWithoutId));
                false
            }
            TerminalOutcome::RateLimiter(error) => {
                self.record(
                    DrafterEventKind::SegmentCommitError,
                    None,
                    Some(DrafterOperation::SegmentCommit),
                );
                self.source.close();
                let _ = reply.send(Err(DraftCommitError::RateLimiter(error)));
                false
            }
            TerminalOutcome::Backend { error, disposition } => {
                self.record_error(
                    DrafterEventKind::SegmentCommitError,
                    None,
                    Some(DrafterOperation::SegmentCommit),
                    disposition,
                );
                if !payload_invalid {
                    self.source.close();
                } else {
                    // A corrected commit can resume the source, but pending
                    // preview flushes cannot complete during this transition.
                    self.complete_flushes();
                }
                let _ = reply.send(Err(DraftCommitError::Backend {
                    source: error,
                    class: disposition.class,
                    delivery: disposition.delivery,
                }));
                payload_invalid
            }
            TerminalOutcome::Synthetic { failure, disposition } => {
                self.record_error(
                    DrafterEventKind::SegmentCommitError,
                    None,
                    Some(DrafterOperation::SegmentCommit),
                    disposition,
                );
                self.source.close();
                let error = match failure {
                    TerminalFailure::RequestTimeout => {
                        DraftCommitError::RequestTimeout { delivery: DeliveryCertainty::Unknown }
                    }
                    TerminalFailure::Deadline(delivery) => {
                        DraftCommitError::DeadlineExceeded { delivery }
                    }
                };
                let _ = reply.send(Err(error));
                false
            }
        }
    }

    pub(super) async fn handle_finish(
        &mut self,
        final_payload: B::Final,
        mut reply: oneshot::Sender<Result<B::Output, DraftFinishError<B::Error>>>,
    ) -> bool {
        self.record(DrafterEventKind::FinishStart, None, Some(DrafterOperation::Final));
        self.source.close();
        self.flush_waiters.drain(..).for_each(|waiter| {
            let _ = waiter.reply.send(Err(DraftFlushError::WorkerStopped));
        });
        if self.preview_state.accepted_without_id() {
            self.backend.take();
            let _ = reply.send(Err(DraftFinishError::AcceptedWithoutId));
            return false;
        }
        let key = match self.backend.as_ref() {
            Some(backend) => backend.rate_limit_key(),
            None => {
                let _ = reply.send(Err(DraftFinishError::WorkerStoppedAfterCommand {
                    delivery: DeliveryCertainty::NotAttempted,
                }));
                return false;
            }
        };
        // Retry-history disposition only: the final outcome carries its
        // own disposition in the variant (#263). This remembers the last
        // classified failure across retries for the permit-wait deadline
        // delivery computation and the finish FinalError event.
        let mut last_failure_disposition: Option<DrafterErrorDisposition> = None;
        let operation_deadline =
            checked_timer_deadline(Instant::now(), self.config.terminal_timeout);
        let mut retry_not_before = None;
        let mut retry_count = 0;
        let mut cleanup_feedback = None;
        let mut primary_progress = None;
        let result = loop {
            // A prior attempt can change the backend's first operation.
            // Admission must describe this attempt, not the initial one.
            let request_class = self
                .backend
                .as_ref()
                .expect("backend exists for finish")
                .first_request_class(DrafterOperation::Final);
            let (permit, operation_deadline) = match wait_for_terminal_permit(
                &self.limiter,
                key,
                DrafterPriority::Final,
                request_class,
                &mut reply,
                operation_deadline,
                retry_not_before,
            )
            .await
            {
                TerminalWait::Permit(permit, deadline) => (permit, deadline),
                TerminalWait::AcquireError(error) => {
                    break TerminalOutcome::RateLimiter(error);
                }
                TerminalWait::Deadline => {
                    let delivery = last_failure_disposition
                        .map_or(DeliveryCertainty::NotAttempted, |d| d.delivery);
                    let disposition =
                        DrafterErrorDisposition { class: DrafterErrorClass::Ambiguous, delivery };
                    self.record_error(
                        DrafterEventKind::OperationDeadlineExceeded,
                        None,
                        Some(DrafterOperation::Final),
                        disposition,
                    );
                    break TerminalOutcome::Synthetic {
                        failure: TerminalFailure::Deadline(disposition.delivery),
                        disposition,
                    };
                }
                TerminalWait::Cancelled => {
                    self.record(
                        DrafterEventKind::CallerCancelled,
                        None,
                        Some(DrafterOperation::Final),
                    );
                    return false;
                }
            };
            let request_scheduling =
                request_scheduler_enabled(&self.limiter, self.backend.as_ref());
            let (mut permit, mut request_context) = if request_scheduling {
                split_request_context(
                    &self.limiter,
                    permit,
                    key,
                    DrafterPriority::Final,
                    self.config.request_timeout,
                )
            } else {
                (Some(permit), None)
            };
            let operation_request_timeout =
                request_context.is_none().then_some(self.config.request_timeout);
            let primary_feedback =
                request_context.as_mut().map(DrafterRequestContext::track_retry_feedback);
            if let Some(context) = request_context.as_mut() {
                context.share_request_progress(&mut primary_progress);
            }
            if request_scheduling {
                self.backend
                    .as_mut()
                    .expect("backend exists for finish permit")
                    .set_request_context(
                        request_context
                            .map(|context| context.with_enclosing_deadline(operation_deadline)),
                    );
            }

            let attempt = {
                let backend = self.backend.as_mut().expect("backend exists for finish");
                await_terminal_call(
                    Box::pin(backend.finish_outcome(&final_payload)),
                    operation_request_timeout,
                    operation_deadline,
                    &mut reply,
                )
                .await
            };
            match attempt {
                TerminalCall::Completed(Ok(outcome)) => {
                    let output = match outcome {
                        DrafterTerminalOutcome::Acknowledged(output) => Ok(output),
                        DrafterTerminalOutcome::AcknowledgedWithoutOutput { message_id } => {
                            Err(message_id)
                        }
                        DrafterTerminalOutcome::AcceptedWithoutId => {
                            complete_optional_permit(
                                &self.limiter,
                                &mut permit,
                                DrafterPermitCompletion::NoRequest,
                                primary_feedback.as_ref(),
                            )
                            .await;
                            break TerminalOutcome::AcceptedWithoutId;
                        }
                    };
                    complete_optional_permit(
                        &self.limiter,
                        &mut permit,
                        DrafterPermitCompletion::Success,
                        primary_feedback.as_ref(),
                    )
                    .await;
                    cleanup_feedback = self.run_success_cleanup(key).await;
                    break TerminalOutcome::Success(output);
                }
                TerminalCall::Completed(Err(error)) => {
                    if self
                        .backend
                        .as_ref()
                        .expect("backend exists after finish")
                        .is_request_timeout(&error)
                    {
                        complete_optional_permit(
                            &self.limiter,
                            &mut permit,
                            DrafterPermitCompletion::Failed,
                            primary_feedback.as_ref(),
                        )
                        .await;
                        if let Some(delivery) = primary_progress.as_ref().and_then(|progress| {
                            progress.terminal_deadline_delivery(
                                last_failure_disposition.map(|d| d.delivery),
                            )
                        }) {
                            let disposition = DrafterErrorDisposition {
                                class: DrafterErrorClass::Ambiguous,
                                delivery,
                            };
                            self.record_error(
                                DrafterEventKind::OperationDeadlineExceeded,
                                None,
                                Some(DrafterOperation::Final),
                                disposition,
                            );
                            break TerminalOutcome::Synthetic {
                                failure: TerminalFailure::Deadline(delivery),
                                disposition,
                            };
                        }
                        let disposition = DrafterErrorDisposition {
                            class: DrafterErrorClass::Ambiguous,
                            delivery: DeliveryCertainty::Unknown,
                        };
                        self.record_error(
                            DrafterEventKind::BackendTimeout,
                            None,
                            Some(DrafterOperation::Final),
                            disposition,
                        );
                        break TerminalOutcome::Synthetic {
                            failure: TerminalFailure::RequestTimeout,
                            disposition,
                        };
                    }
                    let disposition = self
                        .backend
                        .as_ref()
                        .expect("backend exists after finish")
                        .classify_error(DrafterOperation::Final, &error);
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
                    last_failure_disposition = Some(disposition);
                    if let DrafterErrorClass::RetryAfter { delay, scope: _scope } =
                        disposition.class
                    {
                        self.record(
                            DrafterEventKind::RetryAfter,
                            None,
                            Some(DrafterOperation::Final),
                        );
                        match classify_rate_limit_retry(
                            matches!(
                                disposition.delivery,
                                DeliveryCertainty::NotAttempted | DeliveryCertainty::Rejected
                            ),
                            retry_count >= self.config.terminal_retry_budget,
                        ) {
                            RateLimitRetryDecision::Uncertain => {
                                break TerminalOutcome::Backend { error, disposition };
                            }
                            RateLimitRetryDecision::Exhausted => {
                                self.record(
                                    DrafterEventKind::RetryExhausted,
                                    None,
                                    Some(DrafterOperation::Final),
                                );
                                break TerminalOutcome::Backend { error, disposition };
                            }
                            RateLimitRetryDecision::Retry => {}
                        }
                        retry_count += 1;
                        // The overall deadline wins ties in the permit wait. A
                        // delay beyond it must time out, not panic or retry early.
                        retry_not_before = Some(
                            checked_timer_deadline(Instant::now(), delay)
                                .map_or(operation_deadline, |retry| retry.min(operation_deadline)),
                        );
                        continue;
                    }
                    break TerminalOutcome::Backend { error, disposition };
                }
                TerminalCall::RequestTimeout => {
                    complete_optional_permit(
                        &self.limiter,
                        &mut permit,
                        DrafterPermitCompletion::Failed,
                        primary_feedback.as_ref(),
                    )
                    .await;
                    let disposition = DrafterErrorDisposition {
                        class: DrafterErrorClass::Ambiguous,
                        delivery: DeliveryCertainty::Unknown,
                    };
                    self.record_error(
                        DrafterEventKind::BackendTimeout,
                        None,
                        Some(DrafterOperation::Final),
                        disposition,
                    );
                    break TerminalOutcome::Synthetic {
                        failure: TerminalFailure::RequestTimeout,
                        disposition,
                    };
                }
                TerminalCall::Deadline => {
                    complete_optional_permit(
                        &self.limiter,
                        &mut permit,
                        DrafterPermitCompletion::Failed,
                        primary_feedback.as_ref(),
                    )
                    .await;
                    let delivery = primary_progress
                        .as_ref()
                        .and_then(|progress| {
                            progress.terminal_deadline_delivery(
                                last_failure_disposition.map(|d| d.delivery),
                            )
                        })
                        .unwrap_or(DeliveryCertainty::Unknown);
                    let disposition =
                        DrafterErrorDisposition { class: DrafterErrorClass::Ambiguous, delivery };
                    self.record_error(
                        DrafterEventKind::OperationDeadlineExceeded,
                        None,
                        Some(DrafterOperation::Final),
                        disposition,
                    );
                    break TerminalOutcome::Synthetic {
                        failure: TerminalFailure::Deadline(delivery),
                        disposition,
                    };
                }
                TerminalCall::Cancelled => {
                    self.record(
                        DrafterEventKind::CallerCancelled,
                        None,
                        Some(DrafterOperation::Final),
                    );
                    return false;
                }
            }
        };
        let cleanup_delivery = terminal_delivery_certainty(&result);
        if matches!(
            cleanup_delivery,
            Some(DeliveryCertainty::NotAttempted | DeliveryCertainty::Rejected)
        ) {
            cleanup_feedback = self.run_failed_terminal_cleanup(key).await;
        }
        let cleanup_failure =
            self.backend.as_mut().expect("backend exists after cleanup").take_cleanup_failure();
        if let Some(failure) = cleanup_failure {
            self.observe_cleanup_failure(
                failure,
                cleanup_feedback.as_ref().map(|r| &r.feedback),
                cleanup_feedback.as_ref().map(|r| &r.progress),
            );
        }
        self.observe_unreported_cleanup_deadline(cleanup_feedback.as_ref().map(|r| &r.progress));
        if matches!(&result, TerminalOutcome::Success(_)) {
            self.record(DrafterEventKind::FinalSuccess, None, Some(DrafterOperation::Final));
        } else if let Some(disposition) = result.disposition().or(last_failure_disposition) {
            self.record_error(
                DrafterEventKind::FinalError,
                None,
                Some(DrafterOperation::Final),
                disposition,
            );
        } else {
            self.record(DrafterEventKind::FinalError, None, Some(DrafterOperation::Final));
        }
        self.backend.take();
        let result = match result {
            TerminalOutcome::Success(output) => output
                .map_err(|message_id| DraftFinishError::AcknowledgedWithoutOutput { message_id }),
            TerminalOutcome::AcceptedWithoutId => Err(DraftFinishError::AcceptedWithoutId),
            TerminalOutcome::RateLimiter(error) => Err(DraftFinishError::RateLimiter(error)),
            TerminalOutcome::Backend { error: source, disposition } => {
                Err(DraftFinishError::Backend {
                    source,
                    class: disposition.class,
                    delivery: disposition.delivery,
                })
            }
            TerminalOutcome::Synthetic { failure: TerminalFailure::RequestTimeout, .. } => {
                Err(DraftFinishError::RequestTimeout { delivery: DeliveryCertainty::Unknown })
            }
            TerminalOutcome::Synthetic { failure: TerminalFailure::Deadline(delivery), .. } => {
                Err(DraftFinishError::DeadlineExceeded { delivery })
            }
        };
        let _ = reply.send(result);
        false
    }

    pub(super) async fn handle_abort(
        &mut self,
        reply: oneshot::Sender<Result<(), DraftAbortError<B::Error>>>,
    ) -> bool {
        self.record(DrafterEventKind::Abort, None, Some(DrafterOperation::Cleanup));
        self.source.close();
        self.flush_waiters.drain(..).for_each(|waiter| {
            let _ = waiter.reply.send(Err(DraftFlushError::WorkerStopped));
        });
        if self.preview_state.accepted_without_id() {
            self.backend.take();
            let _ = reply.send(Ok(()));
            return false;
        }
        if self.backend.is_none() {
            let _ = reply.send(Err(DraftAbortError::WorkerStopped));
            return false;
        }
        let request_scheduling = request_scheduler_enabled(&self.limiter, self.backend.as_ref())
            && self.backend.as_ref().is_some_and(DrafterBackend::abort_request_possible);
        if !request_scheduling {
            self.backend.as_mut().expect("backend exists for abort").set_request_context(None);
        }
        let Some(cleanup_deadline) =
            checked_timer_deadline(Instant::now(), self.config.request_timeout)
        else {
            self.record_cleanup_admission_failure(true);
            let _ = reply.send(Err(DraftAbortError::RequestTimeout));
            self.backend.take();
            return false;
        };
        let mut cleanup_feedback = None;
        let mut cleanup_progress = None;
        if request_scheduling {
            let key = self.backend.as_ref().expect("backend exists for abort").rate_limit_key();
            match tokio::time::timeout_at(
                cleanup_deadline,
                acquire_request_context(
                    &self.limiter,
                    key,
                    DrafterPriority::ChangedPreview,
                    self.cleanup_request_class(),
                    self.config.request_timeout,
                ),
            )
            .await
            {
                Ok(Ok(mut context)) => {
                    if !enclosing_deadline_allows_start(Some(cleanup_deadline)) {
                        context.cancel_unused().await;
                        self.record_cleanup_admission_failure(true);
                        let _ = reply.send(Err(DraftAbortError::RequestTimeout));
                        self.backend.take();
                        return false;
                    }
                    cleanup_feedback = Some(context.track_retry_feedback());
                    cleanup_progress = Some(context.track_request_progress());
                    self.backend.as_mut().expect("backend exists for abort").set_request_context(
                        Some(context.with_enclosing_deadline(cleanup_deadline)),
                    );
                }
                Ok(Err(error)) => {
                    self.record_cleanup_admission_failure(false);
                    let _ = reply.send(Err(DraftAbortError::RateLimiter(error)));
                    self.backend.take();
                    return false;
                }
                Err(_) => {
                    self.record_cleanup_admission_failure(true);
                    // Preserve the public timeout variant even though no
                    // backend request was attempted. The observer records
                    // the local deadline, not a backend timeout.
                    let _ = reply.send(Err(DraftAbortError::RequestTimeout));
                    self.backend.take();
                    return false;
                }
            }
        }
        if !request_scheduling && !enclosing_deadline_allows_start(Some(cleanup_deadline)) {
            self.record_cleanup_admission_failure(true);
            let _ = reply.send(Err(DraftAbortError::RequestTimeout));
            self.backend.take();
            return false;
        }
        let result = {
            let backend = self.backend.as_mut().expect("backend exists for abort");
            tokio::time::timeout_at(cleanup_deadline, backend.abort()).await
        };
        let result = match result {
            Ok(result) => result,
            Err(_) => {
                self.record_cleanup_operation_timeout(cleanup_progress.as_ref());
                let _ = reply.send(Err(DraftAbortError::RequestTimeout));
                self.backend.take();
                return false;
            }
        };
        if result
            .as_ref()
            .err()
            .is_some_and(|error| self.cleanup_local_timeout(error, cleanup_progress.as_ref()))
        {
            self.record_cleanup_operation_timeout(cleanup_progress.as_ref());
            let _ = reply.send(Err(DraftAbortError::RequestTimeout));
            self.backend.take();
            return false;
        }
        let error_disposition = result.as_ref().err().map(|error| {
            self.backend
                .as_ref()
                .expect("backend exists after abort")
                .classify_error(DrafterOperation::Cleanup, error)
        });
        if let Some(
            disposition @ DrafterErrorDisposition {
                class: DrafterErrorClass::RetryAfter { delay, scope },
                ..
            },
        ) = error_disposition
        {
            self.record_error(
                DrafterEventKind::RetryAfter,
                None,
                Some(DrafterOperation::Cleanup),
                disposition,
            );
            apply_retry_feedback(&self.limiter, scope, delay, cleanup_feedback.as_ref());
        }
        if result.is_err() {
            if let Some(disposition) = error_disposition {
                self.record_error(
                    DrafterEventKind::CleanupError,
                    None,
                    Some(DrafterOperation::Cleanup),
                    disposition,
                );
                self.record_error(
                    DrafterEventKind::AbortError,
                    None,
                    Some(DrafterOperation::Cleanup),
                    disposition,
                );
            }
        }
        // The backend can deliberately return Ok for a best-effort cleanup.
        // Consume its separate failure once, before dropping the backend.
        if result.is_ok() {
            if let Some(failure) =
                self.backend.as_mut().expect("backend exists after abort").take_cleanup_failure()
            {
                self.observe_cleanup_failure(
                    failure,
                    cleanup_feedback.as_ref(),
                    cleanup_progress.as_ref(),
                );
            }
        }
        self.observe_unreported_cleanup_deadline(cleanup_progress.as_ref());
        self.backend.take();
        let _ = reply.send(result.map_err(DraftAbortError::Backend));
        false
    }
}
