use super::*;

#[tokio::test(start_paused = true)]
async fn unrelated_chat_gets_the_next_global_slot() {
    let queue = OutboundQueue::new_spawn(settings_with(
        vec![window(1, Duration::from_secs(1))],
        Vec::new(),
    ))
    .unwrap();
    let handle = queue.handle();
    let first = handle.acquire(chat_metadata(1, OutboundPriority::NORMAL)).await.unwrap();
    first
        .complete_and_await(OutboundCompletion::RetryAfter {
            scope: OutboundScope::Chat(OutboundChatKey::id(1)),
            duration: Duration::from_secs(60),
        })
        .await;
    let _waiting = handle.acquire(chat_metadata(1, OutboundPriority::NORMAL));
    let start = tokio::time::Instant::now();
    let _permit = handle.acquire(chat_metadata(2, OutboundPriority::NORMAL)).await.unwrap();
    assert!(start.elapsed() < Duration::from_secs(2), "waited {:?}", start.elapsed());
}

async fn queue_successes(handle: &OutboundQueueHandle) {
    let mut burst = Vec::new();
    for _ in 0..2048 {
        burst.push(handle.acquire(metadata(OutboundPriority::NORMAL)).await.unwrap());
    }
    for permit in burst {
        permit.complete(OutboundCompletion::Success);
    }
}

#[tokio::test(start_paused = true)]
async fn finite_lifecycle_prefix_is_complete_and_excludes_later_commands() {
    // Abstract admission-cut contract: all commands in the captured prefix
    // are handled, even at boundaries, but later arrivals do not extend it.
    for count in [0, 1, 63, 64, 65, 257] {
        let (_handle, mut actor) =
            OutboundQueueHandle::new_with_class_limits(settings(), OutboundClassLimits::default())
                .unwrap();
        let mut captured = Vec::new();
        for _ in 0..count {
            let (response, receive) = oneshot::channel();
            assert!(actor.lifecycle_tx.send(OutboundCommand::GetLimits { response }).is_ok());
            captured.push(receive);
        }
        let count = actor.lifecycle.len();
        let (response, mut later) = oneshot::channel();
        assert!(actor.lifecycle_tx.send(OutboundCommand::GetLimits { response }).is_ok());
        assert!(actor.drain_lifecycle_prefix(count).await);
        for mut receive in captured {
            assert!(receive.try_recv().is_ok());
        }
        assert!(matches!(later.try_recv(), Err(oneshot::error::TryRecvError::Empty)));
        assert_eq!(actor.lifecycle.len(), 1);
        assert!(actor.drain_lifecycle_prefix(1).await);
        assert!(later.try_recv().is_ok());
    }
}

#[tokio::test(start_paused = true)]
async fn admission_cut_applies_captured_penalties_to_already_accepted_work() {
    // All waiting work is covered, independent of how the penalty was
    // reported. Only synthetic queue commands and the virtual clock are used.
    for count in [0, 1, 65, 257] {
        for from_completion in [false, true] {
            let (handle, mut actor) = OutboundQueueHandle::new_with_class_limits(
                settings(),
                OutboundClassLimits::default(),
            )
            .unwrap();
            let first = handle.acquire(metadata(OutboundPriority::NORMAL));
            let command = actor.enqueue.recv().await.unwrap();
            actor.handle_command(command);
            assert!(actor.run_admission().await.is_some());
            let first = first.await.unwrap();
            let waiting = handle.acquire(metadata(OutboundPriority::NORMAL));
            let command = actor.enqueue.recv().await.unwrap();
            actor.handle_command(command);
            let mut controls = Vec::new();
            for _ in 0..count {
                let (response, receive) = oneshot::channel();
                assert!(actor.lifecycle_tx.send(OutboundCommand::GetLimits { response }).is_ok());
                controls.push(receive);
            }
            let duration = Duration::from_secs(3);
            if from_completion {
                first.complete(OutboundCompletion::RetryAfter {
                    scope: OutboundScope::Global,
                    duration,
                });
            } else {
                first.complete(OutboundCompletion::Success);
                handle.penalize(OutboundScope::Global, duration);
            }
            assert!(actor.run_admission().await.is_some());
            for mut receive in controls {
                assert!(receive.try_recv().is_ok());
            }
            assert_eq!(actor.waiters.len(), 1);
            tokio::time::advance(duration - Duration::from_millis(1)).await;
            assert!(actor.run_admission().await.is_some());
            assert_eq!(actor.waiters.len(), 1);
            tokio::time::advance(Duration::from_millis(1)).await;
            assert!(actor.run_admission().await.is_some());
            assert!(actor.waiters.is_empty());
            waiting.await.unwrap().complete(OutboundCompletion::Success);
        }
    }
}

#[test]
fn oversized_capacity_returns_a_configuration_error() {
    let mut cfg = settings();
    cfg.queue_capacity = tokio::sync::Semaphore::MAX_PERMITS + 1;
    assert!(matches!(OutboundQueue::new(cfg), Err(SchedulerConfigError::QueueCapacityTooLarge)));
}

#[tokio::test(start_paused = true)]
async fn completion_precedes_the_next_acquire_under_backlog() {
    let queue = OutboundQueue::new_spawn(settings()).unwrap();
    let handle = queue.handle();
    let first = handle.acquire(metadata(OutboundPriority::NORMAL)).await.unwrap();
    // Both channels become readable before the actor gets the CPU back.
    queue_successes(handle).await;
    first.complete(OutboundCompletion::RetryAfter {
        scope: OutboundScope::Global,
        duration: Duration::from_secs(60),
    });
    let next = handle.acquire(metadata(OutboundPriority::NORMAL));
    match tokio::time::timeout(Duration::from_secs(1), next).await {
        Err(_) => {}
        Ok(Ok(_)) => panic!("permit granted during RetryAfter"),
        Ok(Err(err)) => panic!("unexpected acquire error: {err:?}"),
    }
}

#[tokio::test(start_paused = true)]
async fn awaited_completion_orders_the_next_acquire() {
    let queue = OutboundQueue::new_spawn(settings()).unwrap();
    let handle = queue.handle();
    let first = handle.acquire(metadata(OutboundPriority::NORMAL)).await.unwrap();
    queue_successes(handle).await;
    first
        .complete_and_await(OutboundCompletion::RetryAfter {
            scope: OutboundScope::Global,
            duration: Duration::from_secs(60),
        })
        .await;
    let next = handle.acquire(metadata(OutboundPriority::NORMAL));
    match tokio::time::timeout(Duration::from_secs(1), next).await {
        Err(_) => {}
        Ok(Ok(_)) => panic!("permit granted during RetryAfter"),
        Ok(Err(err)) => panic!("unexpected acquire error: {err:?}"),
    }
}

#[tokio::test(start_paused = true)]
async fn delayed_penalty_command_does_not_restart_the_wait() {
    let (queue, actor) = OutboundQueue::new(settings()).unwrap();
    queue.handle().penalize(OutboundScope::Global, Duration::from_secs(10));
    tokio::time::advance(Duration::from_secs(8)).await;
    tokio::spawn(actor);
    let at = tokio::time::Instant::now();
    let permit = queue.handle().acquire(metadata(OutboundPriority::NORMAL)).await.unwrap();
    assert_eq!(at.elapsed(), Duration::from_secs(2));
    permit.complete(OutboundCompletion::Success);
}

#[tokio::test(start_paused = true)]
async fn expired_penalty_does_not_override_a_live_penalty() {
    let (queue, actor) = OutboundQueue::new(settings()).unwrap();
    let handle = queue.handle();
    handle.penalize(OutboundScope::Global, Duration::from_secs(10));
    handle.penalize(OutboundScope::Global, Duration::from_secs(8));
    tokio::time::advance(Duration::from_secs(9)).await;
    tokio::spawn(actor);
    let at = tokio::time::Instant::now();
    let permit = handle.acquire(metadata(OutboundPriority::NORMAL)).await.unwrap();
    assert_eq!(at.elapsed(), Duration::from_secs(1));
    permit.complete(OutboundCompletion::Success);
}

#[tokio::test(start_paused = true)]
async fn mixed_lifecycle_prefix_precedes_acquire_at_batch_boundaries() {
    for count in [63, 64, 65] {
        let queue = OutboundQueue::new_spawn(settings()).unwrap();
        let handle = queue.handle();
        let first = handle.acquire(metadata(OutboundPriority::NORMAL)).await.unwrap();
        let mut permits = Vec::new();
        for _ in 0..(count + 1) / 2 {
            permits.push(handle.acquire(metadata(OutboundPriority::NORMAL)).await.unwrap());
        }
        let mut permits = permits.into_iter();
        // Submit the entire mixed prefix without yielding to the actor.
        // Cancellation is sent even if the corresponding enqueue is still
        // in ingress; its token is marked cancelled synchronously.
        for i in 0..count {
            if i % 2 == 0 {
                permits.next().unwrap().complete(OutboundCompletion::Success);
            } else {
                drop(handle.acquire(metadata(OutboundPriority::NORMAL)));
            }
        }
        first.complete(OutboundCompletion::RetryAfter {
            scope: OutboundScope::Global,
            duration: Duration::from_secs(60),
        });
        let result = tokio::time::timeout(
            Duration::from_secs(1),
            handle.acquire(metadata(OutboundPriority::NORMAL)),
        )
        .await;
        assert!(result.is_err(), "prefix={count}: allowed during global RetryAfter");
        let snapshot = handle.snapshot().await.unwrap();
        assert_eq!(snapshot.pending, 0, "prefix={count}");
        assert_eq!(snapshot.in_flight, 0, "prefix={count}");
    }
}

#[test]
fn configured_queue_capacity_boundary_is_checked_without_large_allocation() {
    let maximum = tokio::sync::Semaphore::MAX_PERMITS;
    assert!(crate::outbound::scheduler::policy::capacity_fits(maximum, maximum));
    // The upper accepted bound is a pure policy check. Only small
    // configurations and rejected values reach the real constructor.
    let mut cfg = settings();
    cfg.queue_capacity = 1;
    assert!(OutboundQueue::new(cfg).is_ok());
    let mut cfg = settings();
    cfg.queue_capacity = 0;
    assert!(matches!(OutboundQueue::new(cfg), Err(SchedulerConfigError::ZeroQueueCapacity)));
    for capacity in [maximum + 1, usize::MAX] {
        let mut cfg = settings();
        cfg.queue_capacity = capacity;
        assert!(matches!(
            OutboundQueue::new(cfg),
            Err(SchedulerConfigError::QueueCapacityTooLarge),
        ));
    }
}

#[tokio::test(start_paused = true)]
async fn delayed_penalties_keep_caller_deadline_in_each_scope() {
    use crate::outbound::types::OutboundResourceKey;

    let resource = OutboundResourceKey::shared_widget("target");
    let chat = OutboundChatKey::id(1);
    let target_scope =
        OutboundScope::ResourceInChat { resource: resource.clone(), chat: chat.clone() };
    for scope in
        [OutboundScope::Global, OutboundScope::Chat(chat), OutboundScope::Resource(resource)]
    {
        let global = matches!(&scope, OutboundScope::Global);
        let (queue, actor) = OutboundQueue::new(settings()).unwrap();
        let handle = queue.handle();
        handle.penalize(scope.clone(), Duration::from_secs(10));
        handle.penalize(scope.clone(), Duration::from_secs(7));
        tokio::time::advance(Duration::from_secs(8)).await;
        tokio::spawn(actor);
        let at = tokio::time::Instant::now();
        if !global {
            let other = handle.acquire(chat_metadata(2, OutboundPriority::NORMAL)).await.unwrap();
            assert_eq!(at.elapsed(), Duration::ZERO, "unrelated scope blocked by {scope:?}");
            other.complete(OutboundCompletion::Success);
        }
        let permit = tokio::time::timeout(
            Duration::from_secs(3),
            handle.acquire(OutboundMetadata {
                scope: target_scope.clone(),
                ..metadata(OutboundPriority::NORMAL)
            }),
        )
        .await
        .unwrap()
        .unwrap();
        assert_eq!(at.elapsed(), Duration::from_secs(2), "{scope:?}");
        permit.complete(OutboundCompletion::Success);
    }
}
