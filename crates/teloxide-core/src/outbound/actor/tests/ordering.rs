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
