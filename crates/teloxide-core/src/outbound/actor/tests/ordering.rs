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

#[tokio::test(start_paused = true)]
async fn live_serial_lane_successors_do_not_postpone_older_weighted_waiters() {
    // All operations are local permit grants on a paused clock.
    async fn wait_pending(handle: &OutboundQueueHandle, expected: usize) {
        for _ in 0..100 {
            if handle.snapshot().await.unwrap().pending == expected {
                return;
            }
            tokio::task::yield_now().await;
        }
        panic!("pending admission did not reach {expected}");
    }
    let duration = Duration::from_secs(10);
    let queue =
        OutboundQueue::new_spawn(settings_with(vec![window(2, duration)], Vec::new())).unwrap();
    let handle = queue.handle();
    let lane = handle.serial_lane();
    let light = || global_metadata(OutboundPriority::HIGHEST, 1);
    let heavy = || global_metadata(OutboundPriority::HIGHEST, 2);
    let fill = handle.acquire(heavy()).await.unwrap();
    let anchor = tokio::time::Instant::now();
    fill.complete_and_await(OutboundCompletion::Success).await;
    let owner = lane.acquire(light());
    let h1 = handle.acquire(heavy());
    let h2 = handle.acquire(heavy());
    wait_pending(handle, 3).await;
    tokio::time::advance(duration).await;
    let owner = tokio::time::timeout(Duration::from_secs(1), owner).await.unwrap().unwrap();
    assert_eq!(anchor.elapsed(), duration);
    let mut successor1 = lane.acquire(light());
    let mut successor2 = lane.acquire(light());
    wait_pending(handle, 4).await;
    let delay = Duration::from_secs(6);
    tokio::time::advance(delay).await;
    owner.complete_and_await(OutboundCompletion::Success).await;
    wait_pending(handle, 4).await;
    assert!(futures::poll!(&mut successor1).is_pending());
    assert!(futures::poll!(&mut successor2).is_pending());
    tokio::time::advance(duration - delay).await;
    let h1 = tokio::time::timeout(Duration::from_secs(1), h1).await.unwrap().unwrap();
    assert_eq!(anchor.elapsed(), duration * 2);
    h1.complete_and_await(OutboundCompletion::Success).await;
    tokio::time::advance(duration).await;
    let h2 = tokio::time::timeout(Duration::from_secs(1), h2).await.unwrap().unwrap();
    assert_eq!(anchor.elapsed(), duration * 3);
    h2.complete_and_await(OutboundCompletion::Success).await;
    tokio::time::advance(duration).await;
    let first = tokio::time::timeout(Duration::from_secs(1), successor1).await.unwrap().unwrap();
    assert_eq!(anchor.elapsed(), duration * 4);
    assert!(futures::poll!(&mut successor2).is_pending());
    first.complete_and_await(OutboundCompletion::Success).await;
    let second = tokio::time::timeout(Duration::from_secs(1), successor2).await.unwrap().unwrap();
    assert_eq!(anchor.elapsed(), duration * 4);
    second.complete_and_await(OutboundCompletion::Success).await;
}

#[tokio::test(start_paused = true)]
async fn fitting_older_prefix_precedes_already_pending_bounded_lane_successors() {
    // Public permit protocol, no request transport. The comparison is
    // against the single-window prefix deadline, not the implementation's
    // internal number of promotion passes.
    for successors in [false, true] {
        let w = Duration::from_secs(10);
        let queue =
            OutboundQueue::new_spawn(settings_with(vec![window(3, w)], Vec::new())).unwrap();
        let handle = queue.handle();
        let lane = handle.bounded_ordered_start_lane(std::num::NonZeroUsize::new(2).unwrap());
        let light = || global_metadata(OutboundPriority::HIGHEST, 1);
        let heavy = || global_metadata(OutboundPriority::HIGHEST, 3);
        let fill = handle.acquire(heavy()).await.unwrap();
        let anchor = tokio::time::Instant::now();
        fill.complete_and_await(OutboundCompletion::Success).await;
        let owner = lane.acquire(light());
        let first = handle.acquire(light());
        let second = handle.acquire(light());
        let peer = handle.acquire(heavy());
        let later = successors.then(|| lane.acquire(light()));
        let mut later = later.map(Box::pin);
        let pending = if successors { 5 } else { 4 };
        for _ in 0..100 {
            if handle.snapshot().await.unwrap().pending == pending {
                break;
            }
            tokio::task::yield_now().await;
        }
        assert_eq!(handle.snapshot().await.unwrap().pending, pending);
        tokio::time::advance(w).await;
        for acquire in [owner, first, second] {
            let permit =
                tokio::time::timeout(Duration::from_secs(1), acquire).await.unwrap().unwrap();
            assert_eq!(anchor.elapsed(), w);
            permit.complete_and_await(OutboundCompletion::Success).await;
        }
        if let Some(later) = later.as_mut() {
            assert!(futures::poll!(later.as_mut()).is_pending());
        }
        tokio::time::advance(w).await;
        let peer = tokio::time::timeout(Duration::from_secs(1), peer).await.unwrap().unwrap();
        assert_eq!(anchor.elapsed(), w * 2);
        peer.complete_and_await(OutboundCompletion::Success).await;
        if let Some(mut later) = later {
            assert!(futures::poll!(later.as_mut()).is_pending());
            tokio::time::advance(w).await;
            let permit =
                tokio::time::timeout(Duration::from_secs(1), later).await.unwrap().unwrap();
            assert_eq!(anchor.elapsed(), w * 3);
            permit.complete_and_await(OutboundCompletion::Success).await;
        }
        assert_eq!(handle.snapshot().await.unwrap().pending, 0);
    }
}

#[tokio::test(start_paused = true)]
async fn parked_maturation_orders_public_permits_by_current_priority() {
    // Acquire and snapshot use different channels. Observe actual
    // backlog admission before advancing the paused clock, rather than
    // assuming the first snapshot happens after the acquire was processed.
    async fn wait_pending(handle: &OutboundQueueHandle, expected: usize) {
        for _ in 0..100 {
            if handle.snapshot().await.unwrap().pending == expected {
                return;
            }
            tokio::task::yield_now().await;
        }
        panic!("pending admission did not reach {expected}");
    }
    // At T=20s the older ticket waited 18s. With q=10s it is
    // equal-highest and wins original FIFO; q=30s is the distinct
    // priority control, where the younger highest-priority ticket wins.
    for (quantum, older_first) in [(10, true), (30, false)] {
        let w = Duration::from_secs(10);
        let mut cfg = settings_with(vec![window(2, w)], Vec::new());
        cfg.aging = AgingPolicy { quantum: Duration::from_secs(quantum), max_boost: 255 };
        let queue = OutboundQueue::new_spawn(cfg).unwrap();
        let handle = queue.handle();
        let fill = handle.acquire(global_metadata(OutboundPriority::HIGHEST, 2)).await.unwrap();
        let anchor = tokio::time::Instant::now();
        fill.complete_and_await(OutboundCompletion::Success).await;
        tokio::time::advance(Duration::from_secs(1)).await;
        let owner = handle.acquire(global_metadata(OutboundPriority::HIGHEST, 1));
        wait_pending(handle, 1).await;
        assert_eq!(anchor.elapsed(), Duration::from_secs(1));
        tokio::time::advance(Duration::from_secs(1)).await;
        let older = handle.acquire(global_metadata(OutboundPriority::new(254), 2));
        wait_pending(handle, 2).await;
        assert_eq!(anchor.elapsed(), Duration::from_secs(2));
        tokio::time::advance(Duration::from_secs(1)).await;
        let younger = handle.acquire(global_metadata(OutboundPriority::HIGHEST, 2));
        wait_pending(handle, 3).await;
        assert_eq!(anchor.elapsed(), Duration::from_secs(3));
        tokio::time::advance(Duration::from_secs(7)).await;
        let owner = tokio::time::timeout(Duration::from_secs(1), owner).await.unwrap().unwrap();
        assert_eq!(anchor.elapsed(), w);
        owner.complete_and_await(OutboundCompletion::Success).await;
        let (first, second) = if older_first { (older, younger) } else { (younger, older) };
        tokio::time::advance(w).await;
        let first = tokio::time::timeout(Duration::from_secs(1), first).await.unwrap().unwrap();
        assert_eq!(anchor.elapsed(), w * 2);
        first.complete_and_await(OutboundCompletion::Success).await;
        tokio::time::advance(w).await;
        let second = tokio::time::timeout(Duration::from_secs(1), second).await.unwrap().unwrap();
        assert_eq!(anchor.elapsed(), w * 3);
        second.complete_and_await(OutboundCompletion::Success).await;
        assert_eq!(handle.snapshot().await.unwrap().pending, 0);
    }
}

#[tokio::test(start_paused = true)]
async fn changed_parked_lane_head_orders_public_permits_at_refill() {
    // Real public acquire and latest-wins futures; manually drive the
    // actor at a fixed boundary so enqueue acceptance is unambiguously
    // before expiry arbitration. No live request or wall-clock race.
    for priority in [64, 200, 254] {
        let w = Duration::from_secs(10);
        let mut cfg = settings_with(vec![window(2, w)], Vec::new());
        cfg.aging = AgingPolicy { quantum: Duration::from_secs(3600), max_boost: 255 };
        let (handle, mut actor) =
            OutboundQueueHandle::new_with_class_limits(cfg, OutboundClassLimits::default())
                .unwrap();
        let lane = handle.serial_lane();
        let fill = handle.acquire(global_metadata(OutboundPriority::HIGHEST, 2));
        let command = actor.enqueue.recv().await.unwrap();
        actor.handle_command(command);
        assert!(actor.run_admission().await.is_some());
        let fill = fill.await.unwrap();
        let anchor = tokio::time::Instant::now();
        fill.complete(OutboundCompletion::Success);
        assert!(actor.run_admission().await.is_some());
        tokio::time::advance(Duration::from_secs(1)).await;
        let owner = handle.acquire(global_metadata(OutboundPriority::HIGHEST, 1));
        let command = actor.enqueue.recv().await.unwrap();
        actor.handle_command(command);
        assert!(actor.run_admission().await.is_some());
        let old = lane.acquire_latest_wins(global_metadata(OutboundPriority::new(200), 1), 7);
        let successor = lane.acquire(global_metadata(OutboundPriority::LOWEST, 1));
        let peer = handle.acquire(global_metadata(OutboundPriority::new(200), 1));
        for _ in 0..3 {
            let command = actor.enqueue.recv().await.unwrap();
            actor.handle_command(command);
        }
        assert!(actor.run_admission().await.is_some());
        assert_eq!(actor.waiters.len(), 4);
        tokio::time::advance(Duration::from_secs(9)).await;
        let replacement =
            lane.acquire_latest_wins(global_metadata(OutboundPriority::new(priority), 1), 7);
        let command = actor.enqueue.recv().await.unwrap();
        actor.handle_command(command);
        assert!(matches!(old.await, Err(OutboundAcquireError::Superseded)));
        assert!(actor.run_admission().await.is_some());
        let mut owner = owner;
        let std::task::Poll::Ready(Ok(owner)) = futures::poll!(&mut owner) else {
            panic!("owner did not grant")
        };
        let (mut first, mut second) =
            if priority >= 200 { (replacement, peer) } else { (peer, replacement) };
        let std::task::Poll::Ready(Ok(first)) = futures::poll!(&mut first) else {
            panic!("wrong peer at refill: {priority}")
        };
        assert_eq!(anchor.elapsed(), w);
        let mut successor = successor;
        assert!(futures::poll!(&mut second).is_pending());
        assert!(futures::poll!(&mut successor).is_pending());
        owner.complete(OutboundCompletion::Success);
        first.complete(OutboundCompletion::Success);
        assert!(actor.run_admission().await.is_some());
        tokio::time::advance(w).await;
        assert!(actor.run_admission().await.is_some());
        let std::task::Poll::Ready(Ok(second)) = futures::poll!(&mut second) else {
            panic!("second peer did not grant")
        };
        second.complete(OutboundCompletion::Success);
        assert!(actor.run_admission().await.is_some());
        let std::task::Poll::Ready(Ok(successor)) = futures::poll!(&mut successor) else {
            panic!("successor did not grant")
        };
        assert_eq!(anchor.elapsed(), w * 2);
        successor.complete(OutboundCompletion::Success);
        assert!(actor.run_admission().await.is_some());
        assert!(actor.waiters.is_empty());
    }
}

#[tokio::test(start_paused = true)]
async fn cancelled_blocked_lane_reuse_has_same_public_permit_trace_as_fresh_lane() {
    use crate::outbound::types::OutboundResourceKey;

    // Real public permits on a manually driven local paused actor.
    // Fresh/reused lane keys have the same externally visible timeline.
    for reuse in [false, true] {
        let w = Duration::from_secs(10);
        let mut cfg = settings_with(vec![window(2, w)], Vec::new());
        cfg.aging = AgingPolicy { quantum: Duration::from_secs(3600), max_boost: 255 };
        let (handle, mut actor) =
            OutboundQueueHandle::new_with_class_limits(cfg, OutboundClassLimits::default())
                .unwrap();
        let anchor = tokio::time::Instant::now();
        let scope = |name| OutboundScope::Resource(OutboundResourceKey::shared_widget(name));
        let weighted = |scope, weight| OutboundMetadata {
            scope,
            ..global_metadata(OutboundPriority::HIGHEST, weight)
        };
        let early_scope = scope("early");
        let old_scope = scope("old");
        let late_scope = scope("late");
        let new_scope = scope("new");
        for (scope, secs) in [
            (early_scope.clone(), 8),
            (old_scope.clone(), 10),
            (late_scope.clone(), 40),
            (new_scope.clone(), 30),
        ] {
            handle.penalize(scope, Duration::from_secs(secs));
        }
        let old_lane = handle.serial_lane();
        let mut early = handle.acquire(weighted(early_scope, 1));
        let old = old_lane.acquire(weighted(old_scope, 1));
        let mut late = handle.acquire(weighted(late_scope, 1));
        for _ in 0..3 {
            let cmd = actor.enqueue.recv().await.unwrap();
            actor.handle_command(cmd);
        }
        assert!(actor.run_admission().await.is_some());
        assert_eq!(actor.waiters.len(), 3);
        drop(old);
        assert!(actor.run_admission().await.is_some());
        assert_eq!(actor.waiters.len(), 2);
        let lane = if reuse { old_lane } else { handle.serial_lane() };
        let mut waiting = lane.acquire(weighted(new_scope, 2));
        let cmd = actor.enqueue.recv().await.unwrap();
        actor.handle_command(cmd);
        assert!(actor.run_admission().await.is_some());
        assert_eq!(actor.waiters.len(), 3);
        tokio::time::advance(Duration::from_secs(8)).await;
        assert!(actor.run_admission().await.is_some());
        let std::task::Poll::Ready(Ok(early)) = futures::poll!(&mut early) else {
            panic!("early permit missing")
        };
        early.complete(OutboundCompletion::Success);
        assert!(actor.run_admission().await.is_some());
        tokio::time::advance(Duration::from_secs(2)).await;
        assert!(actor.run_admission().await.is_some());
        assert!(futures::poll!(&mut waiting).is_pending());
        tokio::time::advance(Duration::from_secs(1)).await;
        let mut other = handle.acquire(weighted(OutboundScope::Global, 1));
        let cmd = actor.enqueue.recv().await.unwrap();
        actor.handle_command(cmd);
        assert!(actor.run_admission().await.is_some());
        let std::task::Poll::Ready(Ok(other)) = futures::poll!(&mut other) else {
            panic!("fresh/reused lane delayed unrelated permit: {reuse}")
        };
        assert_eq!(anchor.elapsed(), Duration::from_secs(11));
        other.complete(OutboundCompletion::Success);
        assert!(actor.run_admission().await.is_some());
        tokio::time::advance(Duration::from_secs(19)).await;
        assert!(actor.run_admission().await.is_some());
        let std::task::Poll::Ready(Ok(waiting)) = futures::poll!(&mut waiting) else {
            panic!("current lane deadline missed")
        };
        assert_eq!(anchor.elapsed(), Duration::from_secs(30));
        waiting.complete(OutboundCompletion::Success);
        assert!(actor.run_admission().await.is_some());
        tokio::time::advance(w).await;
        assert!(actor.run_admission().await.is_some());
        let std::task::Poll::Ready(Ok(late)) = futures::poll!(&mut late) else {
            panic!("late independent permit missing")
        };
        assert_eq!(anchor.elapsed(), Duration::from_secs(40));
        late.complete(OutboundCompletion::Success);
        assert!(actor.run_admission().await.is_some());
        assert!(actor.waiters.is_empty());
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
