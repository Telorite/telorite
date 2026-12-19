#![cfg(not(target_arch = "wasm32"))]

use std::{
    num::{NonZeroU32, NonZeroUsize},
    time::Duration,
};

use teloxide_core::outbound::{
    OutboundChatKey, OutboundClass, OutboundClassLimits, OutboundClassWindowLimit,
    OutboundCompletion, OutboundMetadata, OutboundPriority, OutboundQueue, OutboundScope,
    OutboundSettings, WindowLimit,
};
use tokio::time::{advance, timeout, Instant};

#[derive(Debug, Clone, Copy)]
enum Window {
    Global,
    ClassGlobal,
    Chat,
    ClassChat,
}

const WINDOWS: [Window; 4] = [Window::Global, Window::ClassGlobal, Window::Chat, Window::ClassChat];

#[derive(Debug, Clone, Copy)]
enum Lane {
    None,
    Serial,
    OrderedStart,
    BoundedOrderedStart,
}

const LANES: [Lane; 4] = [Lane::None, Lane::Serial, Lane::OrderedStart, Lane::BoundedOrderedStart];

#[derive(Clone, Copy)]
enum Scenario {
    CancelPeers { reuse: bool },
    Refund { cancel_first: bool },
    KeepPeers { cancel_first: bool },
    ReuseWhileParked { cancel_first: bool },
    RefundOnlyDebit,
}

async fn wait_after_grant(window: Window, mode: Lane, scenario: Scenario) -> Duration {
    let class = OutboundClass::new(0);
    let mut settings = OutboundSettings { queue_capacity: 32, ..OutboundSettings::default() };
    let mut class_limits = OutboundClassLimits::default();
    let limit = WindowLimit::new(4, Duration::from_secs(60));
    let class_limit = OutboundClassWindowLimit::new(class, 4, limit.window);
    match window {
        Window::Global => settings.limits.global.push(limit),
        Window::Chat => settings.limits.chat.push(limit),
        Window::ClassGlobal => class_limits.global.push(class_limit),
        Window::ClassChat => class_limits.chat.push(class_limit),
    }
    let queue = OutboundQueue::new_spawn_with_class_limits(settings, class_limits).unwrap();
    let handle = queue.handle();
    let serial = handle.serial_lane();
    let ordered = handle.ordered_start_lane();
    let bounded = handle.bounded_ordered_start_lane(NonZeroUsize::new(2).unwrap());
    let meta = |weight| OutboundMetadata {
        scope: match window {
            Window::Global | Window::ClassGlobal => OutboundScope::Global,
            Window::Chat | Window::ClassChat => OutboundScope::Chat(OutboundChatKey::id(1)),
        },
        class,
        priority: OutboundPriority::HIGHEST,
        weight: NonZeroU32::new(weight).unwrap(),
    };
    let acquire_owner = |weight| match mode {
        Lane::None => handle.acquire(meta(weight)),
        Lane::Serial => serial.acquire(meta(weight)),
        Lane::OrderedStart => ordered.acquire(meta(weight)),
        Lane::BoundedOrderedStart => bounded.acquire(meta(weight)),
    };
    let start = Instant::now();
    let refund_only_debit = matches!(scenario, Scenario::RefundOnlyDebit);
    if refund_only_debit {
        handle.acquire(meta(4)).await.unwrap().complete(OutboundCompletion::Success);
        advance(Duration::from_secs(55)).await;
    }
    for at in [0, 55].into_iter().filter(|_| !refund_only_debit) {
        advance(Duration::from_secs(at)).await;
        handle.acquire(meta(2)).await.unwrap().complete(OutboundCompletion::Success);
    }

    // At t=55 the one-unit owner holds the window. Two heavier jobs park.
    let mut owner = acquire_owner(1);
    assert!(futures::poll!(&mut owner).is_pending());
    let peer_weight = if refund_only_debit { 4 } else { 2 };
    let mut first = handle.acquire(meta(peer_weight));
    let mut second = Some(handle.acquire(meta(peer_weight)));
    assert!(futures::poll!(&mut first).is_pending());
    assert!(futures::poll!(second.as_mut().unwrap()).is_pending());
    for _ in 0..100 {
        if handle.snapshot().await.unwrap().pending == 3 {
            break;
        }
        tokio::task::yield_now().await;
    }
    assert_eq!(handle.snapshot().await.unwrap().pending, 3);

    // At t=60 the first debit expires. The owner fits, the two peers do not.
    advance(Duration::from_secs(5)).await;
    let permit = timeout(Duration::from_secs(1), owner).await.unwrap().unwrap();
    assert_eq!(start.elapsed(), Duration::from_secs(60));
    let mut first = Some(first);
    if matches!(
        scenario,
        Scenario::Refund { cancel_first: true }
            | Scenario::KeepPeers { cancel_first: true }
            | Scenario::ReuseWhileParked { cancel_first: true }
    ) {
        drop(first.take());
        assert_eq!(handle.snapshot().await.unwrap().pending, 1);
    }
    permit.complete(if matches!(scenario, Scenario::Refund { .. } | Scenario::RefundOnlyDebit) {
        OutboundCompletion::NoRequest
    } else {
        OutboundCompletion::Success
    });
    let now = Instant::now();
    let next = match scenario {
        Scenario::CancelPeers { reuse } => {
            drop(first);
            drop(second);
            assert_eq!(handle.snapshot().await.unwrap().pending, 0);
            // No other contender remains for the last unit.
            if reuse {
                acquire_owner(1)
            } else {
                handle.acquire(meta(1))
            }
        }
        Scenario::ReuseWhileParked { cancel_first } => {
            let snapshot = handle.snapshot().await.unwrap();
            assert_eq!(
                (snapshot.in_flight, snapshot.pending),
                (0, if cancel_first { 1 } else { 2 })
            );
            // The drained lane must not jump ahead of the parked peers.
            let mut newcomer = acquire_owner(1);
            assert!(futures::poll!(&mut newcomer).is_pending());
            advance(Duration::from_secs(54)).await;
            assert!(futures::poll!(&mut newcomer).is_pending(), "late arrival bypassed live hold");
            // If only one peer remained, the newcomer can also fit in the
            // expiry tick after that peer. Only an early grant is forbidden.
            first.unwrap_or_else(|| second.take().unwrap())
        }
        Scenario::KeepPeers { .. } | Scenario::Refund { .. } | Scenario::RefundOnlyDebit => {
            first.unwrap_or_else(|| second.take().unwrap())
        }
    };
    let grant = timeout(Duration::from_secs(61), next).await.unwrap().unwrap();
    grant.complete(OutboundCompletion::Success);
    now.elapsed()
}

#[tokio::test(start_paused = true)]
async fn cancellation_of_all_parked_jobs_releases_the_spare_unit() {
    for window in WINDOWS {
        for lane in LANES {
            for reuse in [false, true] {
                assert_eq!(
                    wait_after_grant(window, lane, Scenario::CancelPeers { reuse }).await,
                    Duration::ZERO,
                    "{window:?}, {lane:?}, reused={reuse}",
                );
            }
        }
    }
}

#[tokio::test(start_paused = true)]
async fn no_request_for_the_granted_owner_wakes_the_first_live_parked_job() {
    for window in WINDOWS {
        for lane in LANES {
            for cancel_first in [false, true] {
                assert_eq!(
                    wait_after_grant(window, lane, Scenario::Refund { cancel_first }).await,
                    Duration::ZERO,
                    "{window:?}, {lane:?}, cancel first={cancel_first}",
                );
            }
        }
    }
}

#[tokio::test(start_paused = true)]
async fn a_real_debit_protects_the_heavy_peer_until_the_second_expiry() {
    for window in WINDOWS {
        for lane in LANES {
            for cancel_first in [false, true] {
                assert_eq!(
                    wait_after_grant(window, lane, Scenario::KeepPeers { cancel_first }).await,
                    Duration::from_secs(55),
                    "{window:?}, {lane:?}, cancel first={cancel_first}",
                );
            }
        }
    }
}

#[tokio::test(start_paused = true)]
async fn reused_lane_respects_both_parked_peers() {
    for window in WINDOWS {
        for lane in LANES {
            for cancel_first in [false, true] {
                assert_eq!(
                    wait_after_grant(window, lane, Scenario::ReuseWhileParked { cancel_first })
                        .await,
                    Duration::from_secs(55),
                    "{window:?}, {lane:?}, cancel first={cancel_first}",
                );
            }
        }
    }
}

#[tokio::test(start_paused = true)]
async fn refund_of_only_debit_wakes_parked_job_even_if_window_state_is_reclaimed() {
    for window in WINDOWS {
        for lane in LANES {
            assert_eq!(
                wait_after_grant(window, lane, Scenario::RefundOnlyDebit).await,
                Duration::ZERO,
                "{window:?}, {lane:?}",
            );
        }
    }
}

#[tokio::test(start_paused = true)]
async fn foreign_window_refund_rearms_owner_at_remaining_deadline() {
    for class_short in [false, true] {
        for class_long in [false, true] {
            for refunded in [false, true] {
                for different_refund_class in [false, true] {
                    if class_long && different_refund_class {
                        continue; // a different class never contributed to this
                                  // class-chat window
                    }
                    let class = OutboundClass::new(0);
                    let mut settings = OutboundSettings::default();
                    let mut class_limits = OutboundClassLimits::default();
                    let short = Duration::from_secs(5);
                    let long = Duration::from_secs(60);
                    if class_short {
                        class_limits.global.push(OutboundClassWindowLimit::new(class, 2, short));
                    } else {
                        settings.limits.global.push(WindowLimit::new(2, short));
                    }
                    if class_long {
                        class_limits.chat.push(OutboundClassWindowLimit::new(class, 1, long));
                    } else {
                        settings.limits.chat.push(WindowLimit::new(1, long));
                    }
                    let queue =
                        OutboundQueue::new_spawn_with_class_limits(settings, class_limits).unwrap();
                    let handle = queue.handle();
                    let meta = |chat| OutboundMetadata {
                        scope: OutboundScope::Chat(OutboundChatKey::id(chat)),
                        class,
                        priority: OutboundPriority::HIGHEST,
                        weight: NonZeroU32::MIN,
                    };
                    let base = Instant::now();
                    let old_class =
                        if different_refund_class { OutboundClass::new(1) } else { class };
                    let old = handle
                        .acquire(OutboundMetadata { class: old_class, ..meta(1) })
                        .await
                        .unwrap();
                    advance(Duration::from_secs(6)).await;
                    for chat in [2, 3] {
                        handle
                            .acquire(meta(chat))
                            .await
                            .unwrap()
                            .complete(OutboundCompletion::Success);
                    }
                    let lane = handle.serial_lane();
                    let mut waiting = lane.acquire(meta(1));
                    assert!(futures::poll!(&mut waiting).is_pending());
                    // Enqueue and snapshots use distinct actor channels.
                    for _ in 0..100 {
                        if handle.snapshot().await.unwrap().pending == 1 {
                            break;
                        }
                        tokio::task::yield_now().await;
                    }
                    assert_eq!(handle.snapshot().await.unwrap().pending, 1);

                    advance(Duration::from_secs(1)).await;
                    old.complete(if refunded {
                        OutboundCompletion::NoRequest
                    } else {
                        OutboundCompletion::Success
                    });

                    // No candidate may be granted while the short debits from
                    // t=6 are still live. The long debit from t=0 is the only
                    // refundable one: its short debit has already expired.
                    advance(Duration::from_secs(3)).await;
                    assert!(futures::poll!(&mut waiting).is_pending());
                    let selected =
                        timeout(Duration::from_secs(51), waiting).await.unwrap().unwrap();
                    selected.complete(OutboundCompletion::Success);
                    assert_eq!(
                        base.elapsed(),
                        Duration::from_secs(if refunded { 11 } else { 60 }),
                        "class_short={class_short}, class_long={class_long}, refunded={refunded}, \
                         different_refund_class={different_refund_class}"
                    );
                    let grant_at = Instant::now();
                    handle.acquire(meta(4)).await.unwrap().complete(OutboundCompletion::Success);
                    // The selected owner had no parked peers. It cannot leave a
                    // stale primary hold behind after an early grant.
                    assert_eq!(grant_at.elapsed(), Duration::ZERO);
                }
            }
        }
    }
}

#[tokio::test(start_paused = true)]
async fn foreign_class_refund_rearms_an_owner_in_the_ordinary_window() {
    for per_chat in [false, true] {
        for refunded in [false, true] {
            let class = OutboundClass::new(0);
            let short = WindowLimit::new(2, Duration::from_secs(5));
            let long = OutboundClassWindowLimit::new(class, 1, Duration::from_secs(60));
            let mut settings = OutboundSettings::default();
            let mut class_limits = OutboundClassLimits::default();
            if per_chat {
                settings.limits.chat.push(short);
                class_limits.chat.push(long);
            } else {
                settings.limits.global.push(short);
                class_limits.global.push(long);
            }
            let queue = OutboundQueue::new_spawn_with_class_limits(settings, class_limits).unwrap();
            let handle = queue.handle();
            let meta = |class| OutboundMetadata {
                scope: if per_chat {
                    OutboundScope::Chat(OutboundChatKey::id(1))
                } else {
                    OutboundScope::Global
                },
                class,
                priority: OutboundPriority::HIGHEST,
                weight: NonZeroU32::MIN,
            };
            let base = Instant::now();
            let old = handle.acquire(meta(class)).await.unwrap();
            advance(Duration::from_secs(6)).await;
            let other_class = OutboundClass::new(1);
            for _ in 0..2 {
                handle
                    .acquire(meta(other_class))
                    .await
                    .unwrap()
                    .complete(OutboundCompletion::Success);
            }
            let mut waiting = handle.acquire(meta(class));
            assert!(futures::poll!(&mut waiting).is_pending());
            // Enqueue and snapshots use distinct actor channels.
            for _ in 0..100 {
                if handle.snapshot().await.unwrap().pending == 1 {
                    break;
                }
                tokio::task::yield_now().await;
            }
            assert_eq!(handle.snapshot().await.unwrap().pending, 1);
            advance(Duration::from_secs(1)).await;
            old.complete(if refunded {
                OutboundCompletion::NoRequest
            } else {
                OutboundCompletion::Success
            });
            advance(Duration::from_secs(3)).await;
            assert!(futures::poll!(&mut waiting).is_pending());
            waiting.await.unwrap().complete(OutboundCompletion::Success);
            assert_eq!(base.elapsed(), Duration::from_secs(if refunded { 11 } else { 60 }));
        }
    }
}
