use super::*;

#[test]
fn chat_window_cannot_extend_global_hold() {
    let t = base();
    let mut s = scheduler(
        OutboundLimits {
            global: vec![WindowLimit::new(1, Duration::from_secs(1))],
            chat: vec![WindowLimit::new(1, Duration::from_secs(60))],
        },
        aging(),
    );
    let chat =
        |id| meta(OutboundScope::Chat(OutboundChatKey::id(id)), None, OutboundPriority::NORMAL);
    let first = fifo(&mut s, chat(1), t);
    assert_eq!(jobs(&s.grant_ready(t)), vec![first]);
    let blocked = fifo(&mut s, chat(1), t);
    let other = fifo(&mut s, chat(2), t);
    assert!(s.grant_ready(t).is_empty());
    let at = t + Duration::from_secs(1);
    assert_eq!(jobs(&s.grant_ready(at)), vec![other]);
    assert!(s.grant_ready(t + Duration::from_secs(59)).is_empty());
    assert_eq!(jobs(&s.grant_ready(t + Duration::from_secs(60))), vec![blocked]);
}

#[test]
fn scoped_retry_after_cannot_extend_global_hold() {
    let t = base();
    let mut s = scheduler(limits(1), aging());
    let chat =
        |id| meta(OutboundScope::Chat(OutboundChatKey::id(id)), None, OutboundPriority::NORMAL);
    let first = fifo(&mut s, chat(1), t);
    assert_eq!(jobs(&s.grant_ready(t)), vec![first]);
    s.complete(
        first,
        OutboundCompletion::RetryAfter {
            scope: OutboundScope::Chat(OutboundChatKey::id(1)),
            duration: Duration::from_secs(60),
        },
        t,
        t,
    );
    let blocked = fifo(&mut s, chat(1), t);
    let other = fifo(&mut s, chat(2), t);
    assert!(s.grant_ready(t).is_empty());
    let at = t + Duration::from_secs(1);
    assert_eq!(jobs(&s.grant_ready(at)), vec![other]);
    assert!(s.grant_ready(t + Duration::from_secs(59)).is_empty());
    assert_eq!(jobs(&s.grant_ready(t + Duration::from_secs(60))), vec![blocked]);
}

#[test]
fn parked_replacement_retains_fifo_position() {
    let t = base();
    let mut s = scheduler(limits(1), aging());
    let normal = || global(OutboundPriority::NORMAL);
    let initial = fifo(&mut s, normal(), t);
    assert_eq!(jobs(&s.grant_ready(t)), vec![initial]);
    let owner = fifo(&mut s, normal(), t);
    let old = replace(&mut s, normal(), 7, t).job;
    let later = fifo(&mut s, normal(), t);
    assert!(s.grant_ready(t).is_empty());
    let new = replace(&mut s, normal(), 7, t);
    assert_eq!(new.superseded, Some(old));
    assert!(s.grant_ready(t).is_empty());
    assert_eq!(jobs(&s.grant_ready(t + Duration::from_secs(1))), vec![owner]);
    assert_eq!(jobs(&s.grant_ready(t + Duration::from_secs(2))), vec![new.job], "later: {later:?}");
}

#[test]
#[ignore = "manual scaling probe, run alone with --nocapture"]
fn many_chat_windows() {
    for n in [512, 1024, 2048, 4096] {
        for distinct in [false, true] {
            let t = base();
            let mut s = scheduler(
                OutboundLimits {
                    global: vec![],
                    chat: vec![WindowLimit::new(10000, Duration::from_secs(60))],
                },
                aging(),
            );
            let start = Instant::now();
            for i in 1..=n {
                let scope = OutboundScope::Chat(OutboundChatKey::id(if distinct { i } else { 1 }));
                let job = fifo(&mut s, meta(scope, None, OutboundPriority::NORMAL), t);
                assert_eq!(jobs(&s.grant_ready(t)), vec![job]);
                s.complete(job, OutboundCompletion::Success, t, t);
                let _ = s.next_deadline(t);
            }
            eprintln!("n={n} distinct={distinct} elapsed={:?}", start.elapsed());
        }
    }
}

#[test]
fn parked_lane_replacement_survives_old_cancel_and_limit_rebuild() {
    let t = base();
    let normal = OutboundPriority::NORMAL;
    let mut s = scheduler(limits(1), aging());
    let initial = fifo(&mut s, global(normal), t);
    assert_eq!(jobs(&s.grant_ready(t)), vec![initial]);
    let owner = fifo(&mut s, global(normal), t);
    let lane = || meta(OutboundScope::Global, Some(OutboundLaneKey(17)), normal);
    let old = replace(&mut s, lane(), 7, t).job;
    let later = fifo(&mut s, global(normal), t);
    let tail = fifo(&mut s, lane(), t);
    assert!(s.grant_ready(t).is_empty());
    let new = replace(&mut s, lane(), 7, t).job;
    s.cancel(old, t);
    assert!(s.grant_ready(t).is_empty());
    assert_eq!(s.reservations[&WindowRef::Global].queue.iter().next(), Some(&new));
    s.set_limits(limits(1), t).unwrap();
    assert!(s.grant_ready(t).is_empty());
    for (i, id) in [owner, new, later, tail].into_iter().enumerate() {
        let at = t + Duration::from_secs(i as u64 + 1);
        assert_eq!(jobs(&s.grant_ready(at)), vec![id]);
        s.complete(id, OutboundCompletion::Success, at, at);
    }
    assert!(s.grant_ready(t + Duration::from_secs(5)).is_empty());
}

#[test]
fn chat_cleanup_tracks_refunds_and_shorter_limits() {
    let t = base();
    let chat =
        |id| meta(OutboundScope::Chat(OutboundChatKey::id(id)), None, OutboundPriority::NORMAL);
    let limits = |secs| OutboundLimits {
        global: vec![],
        chat: vec![WindowLimit::new(4, Duration::from_secs(secs))],
    };
    let mut s = scheduler(limits(60), aging());
    let first = fifo(&mut s, chat(1), t);
    assert_eq!(jobs(&s.grant_ready(t)), vec![first]);
    let later = t + Duration::from_secs(1);
    let second = fifo(&mut s, chat(1), later);
    let other = fifo(&mut s, chat(2), later);
    assert_eq!(jobs(&s.grant_ready(later)), vec![second, other]);
    s.complete(second, OutboundCompletion::NoRequest, later, later);
    s.set_limits(limits(3), later).unwrap();
    assert!(s.grant_ready(later).is_empty());
    assert_eq!(s.next_chat_prune, Some(t + Duration::from_secs(3)));
    assert!(s.grant_ready(t + Duration::from_secs(3)).is_empty());
    assert_eq!(s.chat_window_sets.len(), 1);
    assert!(s.chat_window_sets.contains_key(&OutboundChatKey::id(2)));
    assert!(s.grant_ready(t + Duration::from_secs(4)).is_empty());
    assert!(s.chat_window_sets.is_empty());
    assert_eq!(s.next_chat_prune, None);
}
