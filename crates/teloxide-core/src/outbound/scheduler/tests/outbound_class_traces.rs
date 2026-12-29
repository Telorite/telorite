use super::*;

// Two weighted units, one rolling window, exact ticket identity. No random
// delays or real I/O: each sampled instant is explicit, every grant finishes.
#[expect(clippy::print_stdout, reason = "CI captures actual outbound class observations")]
#[test]
fn independent_scheduler_class_traces() {
    let mut count = 0;
    for line in include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/outbound-class-traces.jsonl"
    ))
    .lines()
    {
        let row: serde_json::Value = serde_json::from_str(line).unwrap();
        if row["domain"] != "scheduler" {
            continue;
        }
        let id = row["id"].as_str().unwrap();
        let input = row["inputs"].as_array().unwrap();
        let weight = u32::try_from(input[0].as_u64().unwrap()).unwrap();
        let priority =
            if input[1] == 1 { OutboundPriority::CRITICAL } else { OutboundPriority::NORMAL };
        let shared = input[2] == 1;
        let cancel = input[3] == 1;
        let delayed = input[4] == 1;
        let penalty = input[5].as_str().unwrap();
        let origin = base();
        let at = |t| origin + Duration::from_secs(t);
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(2, Duration::from_secs(10))],
                chat: vec![],
            },
            AgingPolicy { quantum: Duration::from_secs(3600), max_boost: u8::MAX },
        );
        let lane = Some(OutboundLaneKey(1));
        let chat = |n| OutboundScope::Chat(OutboundChatKey::id(n));
        let mut names = Vec::new();
        let filler = fifo(
            &mut s,
            OutboundMeta {
                weight: NonZeroU32::new(2).unwrap(),
                ..global(OutboundPriority::NORMAL)
            },
            at(0),
        );
        names.push(filler);
        let first = jobs(&s.grant_ready(at(0)));
        assert_eq!(first, vec![filler], "{id}: filler");
        s.complete(filler, OutboundCompletion::Success, at(0), at(0));
        let mut observed = vec![(
            0u64,
            first.iter().map(|job| names.iter().position(|known| known == job).unwrap()).collect(),
        )];
        let owner = fifo(
            &mut s,
            OutboundMeta {
                weight: NonZeroU32::new(weight).unwrap(),
                ..meta(chat(1), lane, OutboundPriority::NORMAL)
            },
            at(1),
        );
        names.push(owner);
        assert!(s.grant_ready(at(1)).is_empty(), "{id}: owner reserved");
        let challenger = s
            .enqueue(
                meta(chat(2), if shared { lane } else { None }, priority),
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                delayed.then_some(at(11)),
                at(1),
            )
            .unwrap()
            .job;
        names.push(challenger);
        let grant = jobs(&s.grant_ready(at(1)));
        assert!(grant.is_empty(), "{id}: blocked challenger");
        observed.push((
            1,
            grant.iter().map(|job| names.iter().position(|known| known == job).unwrap()).collect(),
        ));
        if cancel {
            s.cancel(owner, at(2));
        }
        match penalty {
            "none" => {}
            "global" => s.penalize(OutboundScope::Global, at(12)),
            "chat1" => s.penalize(chat(1), at(12)),
            other => panic!("unknown penalty class {other}"),
        };
        for time in [9, 10, 11, 12, 20, 21, 22] {
            let when = at(time);
            let mut selected = Vec::new();
            // The serial lane may admit its next ticket in a second pass
            // once its first grant is completed; only two tickets exist.
            for _ in 0..3 {
                let grants = jobs(&s.grant_ready(when));
                if grants.is_empty() {
                    break;
                }
                for job in grants {
                    selected.push(names.iter().position(|&id| id == job).expect("known ticket"));
                    s.complete(job, OutboundCompletion::Success, when, when);
                }
            }
            observed.push((time, selected));
        }
        let observed = serde_json::to_value(observed).unwrap();
        assert_eq!(observed, row["expected"], "{id}: exact weighted grant trace");
        println!("CLASS_TRACE_RAW\tscheduler\t{id}\t{}", serde_json::to_string(&observed).unwrap());
        count += 1;
    }
    assert_eq!(count, 96);
}

// Observe a real scheduler sample with explicit (never reused) ticket labels.
// The initial filler stays in flight until the test calls its terminal action;
// every probe completes immediately to make this a finite local workload.
fn accounting_sample(
    s: &mut SchedulerState,
    names: &[(usize, JobId)],
    filler: JobId,
    now: Instant,
    offset: u64,
    stage: &str,
) -> serde_json::Value {
    let mut selected = Vec::new();
    for _ in 0..5 {
        let grants = jobs(&s.grant_ready(now));
        if grants.is_empty() {
            break;
        }
        for job in grants {
            let label = names.iter().find(|(_, id)| *id == job).expect("known exact ticket").0;
            selected.push(label);
            if job != filler {
                s.complete(job, OutboundCompletion::Success, now, now);
            }
        }
    }
    let pending = names
        .iter()
        .filter_map(|(label, id)| s.jobs.contains_key(id).then_some(*label))
        .collect::<Vec<_>>();
    serde_json::json!([offset, stage, selected, pending, s.in_flight.contains_key(&filler)])
}

#[expect(clippy::print_stdout, reason = "captures actual scheduler accounting observations")]
#[test]
fn independent_scheduler_accounting_class_traces() {
    let mut count = 0;
    for line in include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/scheduler-accounting-traces.jsonl"
    ))
    .lines()
    {
        let row: serde_json::Value = serde_json::from_str(line).unwrap();
        assert_eq!(row["domain"], "scheduler_accounting");
        let id = row["id"].as_str().unwrap();
        let input = row["inputs"].as_array().unwrap();
        let outcome = input[0].as_str().unwrap();
        let waiter_chat = match input[1].as_str().unwrap() {
            "same_chat" => 1,
            "other_chat" => 2,
            other => panic!("unknown chat axis {other}"),
        };
        let lane_mode = match input[2].as_str().unwrap() {
            "serial" => OutboundLaneMode::Serial,
            "ordered_start" => OutboundLaneMode::OrderedStart,
            other => panic!("unknown lane axis {other}"),
        };
        let cancel_pending = match input[3].as_str().unwrap() {
            "keep" => false,
            "replace_cancelled" => true,
            other => panic!("unknown cancellation axis {other}"),
        };
        let terminal_tick = match input[4].as_str().unwrap() {
            "early" => 2,
            "late" => 5,
            other => panic!("unknown terminal timing axis {other}"),
        };
        let origin = base();
        let at = |t| origin + Duration::from_secs(t);
        let mut s = scheduler(
            OutboundLimits {
                global: vec![WindowLimit::new(3, Duration::from_secs(4))],
                chat: vec![WindowLimit::new(2, Duration::from_secs(6))],
            },
            AgingPolicy { quantum: Duration::from_secs(3600), max_boost: u8::MAX },
        );
        let lane = Some(OutboundLaneKey(1));
        let chat = |n| OutboundScope::Chat(OutboundChatKey::id(n));
        let enqueue = |s: &mut SchedulerState, n, weight, priority, now| {
            s.enqueue_with_lane_mode(
                OutboundMeta {
                    weight: NonZeroU32::new(weight).unwrap(),
                    ..meta(chat(n), lane, priority)
                },
                lane_mode,
                OutboundEnqueueMode::Fifo,
                usize::MAX,
                None,
                now,
            )
            .unwrap()
            .job
        };
        let filler = enqueue(&mut s, 1, 2, OutboundPriority::NORMAL, at(0));
        let mut names = vec![(0, filler)];
        let mut observed = vec![accounting_sample(&mut s, &names, filler, at(0), 0, "filler")];
        let waiter = enqueue(&mut s, waiter_chat, 1, OutboundPriority::NORMAL, at(0));
        names.push((1, waiter));
        observed.push(accounting_sample(&mut s, &names, filler, at(0), 0, "before-start"));
        if cancel_pending {
            s.cancel(waiter, at(1));
            let fresh = enqueue(&mut s, waiter_chat, 1, OutboundPriority::NORMAL, at(1));
            assert_ne!(fresh, waiter, "{id}: fresh ticket identity");
            names.push((2, fresh));
        }
        if !matches!(outcome, "no_request" | "cancelled_prestart") {
            s.start(filler, at(1));
        }
        observed.push(accounting_sample(&mut s, &names, filler, at(1), 1, "after-start-cut"));
        for time in 2..=12 {
            let when = at(time);
            let stage = if time == terminal_tick {
                let completion = match outcome {
                    "success" => OutboundCompletion::Success,
                    "failed" => OutboundCompletion::Failed,
                    "cancelled_prestart" | "cancelled_started" => {
                        OutboundCompletion::CancelledAfterGrant
                    }
                    "no_request" => OutboundCompletion::NoRequest,
                    "retry_global" | "retry_chat" => OutboundCompletion::RetryAfter {
                        scope: if outcome == "retry_global" {
                            OutboundScope::Global
                        } else {
                            chat(1)
                        },
                        duration: Duration::from_secs(3),
                    },
                    other => panic!("unknown completion axis {other}"),
                };
                s.complete(filler, completion, when, at(1));
                // An old terminal command must neither refund again nor
                // introduce a penalty (and must not retire a new lane head).
                let duplicate = if outcome == "no_request" {
                    OutboundCompletion::RetryAfter {
                        scope: OutboundScope::Global,
                        duration: Duration::from_secs(7),
                    }
                } else {
                    OutboundCompletion::NoRequest
                };
                s.complete(filler, duplicate, when, when);
                // New critical tickets must not overtake any older live
                // head of the same lane, even in a different chat.
                names.push((3, enqueue(&mut s, 1, 1, OutboundPriority::CRITICAL, when)));
                names.push((4, enqueue(&mut s, 2, 1, OutboundPriority::CRITICAL, when)));
                "terminal"
            } else {
                "tick"
            };
            observed.push(accounting_sample(&mut s, &names, filler, when, time, stage));
        }
        let observed = serde_json::to_value(observed).unwrap();
        assert_eq!(observed, row["expected"], "{id}: exact permit accounting trace");
        println!(
            "OUTBOUND_ACCOUNTING_TRACE_RAW\t{id}\t{}",
            serde_json::to_string(&observed).unwrap()
        );
        count += 1;
    }
    assert_eq!(count, 112);
}
