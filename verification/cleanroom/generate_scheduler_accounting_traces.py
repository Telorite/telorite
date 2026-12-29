#!/usr/bin/env python3
"""Independent bounded two-window permit accounting witnesses; no Rust inputs."""
import argparse
import itertools
import json
from pathlib import Path

OUTCOMES = ("success", "failed", "cancelled_prestart", "cancelled_started",
            "no_request", "retry_global", "retry_chat")
AXES = (OUTCOMES, ("same_chat", "other_chat"), ("serial", "ordered_start"),
        ("keep", "replace_cancelled"), ("early", "late"))

def compact(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True)

def witnesses():
    for outcome, scope, lane, cancel, timing in itertools.product(*AXES):
        inputs = [outcome, scope, lane, cancel, timing]
        ident = "ACCOUNTING-" + "-".join(inputs)
        # One synthetic filler weighs two, probes one. Window membership is
        # independent per scope: global 3/4 ticks, each chat 2/6 ticks.
        # All candidate tickets share one serial/ordered-start lane. The
        # queue is simple FIFO even if a later ticket has higher rank.
        pending = []
        debits = []
        filler_inflight = False
        filler_started = False
        until = None
        transitions = []
        expected = []
        before = None

        def state(now):
            return compact([now, list(pending), list(debits), filler_inflight,
                            filler_started, until])
        before = state(0)

        def transition(event, now):
            nonlocal before
            after = state(now)
            transitions.append([before, event, after])
            before = after

        def sample(now, stage, already=None):
            # External ledger, not candidate heaps or production index state.
            # A started OrderedStart filler releases the lane but retains all
            # debits; Serial remains exclusive until terminal completion.
            selected = [] if already is None else list(already)
            while pending and (not filler_inflight or lane == "ordered_start" and filler_started):
                ticket, chat = pending[0]
                global_used = sum(w for t, _, _, w in debits if now < t + 4)
                chat_used = sum(w for t, _, c, w in debits if c == chat and now < t + 6)
                blocked_penalty = until is not None and now < until[1] and until[0] in ("global", chat)
                if global_used + 1 > 3 or chat_used + 1 > 2 or blocked_penalty:
                    break
                pending.pop(0)
                selected.append(ticket)
                debits.append((now, ticket, chat, 1))
            expected.append([now, stage, selected, [t for t, _ in pending], filler_inflight])
            transition("sample-" + stage, now)

        # Filler receives a grant and retains ownership; only actual start
        # can release OrderedStart, never cancellation before grant.
        filler_inflight = True
        debits.append((0, 0, "chat1", 2))
        sample(0, "filler", [0])
        chat = "chat1" if scope == "same_chat" else "chat2"
        pending.append((1, chat))
        transition("enqueue-original", 0)
        sample(0, "before-start")

        if cancel == "replace_cancelled":
            pending.pop(0)
            transition("cancel-pending", 1)
            pending.append((2, chat))
            transition("enqueue-fresh-ticket", 1)
        if outcome not in ("no_request", "cancelled_prestart"):
            filler_started = True
            transition("start-filler", 1)
        sample(1, "after-start-cut")

        completed_at = 2 if timing == "early" else 5
        for now in range(2, 13):
            if now == completed_at:
                filler_inflight = False
                if outcome == "no_request":
                    assert not filler_started
                    # An explicit no-request proof refunds this ticket in all
                    # still-live windows. Unknown cancellation never refunds.
                    debits[:] = [entry for entry in debits if entry[1] != 0]
                if outcome in ("retry_global", "retry_chat") and now < 4:
                    # Caller observed RetryAfter at tick 1 for 3 ticks. Late
                    # actor processing may not extend this absolute deadline.
                    until = ("global" if outcome == "retry_global" else "chat1", 4)
                transition("complete-" + outcome, now)
                # Repeated terminal delivery (opposite accounting outcome)
                # has no entitlement to mutate any lane, ledger or penalty.
                transition("duplicate-terminal-noop", now)
                pending.extend(((3, "chat1"), (4, "chat2")))
                transition("enqueue-two-probes", now)
            if until is not None and now >= until[1]:
                until = None
                transition("penalty-expires", now)
            # Old entries need not remain in the model after both logical
            # rolling windows expire; no claim about production storage.
            debits[:] = [entry for entry in debits if now < entry[0] + 6]
            sample(now, "terminal" if now == completed_at else "tick")
        assert not pending and not filler_inflight, ident
        assert all(a[2] == b[0] for a, b in zip(transitions, transitions[1:])), ident
        yield dict(id=ident, domain="scheduler_accounting", inputs=inputs,
                   transitions=transitions, expected=expected)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    traces = list(witnesses())
    assert len(traces) == len({row["id"] for row in traces}) == 112
    data = "".join(compact(row) + "\n" for row in traces)
    if args.check:
        assert args.out.read_text() == data, "frozen scheduler accounting witness drift"
    else:
        args.out.write_text(data)

if __name__ == "__main__":
    main()
