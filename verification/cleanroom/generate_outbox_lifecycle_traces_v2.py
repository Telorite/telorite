#!/usr/bin/env python3
"""Independent finite InMemoryOutboxStore lifecycle contract witnesses, v2.

The released v0.21.1 independent bounded LeaseModel::claim explicitly retires
an exhausted due record without granting a lease or incrementing claim_count;
last_failure is preserved. Its separate regression
exhausted_ready_record_is_failed_by_claim_without_blocking_others checks this.
This is the pinned InMemory policy, not a universal OutboxStore guarantee.
The general interface also permits a claimed record to return Exhausted from
begin_attempt. We do not derive expected rows from observed runtime or source.
"""
import argparse
import itertools
import json
from pathlib import Path

OUTCOMES = ("success", "transient", "retry_after", "permanent")
TERMINAL_CUTS = ("terminal_ack", "terminal_before_write_drop", "terminal_after_write_drop")
EARLY_CUTS = ("claim_receipt_drop", "begin_before_write_drop", "begin_after_write_drop", "executor_pending_drop")

def compact(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True)

def build(cut, outcome, prior, budget):
    ident = f"LIFECYCLE-{cut}-{outcome}-{prior}-{budget}"
    limit = prior + budget
    # Public store projection. Seed history is a real prior transient attempt
    # rescheduled at origin. Time is paused synthetic seconds from origin.
    status, attempt, claims, available = "pending", prior, prior, 0
    owner = expiry = None
    failure = "transient" if prior else None
    expected, transitions = [], []
    def snap():
        return [status, attempt, claims, available, owner, expiry, failure]
    previous = compact(snap())
    def observe(phase, event, *values):
        nonlocal previous
        after = compact(snap())
        transitions.append([previous, phase + "-" + event, after])
        previous = after
        expected.append([phase, event, *values])

    def claim(phase, worker, now, dropped=False):
        nonlocal status, claims, owner, expiry
        observe(phase, "claim-request")
        status, owner, expiry = "claimed", worker, now + 30
        claims += 1
        observe(phase, "claim-write", snap(), True)
        if dropped:
            observe(phase, "claim-drop")
        else:
            observe(phase, "claim-reply", 1)

    def begin(phase, before_drop=False, after_drop=False):
        nonlocal attempt
        observe(phase, "permit-at-begin", 0, 1)
        observe(phase, "begin-request", snap())
        if before_drop:
            observe(phase, "begin-drop")
            return False
        started = attempt < limit
        if started:
            attempt += 1
        observe(phase, "begin-write", "started" if started else "exhausted", snap())
        if after_drop:
            observe(phase, "begin-drop")
            return False
        observe(phase, "begin-reply")
        return started

    def execute(phase, result):
        observe(phase, "executor-created", attempt, claims, owner)
        observe(phase, "executor-poll", attempt, claims, owner)
        if result == "pending":
            observe(phase, "executor-drop")
        else:
            observe(phase, "executor-result", result)

    def terminal(phase, result, now, before_drop=False, after_drop=False):
        nonlocal status, available, owner, expiry, failure
        action = ("complete" if result == "success" else "fail-permanent" if result == "permanent"
                  else "fail-exhausted" if result == "exhausted" or attempt >= limit
                  else "reschedule-" + result)
        observe(phase, "terminal-request", action, 0, 0, snap())
        if before_drop:
            observe(phase, "terminal-drop")
            return
        if action == "complete":
            status = "completed"
        elif action.startswith("fail-"):
            status, failure = "failed-" + action.removeprefix("fail-"), action.removeprefix("fail-")
        else:
            status, failure = "pending", action.removeprefix("reschedule-")
            available = now + (5 if result == "retry_after" else min(4 * 2**(attempt-1), 16))
        owner = expiry = None
        observe(phase, "terminal-write", action, snap())
        if after_drop:
            observe(phase, "terminal-drop")
        else:
            observe(phase, "terminal-reply")

    def empty_claim(phase, retire_exhausted=False):
        nonlocal status, owner, expiry
        observe(phase, "claim-request")
        if retire_exhausted:
            # Released independent InMemory model: terminalize when due,
            # before assigning a new lease. No extra claim or attempt; retain
            # historical last_failure separately from the terminal status.
            assert attempt >= limit and status in ("pending", "claimed")
            status = "failed-exhausted"
            owner = expiry = None
        observe(phase, "claim-empty", 0, snap())

    observe("initial", "snapshot", snap())
    claim("first", 1, 0, cut == "claim_receipt_drop")
    started = False
    if cut != "claim_receipt_drop":
        started = begin("first", cut == "begin_before_write_drop", cut == "begin_after_write_drop")
    if started:
        execute("first", outcome)
        if outcome != "pending":
            terminal("first", outcome, 0, cut == "terminal_before_write_drop", cut == "terminal_after_write_drop")
    observe("first", "run-result", "done" if cut == "terminal_ack" else "dropped", 1 if cut == "terminal_ack" else None)
    observe("first", "snapshot", snap())
    observe("first", "queue-after", 0, 0)
    observe("first", "refund-probe", not started)
    cutoff = available if status == "pending" else expiry if status == "claimed" else 30
    observe("before", "time-cut", cutoff - 1)
    empty_claim("before")
    observe("before", "run-result", "done", 0)
    observe("recover", "time-cut", cutoff)
    due = status in ("pending", "claimed")
    recovered = due and attempt < limit
    recovery_started = False
    if recovered:
        claim("recover", 2, cutoff)
        recovery_started = begin("recover")
        if recovery_started:
            execute("recover", "success")
        terminal("recover", "success" if recovery_started else "exhausted", cutoff)
    else:
        empty_claim("recover", retire_exhausted=due)
    observe("recover", "run-result", "done", int(recovered))
    observe("recover", "snapshot", snap())
    observe("recover", "queue-after", 0, 0)
    observe("recover", "refund-probe", not recovery_started)
    observe("final", "stale-fence-rejected", True, snap())
    observe("after", "time-cut", cutoff + 31)
    empty_claim("after")
    observe("after", "run-result", "done", 0)
    observe("final", "snapshot", snap())
    assert status == "completed" or status.startswith("failed-")
    assert all(a[2] == b[0] for a,b in zip(transitions, transitions[1:]))
    return dict(id=ident, domain="outbox_lifecycle", inputs=[cut,outcome,prior,budget], transitions=transitions, expected=expected)

def witnesses():
    for cut,outcome,prior,budget in itertools.product(TERMINAL_CUTS,OUTCOMES,(0,1),(1,2)):
        yield build(cut,outcome,prior,budget)
    for cut,prior,budget in itertools.product(EARLY_CUTS,(0,1),(1,2)):
        yield build(cut,"pending",prior,budget)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    traces = list(witnesses())
    assert len(traces) == len({row["id"] for row in traces}) == 64
    data = "".join(compact(row)+"\n" for row in traces)
    if args.check:
        assert args.out.read_text() == data, "frozen outbox lifecycle witness drift"
    else:
        args.out.write_text(data)

if __name__ == "__main__":
    main()
