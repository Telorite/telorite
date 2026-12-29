#!/usr/bin/env python3
"""Frozen finite public-contract traces. No Rust imports, source reads or runtime outputs."""
import argparse
import itertools
import json
from pathlib import Path

def compact(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True)

def scheduler_rows():
    # 2-unit rolling window, 10 ticks; filler consumes two. Owner and
    # challenger are distinct fresh tickets, and a shared lane serializes
    # them. Complete every granted ticket immediately; success never refunds.
    for weight, high, shared, cancel, delayed, penalty in itertools.product(
        (1, 2), (0, 1), (0, 1), (0, 1), (0, 1), ("none", "global", "chat1")
    ):
        inputs = [weight, high, shared, cancel, delayed, penalty]
        ident = "SCHEDULER-" + "-".join(map(str, inputs))
        pending = {}
        debits = []
        transitions = []
        active_penalty = "none"
        # Contiguous global abstract state path, not disconnected per-ticket
        # labels. State records only the finite fixture projection.
        def state(now):
            return compact([now, sorted(pending), debits, active_penalty])
        before = state(0)
        def advance(event, now):
            nonlocal before
            after = state(now)
            transitions.append([before, event, after])
            before = after
        debits.append((0, 2))
        advance("filler-grant", 0)
        pending[1] = (1, 0, weight)
        advance("weighted-owner-enqueue-blocked", 1)
        pending[2] = (2, high, 1)
        advance("challenger-enqueue-blocked", 1)
        if cancel:
            del pending[1]
            advance("cancel-owner", 2)
        active_penalty = penalty
        if penalty != "none":
            advance("apply-" + penalty + "-penalty", 2)
        expected = [[0, [0]], [1, []]]
        for now in (9, 10, 11, 12, 20, 21, 22):
            debits = [(t, amount) for t, amount in debits if now < t + 10]
            if now >= 12:
                active_penalty = "none"
            free = 2 - sum(amount for _, amount in debits)
            result = []
            # Public contract: only live lane heads and ready tickets
            # compete. At reservation expiry rank by priority and FIFO.
            # All work is finite, and every grant is completed in this fixture.
            while True:
                ready = []
                for serial, (chat, priority, amount) in pending.items():
                    if serial == 2 and (delayed and now < 11 or shared and 1 in pending):
                        continue
                    if now < 12 and (penalty == "global" or penalty == "chat1" and chat == 1):
                        continue
                    ready.append((-priority, serial, amount))
                if not ready:
                    break
                _, serial, amount = min(ready)
                if amount > free:
                    # Earliest eligible weighted owner cannot be bypassed
                    # with residual capacity from a later lower-rank ticket.
                    break
                result.append(serial)
                free -= amount
                debits.append((now, amount))
                del pending[serial]
            expected.append([now, result])
            advance("sample-" + ("grant" if result else "blocked-or-empty"), now)
        assert not pending, ident  # only this explicit finite, completed workload
        yield dict(id=ident, domain="scheduler", inputs=inputs, transitions=transitions, expected=expected)

def outbox_rows():
    # Existing source-blind ExecutorPollingContract + LeaseContinuation:
    # pending commit does not open a new local interval; only fresh ACK
    # after checking identity and both clocks may do so.
    for clock, receipt in itertools.product(("elapsed", "wall", "wall_equal"), ("valid", "missing")):
        transitions = [
            ["confirmed-open", "remote-renew-commit", "confirmed-open"],
            ["confirmed-open", "clock-expiry-gate", "confirmed-closed"],
            ["confirmed-closed", "wake-without-receipt", "confirmed-closed"],
        ]
        rows = [["initial pending future", True, True, False],
                ["committed but unacknowledged renewal", True, True, False]]
        if clock == "elapsed":
            rows += [["elapsed just before expiry", True, True, False],
                     ["elapsed-only exact expiry", True, False, False],
                     ["elapsed-only after expiry", True, False, False]]
        else:
            rows += [["wall-only expiry", True, False, False],
                     ["wall rollback without receipt", True, False, False],
                     ["rollback remains closed", True, False, False]]
        fresh = receipt == "valid"
        transitions.append(["confirmed-closed", "receipt-" + receipt, "confirmed-open" if fresh else "confirmed-closed"])
        rows += [["pending after receipt decision", True, fresh, False],
                 ["ready after receipt decision", True, fresh, fresh],
                 ["terminal or timed-out future", False, False, True]]
        transitions.append(["confirmed-open" if fresh else "confirmed-closed", "terminal", "dropped"])
        rows = [r + [r[2], r[0] == "ready after receipt decision" and fresh,
                     i > 0, fresh and i >= 5, False] for i, r in enumerate(rows)]
        yield dict(id="OUTBOX-" + clock + "-" + receipt, domain="outbox",
                   inputs=[clock, receipt], transitions=transitions, expected=rows)
    for receipt in ("wrong_owner", "wrong_token", "store_error"):
        yield dict(id="OUTBOX-rejected-" + receipt, domain="outbox",
                   inputs=["rejected", receipt],
                   transitions=[["confirmed-open", "receipt-" + receipt, "terminal"], ["terminal", "drop", "dropped"]],
                   expected=[["initial pending future", True, True, False, True, False, False, False, False],
                             ["rejected receipt is terminal", False, False, True, False, False,
                              receipt != "store_error", receipt != "store_error", receipt == "store_error"]])

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    traces = list(scheduler_rows()) + list(outbox_rows())
    assert len(traces) == len({row["id"] for row in traces}) == 105
    data = "".join(compact(row) + "\n" for row in traces)
    if args.check:
        assert args.out.read_text() == data, "frozen outbound witness drift"
    else:
        args.out.write_text(data)

if __name__ == "__main__":
    main()
