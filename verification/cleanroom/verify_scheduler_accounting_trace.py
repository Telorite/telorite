#!/usr/bin/env python3
"""Verify captured named observer inventories; no source or runtime writes."""
import argparse
import hashlib
from itertools import product
import json
import re
from pathlib import Path

MARKER = "OUTBOUND_ACCOUNTING_TRACE_RAW"
TEST = "outbound::scheduler::tests::outbound_class_traces::independent_scheduler_accounting_class_traces"

TERMINAL_MARKER = "F11_TERMINAL_CUTOFF_CLASS"
TERMINAL_TEST = "independent_primary_deadline_cartesian_terminal_history_boundary"

def terminal_expected():
    # Independently declared mandatory Cartesian execution coordinates.
    # true is an assertion-completion witness, not a projected outcome.
    return {f"{op}/{prior}/{cut}": True for op, prior, cut in product(
        ("commit", "finish"),
        ("None", "Rejected", "RetryRejected", "Uncertain", "Acknowledged"),
        (39, 40, 41),
    )}

LEASE_MARKER = "F13_LEASE_HORIZON_CLASS"
LEASE_TEST = "outbound::outbox::tests::lease_progress::independent_terminal_observation_uses_original_acknowledged_horizon"

def lease_expected():
    # The ordered cuts are explicitly declared from the independent contract,
    # not discovered from Rust or captured output.
    return {
        f"{gap}/{early_wall}/{cutoff}/{cutoff+failure}/{cutoff+observation}/{invalid}/{rejected}": True
        for (gap, early_wall, cutoff), (failure, observation), invalid, rejected in product(
            ((0, 0, 30), (3, 0, 30), (0, 3, 27)),
            ((-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 1)),
            ("false", "true"), ("false", "true"),
        )
    }

PENDING_MARKER = "F13_PENDING_WALL_CLASS"
PENDING_TEST = "outbound::outbox::tests::lease_progress::independent_terminal_observation_retains_every_pending_wall_tightening"
POST_POLL_MARKER = "F13_POST_POLL_WALL_CLASS"
POST_POLL_TEST = "outbound::outbox::tests::lease_progress::independent_terminal_observation_checks_wall_sample_after_pending_and_ready"

def pending_wall_expected():
    return {
        f"{first}/{second}/{cutoff}/{reply}/{invalid}/{rejected}": True
        for (first, second, cutoff), reply, invalid, rejected in product(
            ((14, 15, 30), (28, 15, 16), (26, 29, 16)),
            ("Some(15)", "Some(16)", "Some(17)", "None"),
            ("false", "true"), ("false", "true"),
        )
    }

def post_poll_wall_expected():
    # Declare feasible cuts independently; None = no in-poll clock change or
    # no released reply, depending on the named coordinate.
    cuts = (
        ("Some(29)", "Some(15)", "None"),
        ("Some(29)", "Some(16)", "None"),
        ("Some(29)", "Some(17)", "None"),
        ("Some(29)", "None", "None"),
        ("None", "Some(17)", "None"),
        ("Some(29)", "Some(16)", "Some(31)"),
        ("Some(29)", "Some(16)", "Some(30)"),
        ("None", "Some(15)", "Some(31)"),
    )
    return {
        f"{pending}/{reply}/{ready}/{invalid}/{rejected}": True
        for (pending, reply, ready), invalid, rejected in product(
            cuts, ("false", "true"), ("false", "true"),
        )
    }

def require(ok, message):
    if not ok:
        raise ValueError(message)

def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result

def parse(s):
    return json.loads(s, object_pairs_hook=pairs)

def compact(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True)

def verify(expected, report, marker=MARKER, test=TEST):
    running = False
    section = False
    group_test = group_section = group_markers = 0
    observed = {}
    completed = 0
    for line in report:
        if re.fullmatch(r"running [0-9]+ tests?", line):
            require(not running, "incomplete libtest group")
            running = True
            section = False
            group_test = group_section = group_markers = 0
            continue
        if line.startswith("test " + test + " ... "):
            require(running and line == f"test {test} ... ok", "named observer failed or skipped")
            group_test += 1
        if line.startswith("---- ") and line.endswith(" stdout ----"):
            section = line == f"---- {test} stdout ----"
            if section:
                require(running, "observer stdout outside test group")
                group_section += 1
            continue
        if line.startswith("test result:"):
            require(running, "test result outside group")
            if group_test or group_section or group_markers:
                require(line.startswith("test result: ok."), "observer test group failed")
                require(group_test == group_section == 1 and group_markers == len(expected),
                        "observer test/section/marker count mismatch")
                completed += 1
            running = section = False
            continue
        if line == "----":
            section = False
        if marker not in line:
            continue
        fields = line.split("\t", 2)
        require(len(fields) == 3 and fields[0] == marker and running and section,
                "marker outside exact observer stdout")
        _, tid, payload = fields
        require(tid in expected and tid not in observed, f"unknown or duplicate observer trace {tid}")
        require(compact(parse(payload)) == compact(expected[tid]), f"wrong actual observer trace {tid}")
        observed[tid] = hashlib.sha256(line.encode()).hexdigest()
        group_markers += 1
    require(not running and completed == 1, "missing, truncated or duplicate actual observer group")
    require(set(observed) == set(expected), "missing observer witness")
    return observed

def self_test():
    # Parser-only synthetic values, never runtime receipts.
    witnesses = {"toy-a": [1, False], "toy-b": [2, True]}
    markers = [f"{MARKER}\t{key}\t{compact(value)}" for key, value in witnesses.items()]
    good = ["running 1 test", f"test {TEST} ... ok", "successes:",
            f"---- {TEST} stdout ----", *markers, "----",
            "test result: ok. 1 passed; 0 failed"]
    require(len(verify(witnesses, good)) == 2, "synthetic positive failed")
    negatives = {
        "missing": good[:5]+good[6:],
        "duplicate": good[:6]+[markers[0]]+good[6:],
        "wrong-type": [line.replace("[1,false]", "[1,0]") for line in good],
        "wrong-section": [line.replace(f"---- {TEST} stdout ----", "---- unrelated stdout ----") for line in good],
        "truncated": good[:-1],
        "failed-group": good[:-1]+["test result: FAILED. 0 passed; 1 failed"],
    }
    for label, bad in negatives.items():
        try:
            verify(witnesses, bad)
        except (ValueError, KeyError, TypeError):
            print("REJECTED SYNTHETIC:", label)
        else:
            raise ValueError("accepted synthetic negative: " + label)
    expected = terminal_expected()
    require(len(expected) == 30, "terminal Cartesian inventory mismatch")
    terminal_markers = [f"{TERMINAL_MARKER}\t{key}\ttrue" for key in expected]
    terminal_good = ["running 1 test", f"test {TERMINAL_TEST} ... ok", "successes:",
                     f"---- {TERMINAL_TEST} stdout ----", *terminal_markers, "----",
                     "test result: ok. 1 passed; 0 failed"]
    require(len(verify(expected, terminal_good, TERMINAL_MARKER, TERMINAL_TEST)) == 30,
            "synthetic terminal positive failed")
    terminal_negatives = {
        "missing": terminal_good[:4]+terminal_good[5:],
        "duplicate": terminal_good[:4]+terminal_markers[:1]+terminal_good[4:],
        "wrong-coordinate": [line.replace("commit/None/39", "commit/None/42") for line in terminal_good],
        "wrong-type": [line.replace("\ttrue", "\t1") for line in terminal_good],
        "wrong-section": [line.replace(f"---- {TERMINAL_TEST} stdout ----", "---- unrelated stdout ----") for line in terminal_good],
        "skipped": [line.replace(f"test {TERMINAL_TEST} ... ok", f"test {TERMINAL_TEST} ... ignored") for line in terminal_good],
        "truncated": terminal_good[:-1],
    }
    for label, bad in terminal_negatives.items():
        try:
            verify(expected, bad, TERMINAL_MARKER, TERMINAL_TEST)
        except (ValueError, KeyError, TypeError):
            print("REJECTED SYNTHETIC TERMINAL:", label)
        else:
            raise ValueError("accepted synthetic terminal negative: " + label)
    expected = lease_expected()
    require(len(expected) == 72, "lease horizon Cartesian inventory mismatch")
    lease_markers = [f"{LEASE_MARKER}\t{key}\ttrue" for key in expected]
    lease_good = ["running 1 test", f"test {LEASE_TEST} ... ok", "successes:",
                  f"---- {LEASE_TEST} stdout ----", *lease_markers, "----",
                  "test result: ok. 1 passed; 0 failed"]
    require(len(verify(expected, lease_good, LEASE_MARKER, LEASE_TEST)) == 72,
            "synthetic lease positive failed")
    lease_negatives = {
        "missing": lease_good[:4]+lease_good[5:],
        "duplicate": lease_good[:4]+lease_markers[:1]+lease_good[4:],
        "wrong-coordinate": [line.replace("0/0/30/29/29/false/false", "0/0/30/30/29/false/false") for line in lease_good],
        "wrong-type": [line.replace("\ttrue", "\t1") for line in lease_good],
        "wrong-section": [line.replace(f"---- {LEASE_TEST} stdout ----", "---- unrelated stdout ----") for line in lease_good],
        "skipped": [line.replace(f"test {LEASE_TEST} ... ok", f"test {LEASE_TEST} ... ignored") for line in lease_good],
        "truncated": lease_good[:-1],
    }
    for label, bad in lease_negatives.items():
        try:
            verify(expected, bad, LEASE_MARKER, LEASE_TEST)
        except (ValueError, KeyError, TypeError):
            print("REJECTED SYNTHETIC LEASE:", label)
        else:
            raise ValueError("accepted synthetic lease negative: " + label)
    for expected, marker, test, count in (
        (pending_wall_expected(), PENDING_MARKER, PENDING_TEST, 48),
        (post_poll_wall_expected(), POST_POLL_MARKER, POST_POLL_TEST, 32),
    ):
        require(len(expected) == count, "wall cut Cartesian inventory mismatch")
        markers = [f"{marker}\t{key}\ttrue" for key in expected]
        good = ["running 1 test", f"test {test} ... ok", "successes:",
                f"---- {test} stdout ----", *markers, "----",
                "test result: ok. 1 passed; 0 failed"]
        require(len(verify(expected, good, marker, test)) == count, "synthetic wall positive failed")
        negatives = {
            "missing": good[:4]+good[5:],
            "duplicate": good[:4]+markers[:1]+good[4:],
            "wrong-coordinate": good[:4]+[f"{marker}\tunknown-coordinate\ttrue"]+good[5:],
            "wrong-type": [line.replace("\ttrue", "\t1") for line in good],
            "wrong-section": [line.replace(f"---- {test} stdout ----", "---- unrelated stdout ----") for line in good],
            "skipped": [line.replace(f"test {test} ... ok", f"test {test} ... ignored") for line in good],
            "truncated": good[:-1],
        }
        for label, bad in negatives.items():
            try:
                verify(expected, bad, marker, test)
            except (ValueError, KeyError, TypeError):
                print("REJECTED SYNTHETIC WALL:", marker, label)
            else:
                raise ValueError("accepted synthetic wall negative: " + label)
    print("PASS parser-only synthetic controls; no runtime evidence")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixture", type=Path)
    parser.add_argument("--report", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--self-test", action="store_true")
    mode.add_argument("--terminal-cutoff", action="store_true")
    mode.add_argument("--lease-horizon", action="store_true")
    mode.add_argument("--pending-wall", action="store_true")
    mode.add_argument("--post-poll-wall", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        require(args.fixture is None and args.report is None and not args.terminal_cutoff, "synthetic tests cannot use real evidence")
        self_test()
        return
    if args.terminal_cutoff:
        require(args.fixture is None and args.report is not None, "terminal report only")
        expected = terminal_expected()
        require(len(expected) == 30, "terminal Cartesian inventory mismatch")
        observed = verify(expected, args.report.read_text().splitlines(), TERMINAL_MARKER, TERMINAL_TEST)
        print(f"PASS {len(observed)} terminal cutoff assertion-completion coordinates; execution inventory only")
        return
    if args.lease_horizon:
        require(args.fixture is None and args.report is not None, "lease report only")
        expected = lease_expected()
        require(len(expected) == 72, "lease horizon Cartesian inventory mismatch")
        observed = verify(expected, args.report.read_text().splitlines(), LEASE_MARKER, LEASE_TEST)
        print(f"PASS {len(observed)} lease horizon assertion-completion coordinates; execution inventory only")
        return
    if args.pending_wall or args.post_poll_wall:
        require(args.fixture is None and args.report is not None, "wall report only")
        expected, marker, test, count = (
            (pending_wall_expected(), PENDING_MARKER, PENDING_TEST, 48)
            if args.pending_wall else
            (post_poll_wall_expected(), POST_POLL_MARKER, POST_POLL_TEST, 32)
        )
        require(len(expected) == count, "wall cut Cartesian inventory mismatch")
        observed = verify(expected, args.report.read_text().splitlines(), marker, test)
        print(f"PASS {len(observed)} {marker} assertion-completion coordinates; execution inventory only")
        return
    require(args.fixture is not None and args.report is not None, "fixture and report required")
    expected = {}
    for line in args.fixture.read_text().splitlines():
        row = parse(line)
        require(compact(row) == line and row["domain"] == "scheduler_accounting", "bad canonical fixture row")
        require(row["id"] not in expected, "duplicate witness")
        expected[row["id"]] = row["expected"]
    require(len(expected) == 112, "wrong fixture count")
    observed = verify(expected, args.report.read_text().splitlines())
    print(f"PASS {len(observed)} exact accounting marker observations; structure/runtime only, not release admission")

if __name__ == "__main__":
    main()
