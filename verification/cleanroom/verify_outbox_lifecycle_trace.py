#!/usr/bin/env python3
"""Verify local actual outbox lifecycle marker inventory; no source or runtime writes."""
import argparse
import hashlib
import json
import re
from pathlib import Path

MARKER = "OUTBOX_LIFECYCLE_TRACE_RAW"
TEST = "outbound::outbox::tests::lifecycle_classes::independent_outbox_lifecycle_class_traces"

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

def verify(expected, report):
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
        if line.startswith("test " + TEST + " ... "):
            require(running and line == f"test {TEST} ... ok", "named observer failed or skipped")
            group_test += 1
        if line.startswith("---- ") and line.endswith(" stdout ----"):
            section = line == f"---- {TEST} stdout ----"
            if section:
                require(running, "observer stdout outside test group")
                group_section += 1
            continue
        if line.startswith("test result:"):
            require(running, "test result outside group")
            if group_test or group_section or group_markers:
                require(line.startswith("test result: ok."), "outbox lifecycle test group failed")
                require(group_test == group_section == 1 and group_markers == len(expected),
                        "observer test/section/marker count mismatch")
                completed += 1
            running = section = False
            continue
        if line == "----":
            section = False
        if MARKER not in line:
            continue
        fields = line.split("\t", 2)
        require(len(fields) == 3 and fields[0] == MARKER and running and section,
                "marker outside exact observer stdout")
        _, tid, payload = fields
        require(tid in expected and tid not in observed, f"unknown or duplicate outbox lifecycle trace {tid}")
        require(compact(parse(payload)) == compact(expected[tid]), f"wrong actual outbox lifecycle trace {tid}")
        observed[tid] = hashlib.sha256(line.encode()).hexdigest()
        group_markers += 1
    require(not running and completed == 1, "missing, truncated or duplicate actual observer group")
    require(set(observed) == set(expected), "missing outbox lifecycle witness")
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
    print("PASS parser-only synthetic controls; no runtime evidence")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixture", type=Path)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        require(args.fixture is None and args.report is None, "synthetic tests cannot use real evidence")
        self_test()
        return
    require(args.fixture is not None and args.report is not None, "fixture and report required")
    expected = {}
    for line in args.fixture.read_text().splitlines():
        row = parse(line)
        require(compact(row) == line and row["domain"] == "outbox_lifecycle", "bad canonical fixture row")
        require(row["id"] not in expected, "duplicate witness")
        expected[row["id"]] = row["expected"]
    require(len(expected) == 64, "wrong fixture count")
    observed = verify(expected, args.report.read_text().splitlines())
    print(f"PASS {len(observed)} exact outbox lifecycle marker observations; structure/runtime only, not release admission")

if __name__ == "__main__":
    main()
