#!/usr/bin/env python3
"""Check semantic transition inventory and exact-candidate evidence mappings.

This only verifies completeness against a separately reviewed frozen inventory,
mapping identity and local artifact integrity. It cannot prove the inventory
captures every behavior, authenticate arbitrary logs, or replace proof,
runtime, mutation and CI gates. Open cells never pass admission.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import re
import tempfile
from pathlib import Path

FIELDS = [
    "id", "domain", "public_owner", "transition", "independent_invariant",
    "existing_model", "source_link", "observed_gate", "status",
    "trust_boundary", "required_evidence",
]
DOMAINS = {"Outbox", "Scheduler", "Drafter", "Polling", "Storage V2", "Webhook", "Event ops"}
OPEN = {"gap", "partial", "conditional"}
QUALIFIED = {"source-linked", "approved-external-boundary"}
REGISTRY_SHA256 = "167184aa1428e7cf78ee7bdcf795c05c927bd1de399f7f78e26703ac7d9dc29c"
DEFAULT_ROOT = Path(__file__).resolve().parents[1]
REGISTRY = DEFAULT_ROOT / "verification/cleanroom/semantic-transition-registry.tsv"
MAPPING = DEFAULT_ROOT / "verification/cleanroom/semantic-coverage-mapping.json"


class Invalid(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Invalid(reason)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def exact_fields(obj, keys, label):
    require(isinstance(obj, dict) and set(obj) == set(keys), f"{label}: wrong fields")


def unique_items(items, key, label):
    require(isinstance(items, list) and bool(items), f"{label}: empty or invalid list")
    result = {}
    for item in items:
        require(isinstance(item, dict), f"{label}: invalid item")
        value = item.get(key)
        require(isinstance(value, str) and value.strip(), f"{label}: missing {key}")
        require(value not in result, f"{label}: duplicate {value}")
        result[value] = item
    return result


def read_registry(path, frozen=REGISTRY_SHA256):
    raw = path.read_bytes()
    require(digest(raw) == frozen, "independently frozen registry digest mismatch")
    reader = csv.DictReader(io.StringIO(raw.decode("utf-8")), delimiter="\t")
    require(reader.fieldnames == FIELDS, "registry schema")
    rows = list(reader)
    for row in rows:
        require(set(row) == set(FIELDS) and all(isinstance(v, str) and v.strip() for v in row.values()),
                "empty/extra registry field")
        require(row["status"] in OPEN, "unclassified registry state")
    result = unique_items(rows, "id", "register")
    require({r["domain"] for r in rows} == DOMAINS, "reviewed owner domain missing")
    return result


def no_duplicate_json(pairs):
    result = {}
    for k, v in pairs:
        require(k not in result, f"duplicate JSON key {k}")
        result[k] = v
    return result


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=no_duplicate_json)


def required_kinds(state):
    # A model is an independent requirement even when a runtime refinement
    # crosses an explicitly approved external trust boundary.
    return {"model", "runtime", "ci", "mutation"} | (
        {"proof"} if state == "source-linked" else {"external-assumption"}
    )


def verify_artifact(root, relative, checksum, marker):
    require(isinstance(relative, str) and bool(relative), "artifact path missing")
    p = Path(relative)
    require(not p.is_absolute() and ".." not in p.parts, "artifact path outside evidence directory")
    root = root.resolve(strict=True)
    file = (root / p).resolve(strict=True)
    require(file.is_relative_to(root) and file.is_file(), "artifact path outside evidence directory")
    require(isinstance(checksum, str) and re.fullmatch(r"[a-f0-9]{64}", checksum), "bad SHA256")
    raw = file.read_bytes()
    require(digest(raw) == checksum, "artifact hash mismatch")
    require(isinstance(marker, str) and marker.strip() and "\n" not in marker,
            "exact observation marker required")
    require(raw.decode("utf-8").splitlines().count(marker) == 1, "marker absent or duplicated")
    return str(file), marker


def verify_mapping(rows, mapping, candidate, evidence, admission):
    exact_fields(mapping, {"schema", "registry_sha256", "candidate_sha", "cells"}, "mapping")
    require(mapping["schema"] == 1 and mapping["registry_sha256"] == REGISTRY_SHA256,
            "mapping schema or frozen registry identity")
    cells = unique_items(mapping["cells"], "id", "mapping")
    require(cells.keys() == rows.keys(), "missing or unknown semantic IDs")
    require(isinstance(candidate, str) and re.fullmatch(r"[a-f0-9]{40}", candidate), "exact candidate SHA required")
    require(mapping["candidate_sha"] is None or mapping["candidate_sha"] == candidate,
            "stale mapping candidate")
    receipt_ids = set()
    observations = set()
    qualified = []
    opened = []
    for key, cell in cells.items():
        state = cell.get("state")
        require(isinstance(state, str) and state in OPEN | QUALIFIED, f"{key}: unclassified state")
        exact_fields(cell, {"id", "state", "reason", "evidence"}, key)
        require(isinstance(cell["reason"], str) and cell["reason"].strip(), f"{key}: missing rationale")
        if state in OPEN:
            require(cell["evidence"] == [], f"{key}: open cell contains unsupported readiness claims")
            opened.append(key)
            continue
        require(mapping["candidate_sha"] == candidate, f"{key}: qualified mapping is not exact candidate")
        require(evidence is not None, f"{key}: no evidence directory")
        refs = unique_items(cell["evidence"], "kind", key)
        require(refs.keys() == required_kinds(state), f"{key}: unmatched required evidence kinds")
        for kind, ref in refs.items():
            label = f"{key}/{kind}"
            exact_fields(ref, {"kind", "receipt_id", "candidate_sha", "artifact", "sha256", "marker"}, label)
            require(ref["candidate_sha"] == candidate, f"{label}: stale evidence candidate")
            rid = ref["receipt_id"]
            require(isinstance(rid, str) and rid.strip() and rid not in receipt_ids,
                    f"{label}: absent or reused receipt ID")
            receipt_ids.add(rid)
            observation = verify_artifact(evidence, ref["artifact"], ref["sha256"], ref["marker"])
            require(observation not in observations, f"{label}: reused observation marker")
            observations.add(observation)
        qualified.append(key)
    require(not admission or not opened, "open cells block admission: " + ",".join(opened))
    return qualified, opened


def self_test(rows):
    # These are toy evidence metadata and logs, not Telorite evidence.
    a = "1" * 40
    with tempfile.TemporaryDirectory(prefix="semantic-coverage-selftest-") as tmp:
        evidence = Path(tmp)
        sample_id = next(iter(rows))
        sample = {sample_id: rows[sample_id]}
        refs = []
        for kind in sorted(required_kinds("source-linked")):
            marker = f"synthetic {kind} pass"
            file = evidence / f"{kind}.log"
            raw = (marker + "\n").encode()
            file.write_bytes(raw)
            refs.append({"kind":kind,"receipt_id":f"synthetic-{kind}","candidate_sha":a,
                         "artifact":file.name,"sha256":digest(raw),"marker":marker})
        mapping = {"schema":1,"registry_sha256":REGISTRY_SHA256,"candidate_sha":a,
                   "cells":[{"id":sample_id,"state":"source-linked","reason":"synthetic only","evidence":refs}]}
        assert verify_mapping(sample,mapping,a,evidence,True) == ([sample_id],[])
        def twin():
            return json.loads(json.dumps(mapping))
        def cell(m):
            return m["cells"][0]
        cases = {}
        m = twin(); m["cells"] = []; cases["missing-ID"] = m
        m = twin(); m["cells"].append(m["cells"][0]); cases["duplicate-ID"] = m
        m = twin(); cell(m)["id"] = "UNKNOWN"; cases["unknown-ID"] = m
        m = twin(); cell(m)["state"] = "invented"; cases["unclassified"] = m
        m = twin(); m["candidate_sha"] = "2"*40; cases["stale-mapping"] = m
        m = twin(); cell(m)["state"] = "gap"; cell(m)["evidence"] = []; cases["open-admission"] = m
        m = twin(); cell(m)["evidence"].pop(); cases["missing-evidence"] = m
        m = twin(); cell(m)["evidence"].append(cell(m)["evidence"][0]); cases["duplicate-kind"] = m
        m = twin(); cell(m)["evidence"][0]["kind"] = "wrong"; cases["unmatched-kind"] = m
        m = twin(); cell(m)["evidence"][0]["candidate_sha"] = "2"*40; cases["stale-evidence"] = m
        m = twin(); cell(m)["evidence"][0]["sha256"] = "0"*64; cases["wrong-digest"] = m
        m = twin(); cell(m)["evidence"][0]["marker"] = "not in artifact"; cases["missing-observation"] = m
        m = twin(); cell(m)["evidence"][1]["receipt_id"] = cell(m)["evidence"][0]["receipt_id"]; cases["reused-receipt"] = m
        m = twin(); cell(m)["evidence"][0]["artifact"] = "../outside"; cases["out-of-scope-artifact"] = m
        for label, bad in cases.items():
            try:
                verify_mapping(sample,bad,a,evidence,True)
            except Invalid:
                print("REJECTED:",label)
            else:
                raise RuntimeError(f"negative control accepted: {label}")
        print(f"PASS synthetic complete metadata + {len(cases)} rejection controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--registry", type=Path, default=REGISTRY)
    parser.add_argument("--mapping", type=Path, default=MAPPING)
    parser.add_argument("--candidate-sha", required=True)
    parser.add_argument("--evidence-dir", type=Path)
    parser.add_argument("--admission", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    try:
        rows = read_registry(args.registry)
        if args.self_test:
            self_test(rows)
        qualified, opened = verify_mapping(
            rows, read_json(args.mapping), args.candidate_sha, args.evidence_dir, args.admission
        )
        print(f"Inventory: {len(rows)} cells; {len(qualified)} mapped structurally, {len(opened)} open")
        print("PASS structure only — real proof/CI authenticity requires independent verification")
        return 0
    except (Invalid, OSError, UnicodeError, json.JSONDecodeError) as err:
        print(f"FAIL: {err}")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
