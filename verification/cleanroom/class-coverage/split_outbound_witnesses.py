#!/usr/bin/env python3
"""Deterministic independent fixture projection; never consumes runtime output."""
import argparse
from pathlib import Path
import check_class_coverage as C
p=argparse.ArgumentParser();p.add_argument("--input",type=Path,required=True);p.add_argument("--output-dir",type=Path,required=True);a=p.parse_args()
ws=C.rows(a.input.read_bytes());by={"scheduler":[],"outbox":[]};seen=set()
for w in ws:
    C.exact(w,"id domain inputs transitions expected","witness")
    C.require(w["domain"] in by and w["id"] not in seen,"unknown domain/duplicate ID")
    seen.add(w["id"]);by[w["domain"]].append(w)
C.require(all(by.values()),"missing independent domain")
for domain,rows in by.items():
    with (a.output_dir/(domain+".witnesses.jsonl")).open("xb") as f:
        f.write(("\n".join(C.canon(w) for w in rows)+"\n").encode())
