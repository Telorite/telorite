"""Verify frozen class witness coverage/IDs and every selected expected cut."""
import collections,gzip,json,hashlib
from pathlib import Path
from explore import canon,sha,state_view,edge_class,pair_class,DEPTH
from model import Caps,State,EVENTS,raw,check,seeds
R=Path(__file__).parent
coverage=json.loads((R/"coverage.json").read_text())
assert coverage["max_depth"]==DEPTH
assert sum(coverage["state_classes"].values())==coverage["states"]
assert sum(coverage["depth_grid"].values())==coverage["states"]
assert coverage["depth_grid"]["0"]==len(seeds())
assert set(coverage["event_grid"]["rows"])==set(EVENTS)
assert sum(n[1] for n in coverage["event_grid"]["rows"].values())==coverage["valid_edges"]
assert sum(n[0]+n[1] for n in coverage["event_grid"]["rows"].values())==len(EVENTS)*(coverage["states"]-coverage["depth_grid"][str(DEPTH)])
grid=coverage["class_witnesses"]
assert sum(v["count"] for k,v in grid.items() if k.startswith("edge|"))==coverage["valid_edges"]
assert sum(v["count"] for k,v in grid.items() if k.startswith("pair|"))==sum(n[1] for n in coverage["adjacent_event_grid"]["rows"].values())
assert sum(k.startswith("edge|") for k in grid)==coverage["edge_classes"]
assert sum(k.startswith("pair|") for k in grid)==coverage["pair_classes"]
assert all(v["count"]>0 for v in grid.values())
assert all(n>0 for n in coverage["negative_controls"].values())
expected_ids={v["trace_id"] for v in grid.values()}
seen={}
cuts=0
with gzip.open(R/"abstract-traces.jsonl.gz","rt") as f:
    for line in f:
        row=json.loads(line)
        assert row["schema"]=="drafter-abstract-v2"
        es=tuple(x["event"] for x in row["steps"])
        assert 0<len(es)<=DEPTH
        ident="DRA2-"+sha({"caps":row["caps"],"events":es})[:20]
        assert row["trace_id"]==ident and ident not in seen
        s=State(Caps(**row["caps"]))
        prev=None; edge=None; pair=None
        for step in row["steps"]:
            e=step["event"]
            q,o=raw(s,e)
            assert not check(s,e,q,o)
            assert canon(step["expected"])==canon({"state":state_view(q),"observation":o})
            edge="edge|"+edge_class(s,e,q,o)
            if prev:
                ps,pe,pt=prev
                assert pt==s
                pair="pair|"+pair_class(ps,pe,pt,e,q)
            prev=(s,e,q);s=q;cuts+=1
        seen[ident]={edge,pair}
assert set(seen)==expected_ids
assert len(seen)==coverage["selected_traces"]
for key,value in grid.items():
    assert key in seen[value["trace_id"]],(key,value)
rows=(R/"projection.tsv").read_text().splitlines()
counts={row.split("\t")[0]:int(row.split("\t")[1]) for row in rows}
assert len(counts)==len(rows)==coverage["lean_projection_unique_rows"]
assert sum(counts.values())==coverage["lean_projection_total_edges"]==coverage["valid_edges"]
assert all(len(k)==37 and set(k)<={"0","1"} and v>0 for k,v in counts.items())
public=[]
for line in (R/"public-traces.jsonl").read_text().splitlines():
    row=json.loads(line)
    identity={"caps":row["caps"],"steps":[{"action":s["action"],"script":s["script"]} for s in row["steps"]]}
    assert row["trace_id"]=="DPU2-"+sha(identity)[:16]
    assert all(s["expected"]=={} for s in row["steps"] if s["action"]["kind"]=="push")
    public.append(row)
assert len(public)==len({r["trace_id"] for r in public})==48
print(f"Verified {len(seen)} exact unique shortest-class witnesses, {cuts} literal expected cuts; {len(grid)} class bindings; {len(public)} public projections; no duplicate/missing/extra IDs")
conf=json.loads((R/"conflicts.json").read_text())
assert conf["ordered_pairs"]==len(conf["grid"])
neg={}
for line in (R/"negative-conflict-traces.jsonl").read_text().splitlines():
    row=json.loads(line)
    es=[x["event"] for x in row["steps"]]
    ident="DRN2-"+sha({"caps":row["caps"],"events":es})[:20]
    assert ident==row["trace_id"] and ident not in neg and len(es)<=DEPTH
    s=State(Caps(**row["caps"]))
    for step in row["steps"][:-1]:
        t,o=raw(s,step["event"])
        assert not check(s,step["event"],t,o)
        assert canon(step["expected"])==canon({"state":state_view(t),"observation":o})
        s=t
    assert raw(s,es[-1]) is None
    assert canon(row["steps"][-1]["expected"])==canon({"legal":False,"state":state_view(s)})
    neg[ident]=es[-2]+"->"+es[-1]
neg_expected=set()
for k,x in conf["grid"].items():
    assert [x["invalid_count"],x["valid_count"]]==coverage["adjacent_event_grid"]["rows"].get(k,[0,0])
    assert sum(c["count"] for c in x["valid_classes"])==x["valid_count"]
    for c in x["valid_classes"]:
        assert grid[c["class"]]=={"trace_id":c["trace_id"],"count":c["count"]}
    if x["invalid_count"]:
        ident=x["negative_witness"]
        assert neg[ident]==k
        neg_expected.add(ident)
    else: assert x["negative_witness"] is None
assert neg_expected==set(neg)
print(f"Verified {len(conf['grid'])} named ordered conflict pairs and {len(neg)} exact negative conflict witnesses")
