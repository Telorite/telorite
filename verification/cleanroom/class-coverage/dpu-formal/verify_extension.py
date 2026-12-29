"""Recompute every stable extension class witness against the composed model."""
import json,gzip,hashlib
from dataclasses import asdict
from pathlib import Path
import model as m
import extension as x
R=Path(__file__).parent
def canon(v):return json.dumps(v,sort_keys=True,separators=(",",":"),ensure_ascii=False)
def decode(d):
    d=dict(d); b=dict(d.pop("base")); b["caps"]=m.Caps(**b["caps"])
    b["active"]=m.Active(**b["active"]) if b["active"] is not None else None
    b["primary"]=tuple(b["primary"]) if b["primary"] is not None else None
    return x.Ext(m.State(**b),**d)
def key(s,e,t,o):
    a=s.base.active
    return "|".join((str(s.base.caps.scheduler),str(s.base.caps.cleanup),str(s.native),str(s.chosen_id),
        a.op if a else "-",x.stage(s),e,x.stage(t),s.requested_class,s.permit_class or "-",
        str(s.attempt>0),"due" if s.base.now>=s.deadline else "before",
        str(s.generation),o["pre_request"]["kind"] if o["pre_request"] else "-"))
cov=json.loads((R/"handoff-coverage.json").read_text())
assert sum(cov["depth_grid"].values())==cov["states"]
assert set(cov["event_grid"]["rows"])==set(x.EVENTS)
assert sum(v[1] for v in cov["event_grid"]["rows"].values())==cov["valid_edges"]
assert sum(v[0]+v[1] for v in cov["event_grid"]["rows"].values())==len(x.EVENTS)*(cov["states"]-cov["depth_grid"][str(x.MAX_DEPTH)])
assert sum(v["count"] for v in cov["class_witnesses"].values())==cov["valid_edges"]
assert len(cov["class_witnesses"])==cov["edge_classes"]
assert all(v>0 for v in cov["negative_controls"].values())
seen={};cuts=0;fallback_starts=0;reclassified_retry_starts=0;chosen_same_id=0
with gzip.open(R/"handoff-traces.jsonl.gz","rt") as f:
    for line in f:
        row=json.loads(line);assert row["schema"]=="drafter-handoff-v1"
        es=[v["event"] for v in row["steps"]]
        id="DHE-"+hashlib.sha256(canon({"initial":row["initial"],"events":es}).encode()).hexdigest()[:20]
        assert id==row["trace_id"] and id not in seen and 0<len(es)<=x.MAX_DEPTH
        s=decode(row["initial"]);assert s in x.seeds()
        for step in row["steps"]:
            e=step["event"];t,o=x.raw(s,e)
            assert not x.check(s,e,t,o)
            assert canon(step["expected"])==canon({"state":asdict(t),"observation":o})
            cuts+=1
            if o["start_path"]=="returned_fallback":fallback_starts+=1
            if o["actual_start_class"]=="B" and s.attempt>0:reclassified_retry_starts+=1
            if o["generation_change"] and s.chosen_id==s.draft_id:chosen_same_id+=1
            k=key(s,e,t,o);s=t
        seen[id]=k
assert len(seen)==cov["selected_traces"]
assert set(seen)=={v["trace_id"] for v in cov["class_witnesses"].values()}
for k,v in cov["class_witnesses"].items():assert seen[v["trace_id"]]==k
assert fallback_starts>0 and reclassified_retry_starts>0 and chosen_same_id>0
print(f"Verified {len(seen)} exact extension class bindings, {cuts} literal cuts; fallback starts={fallback_starts}, reclassified retry starts={reclassified_retry_starts}, selected-same-id generation transitions={chosen_same_id}")
