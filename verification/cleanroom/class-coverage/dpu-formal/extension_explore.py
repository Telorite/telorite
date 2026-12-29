"""Finite exact-state extension search; canonical stable class witnesses."""
import collections,copy,gzip,hashlib,json
from dataclasses import asdict,replace
from pathlib import Path
import extension as x
R=Path(__file__).parent
def canon(v):return json.dumps(v,sort_keys=True,separators=(",",":"),ensure_ascii=False)
def ident(v):return "DHE-"+hashlib.sha256(canon(v).encode()).hexdigest()[:20]
def cls(s,e,t,o):
    a=s.base.active
    return "|".join((str(s.base.caps.scheduler),str(s.base.caps.cleanup),str(s.native),str(s.chosen_id),
        a.op if a else "-",x.stage(s),e,x.stage(t),s.requested_class,s.permit_class or "-",
        str(s.attempt>0),"due" if s.base.now>=s.deadline else "before",
        str(s.generation),o["pre_request"]["kind"] if o["pre_request"] else "-"))
seen={s:(0,None,None) for s in x.seeds()}
queue=collections.deque(x.seeds())
edge_grid=collections.defaultdict(lambda:[0,0])
classes={};counts=collections.Counter();pairs=collections.defaultdict(lambda:[0,0])
controls=collections.Counter();depth=collections.Counter();state_count=0;edges=0
def mut(s,e,t,o):
    def bad(name,q,obs):
        errs=x.check(s,e,q,obs)
        assert errs,(name,s,e,q,obs)
        controls[name]+=1
    if o["handoff_returned"]:
        z=copy.deepcopy(o);z["permit"]=[{"op":s.base.active.op,"completion":"NoRequest"}];bad("ordinary_fallback_early_refund",t,z)
        z=copy.deepcopy(o);z["handoff_returned"]["deadline"]+=1;bad("ordinary_fallback_deadline_restarted",t,z)
    if o["pre_request"]:
        z=copy.deepcopy(o);z["permit"][0]["completion"]="CancelledAfterGrant";bad("unused_handoff_not_refunded",t,z)
        z=copy.deepcopy(o);z["pre_request"]["deadline"]+=1;bad("handoff_deadline_restarted",t,z)
        z=copy.deepcopy(o);z["observer"][0]["certainty"]="uncertain";z["metrics"][0]["certainty"]="uncertain";bad("handoff_misclassified_unknown",t,z)
    if e=="grant" and s.attempt>0 and s.requested_class=="B":
        z=copy.deepcopy(o);z["grant_class"]="A";bad("retry_stale_requested_class",replace(t,permit_class="A"),z)
    if o["backend_calls"] and s.base.caps.scheduler:
        z=copy.deepcopy(o);z["actual_start_class"]="B" if s.requested_class=="A" else "A";bad("start_wrong_class",t,z)
        errs=x.check(replace(s,transferred=False,fallback=False),e,t,o)
        assert "start_without_valid_handoff" in errs
        controls["start_without_transfer_or_fallback"]+=1
    if o["generation_change"]:
        bad("native_commit_no_generation_change",replace(t,generation=s.generation),o)
        if s.chosen_id is not None:
            bad("caller_selected_id_ignored",replace(t,draft_id=1-s.chosen_id),o)
    if e=="reply_reject" and s.native and s.base.active.op=="commit":
        bad("native_rejected_commit_rotates",replace(t,generation=s.generation+1),o)
while queue:
    s=queue.popleft();d=seen[s][0];depth[d]+=1;state_count+=1
    assert not x.inv(s),(s,x.inv(s))
    if d>=x.MAX_DEPTH:continue
    for e in x.EVENTS:
        r=x.raw(s,e);edge_grid[e][bool(r)]+=1
        if not r:continue
        t,o=r;edges+=1
        errs=x.check(s,e,t,o);assert not errs,(s,e,t,o,errs)
        k=cls(s,e,t,o);counts[k]+=1;classes.setdefault(k,(s,e))
        mut(s,e,t,o)
        if t not in seen:seen[t]=(d+1,s,e);queue.append(t)
        if d<x.MAX_DEPTH-1:
            for e2 in x.EVENTS:pairs[e+"->"+e2][x.raw(t,e2) is not None]+=1
assert set(controls)=={"unused_handoff_not_refunded","handoff_deadline_restarted","handoff_misclassified_unknown",
"retry_stale_requested_class","start_wrong_class","start_without_transfer_or_fallback","native_commit_no_generation_change",
"ordinary_fallback_early_refund","ordinary_fallback_deadline_restarted",
"caller_selected_id_ignored","native_rejected_commit_rotates"},controls
witnesses={};grid={}
for k,(s,e) in sorted(classes.items()):
    es=[e]
    while seen[s][1] is not None:
        _,parent,pe=seen[s];es.append(pe);s=parent
    es.reverse()
    initial=asdict(s);id=ident({"initial":initial,"events":es})
    grid[k]={"count":counts[k],"trace_id":id}
    if id in witnesses:continue
    steps=[];p=s
    for ev in es:
        q,o=x.raw(p,ev);assert not x.check(p,ev,q,o)
        steps.append({"event":ev,"expected":{"state":asdict(q),"observation":o}});p=q
    witnesses[id]={"schema":"drafter-handoff-v1","trace_id":id,"initial":initial,"steps":steps}
with (R/"handoff-traces.jsonl.gz").open("wb") as f:
    with gzip.GzipFile(filename="",mode="wb",fileobj=f,mtime=0) as z:
        for id,row in sorted(witnesses.items()):z.write((canon(row)+"\n").encode())
coverage={"schema":"drafter-handoff-coverage-v1","max_depth":x.MAX_DEPTH,"seeds":len(x.seeds()),"states":state_count,
          "valid_edges":edges,"edge_classes":len(counts),"selected_traces":len(witnesses),
          "depth_grid":dict(depth),"event_grid":{"columns":["invalid","valid"],"rows":dict(sorted(edge_grid.items()))},
          "adjacent_grid":{"columns":["invalid_second","valid_second"],"rows":dict(sorted(pairs.items()))},
          "class_witnesses":grid,"negative_controls":dict(sorted(controls.items()))}
(R/"handoff-coverage.json").write_text(canon(coverage)+"\n")
print({k:coverage[k] for k in ("seeds","states","valid_edges","edge_classes","selected_traces","depth_grid","negative_controls")})
