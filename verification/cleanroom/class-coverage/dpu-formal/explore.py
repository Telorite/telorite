"""Deterministic bounded shortest-path worklist, exact class/pair census."""
import argparse,collections,copy,gzip,hashlib,json,time
from dataclasses import asdict,replace
from pathlib import Path
from model import *
ROOT=Path(__file__).parent
DEPTH=10
def canon(x): return json.dumps(x,sort_keys=True,separators=(",",":"),ensure_ascii=False)
def sha(x): return hashlib.sha256(canon(x).encode()).hexdigest()
def state_view(s):
    v=asdict(s)
    del v["caps"]
    return v
def capkey(s):
    c=s.caps
    return f"e{int(c.expires)}s{int(c.scheduler)}-{c.skip}-c{int(c.cleanup)}"
def state_class(s):
    return "|".join((capkey(s),s.phase,s.active.op if s.active else "-",s.receipt,
                     "equal" if equal(s) else "different","due" if due(s) else "not_due",
                     "primary" if s.primary else "no_primary",
                     "retry_left" if s.active and s.active.retries else "no_retry"))
def edge_class(s,e,t,o):
    disp=o["observer"][0]["disposition"] if o["observer"] else "-"
    compl=next((x["completion"] for x in o["permit"] if x["completion"]!="Granted"),"-")
    return "|".join((state_class(s),e,t.phase,disp,compl,"skip" if o["local_skip"] else "-",o["penalty"] or "-"))
def pair_class(s,e,t,e2,q):
    # Adjacent event/phase/op classes, not an arbitrary sequence count.
    return "|".join((e,e2,s.phase,t.phase,q.phase,
                     s.active.op if s.active else "-",t.active.op if t.active else "-",
                     "due" if due(s) else "not_due"))

def walk():
    seen={}
    queue=collections.deque()
    for s in seeds():
        seen[s]=(0,None,None)
        queue.append(s)
    classes={}
    event_grid=collections.defaultdict(lambda:[0,0])
    state_grid=collections.Counter()
    pair_grid=collections.defaultdict(lambda:[0,0])
    edge_counts=collections.Counter()
    pair_counts=collections.Counter()
    depth_grid=collections.Counter()
    controls=collections.Counter()
    oracle_rows=collections.Counter()
    def projection(s,e,t,o):
        # Finite cross-language semantic projection, independent of raw implementation.
        oldheld=s.phase in HELD
        newheld=t.phase in HELD
        completion=[x for x in o["permit"] if x["completion"]!="Granted"]
        grant=any(x["completion"]=="Granted" for x in o["permit"])
        # 37 booleans for exact contract checker in Kernel.lean.
        return tuple(map(int,(
            bool(invariant(s)),bool(invariant(t)),s.phase=="terminal",
            oldheld,newheld,bool(completion),len(completion)==1 and completion[0]["op"]==s.active.op if completion else False,
            grant,s.phase=="waiting" and t.phase=="granted",
            bool(o["backend_calls"]),s.phase=="granted" and t.phase=="started",
            any(x["completion"]=="NoRequest" for x in completion),s.phase=="granted",
            o["local_skip"],equal(s),due(s),o["flush"] is not None,
            equal(t) and not due(t) and o["flush"]==t.revision,
            bool(s.active and s.active.op=="cleanup"),t.primary==s.primary and o["primary"] is None,
            e in {"refuse","expire"},len(o["observer"])==1 and o["observer"][0]=={"kind":"error","op":s.active.op,"disposition":"scheduler_refused" if e=="refuse" else "admission_expired","certainty":"not_attempted"} if e in {"refuse","expire"} else False,
            e.startswith("reply_retry"),o["penalty"]=="scheduler_matching_receipt",any(x["completion"]=="RetryAfter" for x in completion),
            o["penalty"]=="worker_local",
            t.now>=s.now and t.revision>=s.revision,
            e in {"reply_ambiguous","reply_timeout"} and s.active.op in PREVIEW,t.receipt=="unknown",
            e=="wake",s.phase=="backoff" and s.now>=s.retry_at,
            t.phase=="backoff" and e.startswith("reply_retry"),
            t.retry_at>s.now and bool(t.active and s.active and t.active.retries<s.active.retries),
            o["metrics"]==[{**{k:v for k,v in x.items() if k!="kind"},"count":1} for x in o["observer"]],
            e in {"reply_ambiguous","reply_timeout"},
            s.phase=="started" and o["observer"]==[{"kind":"error","op":s.active.op,"disposition":"backend_timeout" if e=="reply_timeout" else "backend_ambiguous","certainty":"uncertain"}] if e in {"reply_ambiguous","reply_timeout"} else False,
            s.caps.scheduler,
        )))
    def mutation_controls(s,e,t,o):
        def test(name, q, obs):
            errors=check(s,e,q,obs)
            assert errors,(name,s,e,q,obs)
            controls[name]+=1
        if e=="flush" and not s.caps.scheduler and equal(s) and not due(s):
            m=obs();m["local_skip"]=True;m["flush"]=s.revision
            test("legacy_illegal_noop_optimization",s,m)
        if e=="flush" and due(s) and equal(s):
            m=obs(); m["local_skip"]=True;m["flush"]=s.revision
            test("due_equal_local_skip",s,m)
        if e in {"refuse","expire"}:
            m=copy.deepcopy(o)
            m["observer"][0]["certainty"]="uncertain";m["observer"][0]["disposition"]="backend_timeout"
            m["metrics"][0].update(certainty="uncertain",disposition="backend_timeout")
            test("prestart_reported_backend_timeout",t,m)
            m=copy.deepcopy(o);m["observer"][0]["disposition"]="backend_timeout";m["metrics"][0]["disposition"]="backend_timeout"
            test("prestart_wrong_class_only",t,m)
        if e=="reply_timeout":
            m=copy.deepcopy(o);m["observer"][0]["certainty"]="not_attempted";m["metrics"][0]["certainty"]="not_attempted"
            test("started_timeout_reported_not_attempted",t,m)
        if e in {"reply_ambiguous","reply_timeout"} and s.active.op in PREVIEW and s.receipt=="confirmed":
            q=replace(t,receipt=s.receipt,receipt_payload=s.receipt_payload,receipt_at=s.receipt_at,address=s.address)
            test("stale_receipt_after_ambiguous",q,o)
        if s.phase=="started" and e.startswith("reply_"):
            m=copy.deepcopy(o);m["permit"][0]["completion"]="NoRequest"
            test("refund_after_start",t,m)
        if s.phase in HELD and t.phase not in HELD:
            m=copy.deepcopy(o);m["permit"]=[]
            test("missing_permit_completion",t,m)
        if s.active and s.active.op=="cleanup" and s.primary:
            q=replace(t,primary=("finish","ambiguous"))
            test("cleanup_overwrites_primary",q,o)
        if e.startswith("reply_retry"):
            m=copy.deepcopy(o);m["penalty"]="worker_local" if o["penalty"]=="scheduler_matching_receipt" else "scheduler_matching_receipt"
            test("contradictory_retry_owner",t,m)
            if t.phase=="backoff":
                q=replace(t,retry_at=s.now,active=s.active)
                test("retry_zero_progress",q,o)
        if o["metrics"]:
            m=copy.deepcopy(o);m["metrics"]=[]
            test("observer_metric_omitted",t,m)
        if o["backend_calls"]:
            m=copy.deepcopy(o);m["backend_calls"]=[]
            test("missing_typed_backend_start",t,m)
    states=0;edges=0
    while queue:
        s=queue.popleft();d,_,_=seen[s];states+=1
        depth_grid[d]+=1
        state_grid[state_class(s)]+=1
        assert not invariant(s),(s,invariant(s))
        if d>=DEPTH: continue
        for e in EVENTS:
            r=raw(s,e)
            event_grid[e][bool(r)]+=1
            if r is None: continue
            t,o=r; edges+=1
            errors=check(s,e,t,o)
            assert not errors,(s,e,t,o,errors)
            k=edge_class(s,e,t,o)
            edge_counts[k]+=1
            classes.setdefault(("edge",k),(s,(e,)))
            oracle_rows[projection(s,e,t,o)]+=1
            mutation_controls(s,e,t,o)
            if t not in seen:
                seen[t]=(d+1,s,e)
                queue.append(t)
            if d<DEPTH-1:
                for e2 in EVENTS:
                    r2=raw(t,e2)
                    pair_grid[e+"->"+e2][bool(r2)]+=1
                    if r2 is None: continue
                    q,o2=r2
                    p=pair_class(s,e,t,e2,q)
                    pair_counts[p]+=1
                    classes.setdefault(("pair",p),(s,(e,e2)))
        if states%20000==0: print("worklist",states,len(seen),edges,flush=True)
    # Terminal is absorbing in the domain, validate negative control explicitly.
    for s in seen:
        if s.phase=="terminal":
            assert all(raw(s,e) is None for e in EVENTS)
            errs=check(s,"push:A",replace(s,phase="idle"),obs())
            assert "terminal_reopened" in errs
            controls["terminal_reopened"]+=1
    assert all(controls[name] for name in (
        "due_equal_local_skip","prestart_reported_backend_timeout","stale_receipt_after_ambiguous",
        "refund_after_start","missing_permit_completion","cleanup_overwrites_primary",
        "contradictory_retry_owner","retry_zero_progress","observer_metric_omitted",
        "missing_typed_backend_start","terminal_reopened","prestart_wrong_class_only","started_timeout_reported_not_attempted","legacy_illegal_noop_optimization"))
    print("worklist complete",states,edges,len(edge_counts),len(pair_counts),len(oracle_rows),flush=True)
    return seen,classes,state_grid,event_grid,pair_grid,edge_counts,pair_counts,depth_grid,controls,oracle_rows,edges

def path(seen,s):
    es=[]
    while seen[s][1] is not None:
        _,p,e=seen[s]; es.append(e);s=p
    return s,tuple(reversed(es))
def generate():
    data=walk()
    seen,classes,sg,eg,pg,ec,pc,dg,controls,oracle,edges=data
    witnesses={}
    grid={}
    for (typ,k),(s,tail) in sorted(classes.items()):
        init,es=path(seen,s);es+=tail
        identity={"caps":asdict(init.caps),"events":es}
        ident="DRA2-"+sha(identity)[:20]
        grid[typ+"|"+k]={"count":(ec if typ=="edge" else pc)[k],"trace_id":ident}
        if ident not in witnesses:
            p=init;steps=[]
            for e in es:
                q,o=raw(p,e);assert not check(p,e,q,o)
                steps.append({"event":e,"expected":{"state":state_view(q),"observation":o}})
                p=q
            witnesses[ident]={"schema":"drafter-abstract-v2","trace_id":ident,"caps":asdict(init.caps),"steps":steps}
    with (ROOT/"abstract-traces.jsonl.gz").open("wb") as f:
        with gzip.GzipFile(filename="",mode="wb",fileobj=f,mtime=0,compresslevel=6) as z:
            for _,r in sorted(witnesses.items()): z.write((canon(r)+"\n").encode())
    summary={"schema":"drafter-coverage-v2","max_depth":DEPTH,"domain":{"max_time":MAX_TIME,"max_revision":MAX_REV,"max_segment":MAX_SEG,"caps":len(seeds())},
             "states":len(seen),"valid_edges":edges,"edge_classes":len(ec),"pair_classes":len(pc),
             "selected_traces":len(witnesses),"depth_grid":dict(dg),"state_classes":dict(sorted(sg.items())),
             "event_grid":{"columns":["invalid","valid"],"rows":dict(sorted(eg.items()))},
             "adjacent_event_grid":{"columns":["invalid_second","valid_second"],"rows":dict(sorted(pg.items()))},
             "class_witnesses":grid,"negative_controls":dict(sorted(controls.items())),
             "lean_projection_unique_rows":len(oracle),"lean_projection_total_edges":sum(oracle.values())}
    (ROOT/"coverage.json").write_text(canon(summary)+"\n")
    # Cross-language checker gets every unique projection row/count, not one
    # cherry-picked trace per class. Stable sorted data.
    (ROOT/"projection.tsv").write_text("".join("".join(map(str,row))+"\t"+str(n)+"\n" for row,n in sorted(oracle.items())))
    print("summary", {k:summary[k] for k in ("states","valid_edges","edge_classes","pair_classes","selected_traces","lean_projection_unique_rows","lean_projection_total_edges")})
    print("negative controls",dict(sorted(controls.items())))

if __name__=="__main__": generate()
