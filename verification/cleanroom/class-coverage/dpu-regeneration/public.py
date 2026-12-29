"""Generate first quiescent public projection from the composed abstract model."""
import hashlib,json
from dataclasses import asdict
from pathlib import Path
from model import seeds, raw, check, due

ROOT=Path(__file__).parent
def canon(x): return json.dumps(x,sort_keys=True,separators=(",",":"),ensure_ascii=False)
def apply(s,e):
    q,o=raw(s,e)
    errs=check(s,e,q,o)
    assert not errs,(s,e,q,o,errs)
    return q,o

def settle(s,e):
    s,o=apply(s,e)
    observations=[o]
    while s.phase in {"waiting","granted","started"}:
        event={"waiting":"grant","granted":"start","started":"reply_ok"}[s.phase]
        s,o=apply(s,event)
        observations.append(o)
    return s,observations

def project(s,observations,action_kind):
    calls=[]; permits=[]
    for o in observations:
        for x in o["backend_calls"]:
            op="preview" if x["op"] in {"preview","refresh"} else x["op"]
            payload=x["payload"] if op=="preview" else "F" if op in {"finish","commit"} else None
            calls.append({"op":op,"payload":payload})
        for x in o["permit"]:
            if x["completion"]=="Granted": continue
            op="preview" if x["op"] in {"preview","refresh"} else x["op"]
            if op=="cleanup" and not s.caps.scheduler: continue
            if op=="abort" and not (s.caps.scheduler and s.caps.cleanup): continue
            permits.append({"op":op,"completion":x["completion"]})
    script=[{"op":x["op"],"result":"confirmed"} for x in calls]
    result=None
    if action_kind=="flush":
        assert any(o["flush"] is not None for o in observations)
        result={"kind":"flush_confirmed"}
    elif action_kind in {"commit","finish","abort"}:
        assert any(o["primary"] and o["primary"]["outcome"]=="confirmed" for o in observations)
        result={"kind":action_kind+"_confirmed"}
    return script,{"backend_calls":calls,"permit":permits,"outcome":result}

rows=[]
for i,s in enumerate(seeds()):
    steps=[]
    def push(s,p):
        s,o=apply(s,"push:"+p)
        assert not any([o["backend_calls"],o["permit"],o["observer"]])
        steps.append({"action":{"kind":"push","payload":p},"script":[],"expected":{}})
        return s
    def run(s,kind):
        s,observations=settle(s,kind)
        script,expected=project(s,observations,kind)
        a={"kind":kind}
        if kind in {"commit","finish"}: a["payload"]="F"
        steps.append({"action":a,"script":script,"expected":expected})
        return s
    s=push(s,"A")
    s=run(s,"flush")
    s=push(s,"A")
    s=run(s,"flush")
    s,clock=apply(s,"tick")
    observations=[clock]
    if due(s):
        s,x=settle(s,"refresh_tick")
        observations+=x
    script,expected=project(s,observations,"advance")
    steps.append({"action":{"kind":"advance","ms":6000},"script":script,"expected":expected})
    # MAX_REV=2 in abstract bounded domain: changed content is represented by
    # a separate branch rather than a third push; see changed branch below.
    terminal=("commit","finish","abort")[i%3]
    s=run(s,terminal)
    caps=asdict(s.caps)
    ident="DPU2-"+hashlib.sha256(canon({"caps":caps,"steps":[{"action":x["action"],"script":x["script"]} for x in steps]}).encode()).hexdigest()[:16]
    rows.append({"schema":"drafter-public-v2","trace_id":ident,"caps":caps,"steps":steps})
    # Branch from initial state: changed second revision (A->B), quiescent
    # control independent of equal branch, same cap combination.
    from model import State
    s=State(s.caps)
    steps=[]
    s=push(s,"A")
    s=run(s,"flush")
    s=push(s,"B")
    s=run(s,"flush")
    s=run(s,terminal)
    ident="DPU2-"+hashlib.sha256(canon({"caps":caps,"steps":[{"action":x["action"],"script":x["script"]} for x in steps]}).encode()).hexdigest()[:16]
    rows.append({"schema":"drafter-public-v2","trace_id":ident,"caps":caps,"steps":steps})

assert len(rows)==len({r["trace_id"] for r in rows})==48
(ROOT/"public-traces.jsonl").write_text("".join(canon(r)+"\n" for r in rows))
print(f"{len(rows)} public traces, 24 capability tuples × equal/refresh and changed branches; {sum(len(r['steps']) for r in rows)} steps; exact projected backend, permit and outcome, push noncheckpoint")
