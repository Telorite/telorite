"""Named conflicting adjacent pairs: exact graph counts + positive/negative witnesses."""
import json,gzip,collections
from pathlib import Path
from explore import canon,sha,state_view
from model import State,Caps,raw,check,seeds,EVENTS
R=Path(__file__).parent
cov=json.loads((R/"coverage.json").read_text())
families={
 "acquire_cancel":[("grant","cancel_wait"),("grant","cancel_unused"),("grant","drop"),("start","cancel_unused"),("start","drop"),("refuse","grant"),("expire","start")],
 "revision_response":[("push:A","reply_ok"),("push:B","reply_ambiguous"),("push:B","reply_timeout"),("push:B","start")],
 "refresh_clock":[("tick","flush"),("tick","refresh_tick")],
 "retry_wait_cancel":[("reply_retry_local","wake"),("reply_retry_scheduler","wake"),("tick","wake"),("cancel_backoff","wake"),("drop","wake")],
 "terminal_cleanup_rotation":[("reply_ok","grant"),("reply_ok","rotate"),("reply_ok","finish"),("reply_ok","abort")],
}
pairs=sorted({p for values in families.values() for a,b in values for p in ((a,b),(b,a))})
byfirst=collections.defaultdict(list)
for a,b in pairs: byfirst[a].append(b)
# Canonical BFS directly over all states, not only selected positive
# representatives: find shortest invalid-action witness even when same
# positive class merges states with different future invalidity.
needed={a+"->"+b for a,b in pairs if cov["adjacent_event_grid"]["rows"].get(a+"->"+b,[0,0])[0]}
best={}
seen={s:(0,None,None) for s in seeds()}
queue=collections.deque(seeds())
def prefix(s):
    es=[]
    while seen[s][1] is not None:
        _,parent,e=seen[s];es.append(e);s=parent
    es.reverse()
    steps=[];p=s
    for e in es:
        q,o=raw(p,e);assert not check(p,e,q,o)
        steps.append({"event":e,"expected":{"state":state_view(q),"observation":o}});p=q
    return s,steps
while queue and needed:
    s=queue.popleft();d=seen[s][0]
    if d>=cov["max_depth"]-1: continue
    for e in EVENTS:
        r=raw(s,e)
        if r is None: continue
        q,o=r
        for e2 in byfirst[e]:
            key=e+"->"+e2
            if key not in needed or raw(q,e2) is not None: continue
            initial,steps=prefix(s)
            steps.append({"event":e,"expected":{"state":state_view(q),"observation":o}})
            es=[x["event"] for x in steps]+[e2]
            caps=__import__("dataclasses").asdict(initial.caps)
            ident="DRN2-"+sha({"caps":caps,"events":es})[:20]
            row={"schema":"drafter-abstract-negative-v2","trace_id":ident,"caps":caps,
                 "steps":steps+[{"event":e2,"expected":{"legal":False,"state":state_view(q)}}]}
            best[key]=((len(es),ident),row)
            needed.remove(key)
        if q not in seen:
            seen[q]=(d+1,s,e);queue.append(q)
assert not needed,needed
validclasses=collections.defaultdict(list)
for k,v in cov["class_witnesses"].items():
    if k.startswith("pair|"):
        _,a,b,*_=k.split("|")
        validclasses[a+"->"+b].append({"class":k,"trace_id":v["trace_id"],"count":v["count"]})
grid={}
negatives={}
for a,b in pairs:
    key=a+"->"+b
    invalid,valid=cov["adjacent_event_grid"]["rows"].get(key,[0,0])
    positive=validclasses[key]
    assert sum(x["count"] for x in positive)==valid,(key,valid)
    negative=None
    if invalid:
        assert key in best,(key,invalid)
        row=best[key][1];negative=row["trace_id"]
        negatives[negative]=row
        s=State(Caps(**row["caps"]))
        for step in row["steps"][:-1]:
            q,o=raw(s,step["event"])
            assert not check(s,step["event"],q,o)
            s=q
        last=row["steps"][-1]
        assert raw(s,last["event"]) is None and canon(last["expected"]["state"])==canon(state_view(s))
    grid[key]={"valid_count":valid,"invalid_count":invalid,"valid_classes":positive,"negative_witness":negative,
               "family":[name for name,values in families.items() if (a,b) in values or (b,a) in values]}
(R/"conflicts.json").write_text(canon({"schema":"drafter-conflicts-v2","ordered_pairs":len(grid),"grid":grid})+"\n")
(R/"negative-conflict-traces.jsonl").write_text("".join(canon(row)+"\n" for _,row in sorted(negatives.items())))
print(f"{len(grid)} named ordered conflict pairs, {sum(x['valid_count']>0 for x in grid.values())} admitted pair directions, {sum(x['invalid_count']>0 for x in grid.values())} invalid directions, {len(negatives)} exact invalid-action witnesses; counts from exhaustive graph")
