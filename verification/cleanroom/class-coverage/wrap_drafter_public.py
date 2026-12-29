#!/usr/bin/env python3
"""Convert independent DPU public projection to common replay wrapper.
Does not read runtime/product. Adjacent action categories are not global state
reachability. Push deliberately has unprojected observations in this fixture.
"""
import argparse, itertools
from pathlib import Path
import check_class_coverage as C

p=argparse.ArgumentParser();p.add_argument("--input",type=Path,required=True);a=p.parse_args()
rows=C.rows(a.input.read_bytes());seen=set();caps_branches=set();caps_values={}
for r in rows:
    C.exact(r,"schema trace_id caps steps","DPU row");C.require(r["schema"]=="drafter-public-v2" and r["trace_id"] not in seen,"duplicate/unknown DPU trace");seen.add(r["trace_id"])
    C.exact(r["caps"],"cleanup expires scheduler skip","capability axes")
    for k,v in r["caps"].items():caps_values.setdefault(k,set()).add(v)
    inputs={"caps":r["caps"],"steps":[]};expected=[];transitions=[];push=[]
    for s in r["steps"]:
        C.exact(s,"action script expected","DPU step");kind=s["action"]["kind"]
        C.require(kind in ("push","flush","advance","commit","finish","abort"),"unknown DPU action")
        C.require(isinstance(s["script"],list) and isinstance(s["expected"],dict),"invalid public projection")
        if kind=="push":
            C.require(s["expected"]=={},"DPU push is explicitly unprojected, not a no-effect proof")
            push.append(s["action"]["payload"])
        else:
            C.require(set(s["expected"])=={"backend_calls","permit","outcome"},"missing projected observation key")
        inputs["steps"].append({"action":s["action"],"script":s["script"]});expected.append(s["expected"])
        transitions.append(["action",kind,"unprojected-push" if kind=="push" else "public-checkpoint"])
    C.require(len(push)==2 and push[0]=="A" and push[1] in ("A","B"),"unknown replay branch")
    key=(C.canon(r["caps"]),push[1]);C.require(key not in caps_branches,"duplicate capability/branch");caps_branches.add(key)
    expected_id="DPU2-"+C.sha(C.canon(inputs).encode())[:16];C.require(expected_id==r["trace_id"],"DPU replay identity drift")
    print(C.canon(dict(id=r["trace_id"],domain="drafter",inputs=inputs,transitions=transitions,expected=expected)))
C.require(len(seen)==48 and len(caps_branches)==48,"missing public fixture rows")
C.require(caps_values=={"cleanup":{False,True},"expires":{False,True},"scheduler":{False,True},"skip":{"never","pre","post"}},"declared capability axis values drifted")
keys=sorted(caps_values);C.require({C.canon(dict(zip(keys,values))) for values in itertools.product(*(caps_values[k] for k in keys))}=={c for c,b in caps_branches},"missing capability combination")
C.require(all((c,b) in caps_branches for c,_ in caps_branches for b in ("A","B")),"missing equal/changed branch")
