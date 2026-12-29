#!/usr/bin/env python3
"""Independent bounded public-contract oracle; no Rust/runtime imports.
Seed only: confirmed-addressable terminal cleanup, scheduler capability, receipt stage.
The full registry has additional planned domains. This is not a completeness claim.
"""
from itertools import product
import hashlib, json

DOMAIN = "terminal_cleanup_stage"

def canon(v):
    return json.dumps(v, ensure_ascii=True, sort_keys=True, separators=(",", ":"))

def ident(domain, inputs):
    return domain+"-"+hashlib.sha256(canon([domain, inputs]).encode()).hexdigest()

def cases():
    for route, receipt, limiter, backend in product(
        ("commit", "finish", "abort"), ("accepted", "rejected", "none"), (False, True), (False, True)
    ):
        if (route == "abort") != (receipt == "none"):
            continue
        scheduled=limiter and backend
        stages=("refused_closed", "refused_full", "refused_invalid", "refused_superseded", "admission_timeout", "backend_timeout", "backend_rejected", "success") if scheduled else ("backend_timeout", "backend_rejected", "success")
        for stage in stages:
            yield dict(route=route, primary_receipt=receipt, limiter_scheduler=limiter, backend_scheduler=backend, cleanup_outcome=stage)

def oracle(i):
    """Independent state relation with explicit no-effect observation.
    Scope: addressable cleanup target, representable request deadline. Both
    capability flags required for externally scheduled cleanup. Actual remote
    effect is not implied by method or request entry.
    """
    route,receipt,stage=i["route"],i["primary_receipt"],i["cleanup_outcome"]
    scheduled=i["limiter_scheduler"] and i["backend_scheduler"]
    entered=stage.startswith("backend_") or stage=="success"
    transitions=[["ready", "cleanup_required", "cleanup_required"]]
    if scheduled:
        transitions.append(["cleanup_required","wait_for_permit","admission"])
        transitions.append(["admission", "permit_granted" if entered else stage, "backend" if entered else "terminal"])
    else:
        transitions.append(["cleanup_required","local_backend","backend"])
    if entered:
        transitions.append(["backend",stage,"terminal"])
    events=[]
    if route=="abort":events.append(["event","Abort",None,None])
    if stage.startswith("refused_"):
        events.append(["event","CleanupError",None,None])
    elif stage=="admission_timeout":
        events.extend([["event","OperationDeadlineExceeded",None,None],["event","CleanupError",None,None]])
    elif stage=="backend_timeout":
        events.extend([["event","BackendTimeout","Ambiguous","Unknown"],["event","CleanupError","Ambiguous","Unknown"]])
    elif stage=="backend_rejected":
        events.append(["event","CleanupError","Permanent","Rejected"])
        if route=="abort":events.append(["event","AbortError","Permanent","Rejected"])
    if route=="abort":
        result={"success":"Ok","backend_rejected":"Backend","backend_timeout":"RequestTimeout","admission_timeout":"RequestTimeout"}.get(stage,"RateLimiter:"+stage)
    else:
        result="Ok" if receipt=="accepted" else "Backend:Permanent:Rejected"
    observations=[
        ["decision","backend_entered" if entered else "not_attempted"],
        ["count","cleanup_admission",int(scheduled)], ["count","cleanup_grant",int(scheduled and entered)],
        ["count","backend_call",int(entered)], ["count","synthetic_request_start",int(entered)],
        *events, ["result", result], ["count","cleanup_failures",int(stage!="success")],
    ]
    # Recorded observer notification count, not number of external effects.
    return transitions,observations

def witnesses():
    result=[]
    for i in cases():
        trans,obs=oracle(i)
        result.append(dict(id=ident(DOMAIN,i),domain=DOMAIN,inputs=i,transitions=trans,expected=obs))
    return result

if __name__=="__main__":
    for w in witnesses():print(canon(w))
