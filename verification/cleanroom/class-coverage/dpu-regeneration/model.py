"""Source-blind, finite composed Drafter contract. No production code input."""
from dataclasses import dataclass, replace, asdict
from itertools import product

MAX_TIME=2
MAX_REV=2
MAX_SEG=1
OPS=("preview","refresh","commit","finish","abort","cleanup")
EVENTS=("push:A","push:B","tick","flush","refresh_tick","commit","finish","abort",
        "grant","start","refuse","expire","cancel_wait","cancel_backoff","cancel_unused","drop",
        "reply_ok","reply_reject","reply_ambiguous","reply_timeout","reply_retry_local","reply_retry_scheduler",
        "wake","rotate")
PREVIEW={"preview","refresh"}
PRIMARY={"commit","finish","abort"}
HELD={"granted","started"}
@dataclass(frozen=True, order=True)
class Caps:
    expires: bool
    scheduler: bool
    skip: str
    cleanup: bool

@dataclass(frozen=True, order=True)
class Active:
    op:str
    payload:str
    revision:int
    retries:int=1

@dataclass(frozen=True, order=True)
class State:
    caps:Caps
    now:int=0
    revision:int=0
    desired:str="A"
    segment:int=0
    receipt:str="absent" # absent | confirmed | unknown
    receipt_payload:str=""
    receipt_at:int=-1
    address:bool=False
    phase:str="idle" # idle | waiting | granted | started | backoff | segment_ready | terminal
    active:Active|None=None
    retry_at:int=-1
    primary:tuple|None=None
    cleanup_target:bool=False

def seeds():
    return [State(Caps(e,s,k,c)) for e,s,k,c in product((False,True),(False,True),("never","pre","post"),(False,True))]

def equal(s):
    return s.receipt=="confirmed" and s.receipt_payload==s.desired
def due(s):
    return s.caps.expires and s.receipt=="confirmed" and s.now>=s.receipt_at+1
def act(s,op):
    return Active(op,s.desired,s.revision)
def absent(s):
    return replace(s,receipt="absent",receipt_payload="",receipt_at=-1,address=False)
def unknown(s):
    return replace(s,receipt="unknown",receipt_payload="",receipt_at=-1)
def idle(s):
    return replace(s,phase="idle",active=None,retry_at=-1)
def terminal(s):
    return replace(s,phase="terminal",active=None,retry_at=-1,cleanup_target=False)
def segment_ready(s):
    return replace(s,phase="segment_ready",active=None,retry_at=-1,cleanup_target=False)
def after_primary(s):
    return segment_ready(s) if s.primary and s.primary[0]=="commit" and s.primary[1]=="confirmed" else terminal(s)
def obs():
    return {"backend_calls":[],"permit":[],"observer":[],"metrics":[],"flush":None,
            "primary":None,"local_skip":False,"penalty":None}
def permit(o,a,completion):
    o["permit"].append({"op":a.op,"completion":completion})
def error(o,a,kind,certainty):
    o["observer"].append({"kind":"error","op":a.op,"disposition":kind,"certainty":certainty})
    o["metrics"].append({"op":a.op,"disposition":kind,"certainty":certainty,"count":1})
def result_primary(s,o,a,outcome):
    p=(a.op,outcome)
    o["primary"]={"op":a.op,"outcome":outcome}
    return replace(s,primary=p)
def finish_attempt(s,o,a,outcome):
    # Active cleanup is independent of the already-determined primary.
    if a.op=="cleanup":
        return after_primary(replace(s,cleanup_target=False))
    if a.op in PREVIEW:
        return idle(s)
    s=result_primary(s,o,a,outcome)
    if a.op=="commit" and outcome=="cancelled_before_admission":
        return idle(replace(s,primary=None))
    if outcome=="confirmed" and a.op in {"commit","finish"}:
        had_target=s.address
        s=absent(s)
        if had_target and s.caps.cleanup:
            return replace(s,phase="waiting",active=act(s,"cleanup"),retry_at=-1,cleanup_target=True)
        return after_primary(s)
    if a.op=="abort" and outcome=="confirmed":
        s=absent(s)
    return terminal(s)

def raw(s,e):
    """Return (new state, exact logical per-cut observation) or None (invalid)."""
    o=obs()
    if s.phase=="terminal": return None
    if e.startswith("push:"):
        if s.revision>=MAX_REV or s.primary is not None or (s.active and s.active.op not in PREVIEW): return None
        return replace(s,desired=e[-1],revision=s.revision+1),o
    if e=="tick":
        if s.now>=MAX_TIME: return None
        return replace(s,now=s.now+1),o
    if e=="rotate":
        if s.phase!="segment_ready" or s.segment>=MAX_SEG: return None
        return idle(replace(absent(s),segment=s.segment+1,primary=None,desired="A")),o
    if e in {"flush","refresh_tick","commit","finish","abort"}:
        if s.phase!="idle" or s.primary is not None: return None
        if e=="refresh_tick" and not due(s): return None
        if e=="flush":
            if equal(s) and not due(s) and s.caps.scheduler and s.caps.skip=="pre":
                o["flush"]=s.revision
                o["local_skip"]=True
                return s,o
            op="refresh" if due(s) and equal(s) else "preview"
        elif e=="refresh_tick":
            op="refresh" if equal(s) else "preview"
        else: op=e
        if op=="abort" and not s.address:
            q=result_primary(s,o,act(s,"abort"),"local_stop")
            return terminal(q),o
        return replace(s,phase="waiting",active=act(s,op)),o
    a=s.active
    if a is None: return None
    if e=="wake":
        if s.phase!="backoff" or s.now<s.retry_at: return None
        return replace(s,phase="waiting",retry_at=-1),o
    if e=="grant":
        if s.phase!="waiting": return None
        permit(o,a,"Granted")
        return replace(s,phase="granted"),o
    if e=="start":
        if s.phase!="granted": return None
        # The post-admission optimization may prove a genuinely unused permit,
        # but never if the mandatory refresh is due.
        if a.op in PREVIEW and s.caps.scheduler and s.caps.skip=="post" and equal(s) and not due(s) and s.receipt_payload==a.payload:
            permit(o,a,"NoRequest")
            o["flush"]=s.revision
            o["local_skip"]=True
            return idle(s),o
        o["backend_calls"].append({"op":a.op,"payload":a.payload,"revision":a.revision})
        return replace(s,phase="started"),o
    if e in {"refuse","expire","cancel_wait","cancel_backoff"} or (e=="drop" and s.phase in {"waiting","backoff"}):
        if e=="cancel_backoff" and s.phase!="backoff": return None
        if e in {"refuse","expire","cancel_wait"} and s.phase!="waiting": return None
        if e in {"cancel_wait","cancel_backoff","drop"}:
            if a.op in PREVIEW: return idle(s),o
            if a.op=="commit": return finish_attempt(s,o,a,"cancelled_before_admission"),o
            error(o,a,"cancelled_before_admission","not_attempted")
            return finish_attempt(s,o,a,"not_attempted"),o
        error(o,a,"scheduler_refused" if e=="refuse" else "admission_expired","not_attempted")
        return finish_attempt(s,o,a,"not_attempted"),o
    if e=="cancel_unused":
        if s.phase!="granted": return None
        permit(o,a,"NoRequest")
        if a.op in PREVIEW: return idle(s),o
        if a.op=="commit": return finish_attempt(s,o,a,"cancelled_before_admission"),o
        error(o,a,"cancelled_unused","not_attempted")
        return finish_attempt(s,o,a,"not_attempted"),o
    if e=="drop":
        if s.phase not in HELD: return None
        permit(o,a,"CancelledAfterGrant")
        error(o,a,"cancelled_after_grant","uncertain")
        q=unknown(s) if a.op!="cleanup" else s
        return finish_attempt(q,o,a,"ambiguous"),o
    if e.startswith("reply_"):
        if s.phase!="started": return None
        if e=="reply_ok":
            permit(o,a,"Succeeded")
            if a.op in PREVIEW:
                q=replace(s,receipt="confirmed",receipt_payload=a.payload,receipt_at=s.now,address=True)
                if equal(q) and not due(q):
                    o["flush"]=q.revision
                return idle(q),o
            return finish_attempt(s,o,a,"confirmed"),o
        if e=="reply_reject":
            permit(o,a,"Failed")
            error(o,a,"definite_rejection","rejected")
            return finish_attempt(s,o,a,"rejected"),o
        if e in {"reply_ambiguous","reply_timeout"}:
            permit(o,a,"Failed")
            error(o,a,"backend_timeout" if e=="reply_timeout" else "backend_ambiguous","uncertain")
            q=unknown(s) if a.op!="cleanup" else s
            return finish_attempt(q,o,a,"ambiguous"),o
        if e=="reply_retry_scheduler" and not s.caps.scheduler: return None
        if e in {"reply_retry_local","reply_retry_scheduler"}:
            matched=e.endswith("scheduler")
            permit(o,a,"RetryAfter" if matched else "Failed")
            o["penalty"]="scheduler_matching_receipt" if matched else "worker_local"
            error(o,a,"retry_after","retry_safe")
            if a.retries:
                return replace(s,phase="backoff",active=replace(a,retries=a.retries-1),retry_at=s.now+1),o
            return finish_attempt(s,o,a,"retry_exhausted"),o
    return None

def invariant(s):
    errors=[]
    if not (0<=s.now<=MAX_TIME and 0<=s.revision<=MAX_REV and 0<=s.segment<=MAX_SEG): errors.append("bounded_domain")
    if (s.active is not None) != (s.phase in {"waiting","granted","started","backoff"}): errors.append("active_phase")
    if (s.phase=="backoff") != (s.retry_at>=0): errors.append("backoff_shape")
    if s.receipt=="confirmed":
        if not s.address or s.receipt_payload not in {"A","B"} or not 0<=s.receipt_at<=s.now: errors.append("confirmed_shape")
    elif s.receipt_payload or s.receipt_at!=-1: errors.append("unconfirmed_has_receipt")
    if s.receipt=="absent" and s.address: errors.append("absent_address")
    if s.cleanup_target:
        if not (s.active and s.active.op=="cleanup" and s.primary and s.primary[1]=="confirmed" and s.receipt=="absent"): errors.append("cleanup_detached")
    if s.active and s.active.op=="cleanup" and not s.cleanup_target: errors.append("cleanup_without_target")
    if s.active and s.active.revision>s.revision: errors.append("future_revision")
    if s.phase=="segment_ready" and s.primary!=("commit","confirmed"): errors.append("rotate_without_commit")
    return errors

def check(s,e,t,o):
    """Independent observation obligations, evaluated on every raw valid edge."""
    errs=invariant(s)+invariant(t)
    completions=[p for p in o["permit"] if p["completion"]!="Granted"]
    grants=[p for p in o["permit"] if p["completion"]=="Granted"]
    if s.phase in HELD and t.phase not in HELD:
        if len(completions)!=1 or completions[0]["op"]!=s.active.op: errs.append("exact_permit_completion")
    elif completions: errs.append("phantom_completion")
    if bool(grants)!=(s.phase=="waiting" and t.phase=="granted") or len(grants)>1: errs.append("exact_grant")
    if o["backend_calls"]:
        if not (s.phase=="granted" and t.phase=="started" and e=="start" and len(o["backend_calls"])==1 and o["backend_calls"][0]=={"op":s.active.op,"payload":s.active.payload,"revision":s.active.revision}): errs.append("typed_backend_start")
    if t.phase=="started" and s.phase!="started" and not o["backend_calls"]: errs.append("missing_backend_start")
    if any(p["completion"]=="NoRequest" for p in completions) and not (s.phase=="granted" and not o["backend_calls"]): errs.append("no_request_after_start")
    if o["local_skip"] and (not s.caps.scheduler or not equal(s) or due(s) or o["backend_calls"]): errs.append("false_due_skip")
    if o["flush"] is not None and (o["flush"]!=t.revision or not equal(t) or due(t)): errs.append("false_flush_confirmation")
    if s.active and s.active.op=="cleanup" and t.primary!=s.primary: errs.append("cleanup_overwrites_primary")
    if s.active and s.active.op=="cleanup" and o["primary"] is not None: errs.append("cleanup_primary_duplicate")
    if e in {"refuse","expire"}:
        expected={"kind":"error","op":s.active.op,"disposition":"scheduler_refused" if e=="refuse" else "admission_expired","certainty":"not_attempted"}
        if o["backend_calls"] or completions or o["observer"]!=[expected]: errs.append("prestart_misclassification")
    if e in {"reply_ambiguous","reply_timeout"}:
        expected={"kind":"error","op":s.active.op,"disposition":"backend_timeout" if e=="reply_timeout" else "backend_ambiguous","certainty":"uncertain"}
        if s.phase!="started" or o["observer"]!=[expected]: errs.append("started_uncertainty_misclassification")
        if s.active.op in PREVIEW and t.receipt!="unknown": errs.append("stale_receipt_after_unknown")
    if e.startswith("reply_retry"):
        if o["penalty"] not in {"scheduler_matching_receipt","worker_local"}: errs.append("missing_retry_owner")
        if (o["penalty"]=="scheduler_matching_receipt")!=any(p["completion"]=="RetryAfter" for p in completions): errs.append("retry_double_or_missing_owner")
        if t.phase=="backoff" and not (t.retry_at>s.now and t.active.retries<s.active.retries): errs.append("retry_no_progress")
    elif o["penalty"] is not None: errs.append("phantom_penalty")
    if o["metrics"]!=[{**{k:v for k,v in x.items() if k!="kind"},"count":1} for x in o["observer"]]: errs.append("observer_metrics_mismatch")
    if e=="wake" and not (s.phase=="backoff" and s.now>=s.retry_at): errs.append("early_wake")
    if t.now<s.now or t.revision<s.revision: errs.append("monotone")
    if s.phase=="terminal": errs.append("terminal_reopened")
    return errs
