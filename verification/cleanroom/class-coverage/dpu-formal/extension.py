"""Optional handoff, retry-class and native generation extension of composed v2."""
from dataclasses import dataclass,asdict,replace
from itertools import product
import model as m

MAX_DEPTH=12
EVENTS=("tick","reclassify:A","reclassify:B","grant","transfer","start","handoff_refuse","handoff_expire",
        "refuse","expire","cancel_wait","cancel_backoff","cancel_unused","drop","reply_ok","reply_reject",
        "reply_ambiguous","reply_timeout","reply_retry_local","reply_retry_scheduler","wake","rotate")
@dataclass(frozen=True)
class Ext:
    base:m.State
    native:bool=False
    generation:int=0
    draft_id:int=0
    chosen_id:int|None=None
    requested_class:str="A"
    permit_class:str|None=None
    transferred:bool=False
    fallback:bool=False
    deadline:int=2
    attempt:int=0

def stage(s):
    if s.base.phase=="granted":
        if s.fallback: return "fallback"
        if s.transferred: return "transferred"
    return s.base.phase
def seeds():
    out=[]
    for scheduler,cleanup,op in product((False,True),(False,True),("commit","finish","abort")):
        caps=m.Caps(False,scheduler,"never",cleanup)
        b=m.State(caps,revision=1,receipt="confirmed",receipt_payload="A",receipt_at=0,address=True)
        b,_=m.raw(b,op)
        out.append(Ext(b))
        if op=="commit":
            for chosen in (None,0,1):
                out.append(Ext(b,native=True,chosen_id=chosen))
    for scheduler,skip,op in product((False,True),("never","pre","post"),("preview","refresh")):
        caps=m.Caps(op=="refresh",scheduler,skip,False)
        b=m.State(caps,now=int(op=="refresh"),revision=1,desired="A" if op=="refresh" else "B",
                  receipt="confirmed",receipt_payload="A",receipt_at=0,address=True)
        b,_=m.raw(b,"flush")
        out.append(Ext(b,deadline=b.now+2))
    return out

def observation():
    o=m.obs()
    o.update({"grant_class":None,"transfer":None,"actual_start_class":None,
              "pre_request":None,"handoff_returned":None,"start_path":None,"generation_change":None,"attempt_deadline":None})
    return o

def raw(s,e):
    b=s.base
    o=observation()
    if b.phase=="terminal": return None
    if e.startswith("reclassify:"):
        c=e[-1]
        if not (b.active and b.active.op in m.PRIMARY and b.phase in {"waiting","granted","backoff"} and c!=s.requested_class): return None
        return replace(s,requested_class=c),o
    if e=="transfer":
        if not (b.caps.scheduler and stage(s)=="granted" and s.permit_class==s.requested_class and b.now<s.deadline): return None
        o["transfer"]={"class":s.permit_class,"deadline":s.deadline}
        return replace(s,transferred=True),o
    if e in {"handoff_refuse","handoff_expire"}:
        if not (b.caps.scheduler and stage(s) in {"granted","transferred","fallback"}): return None
        if e=="handoff_refuse" and s.fallback: return None
        if e=="handoff_expire" and b.now<s.deadline: return None
        a=b.active
        # Ordinary operations may take returned-permit fallback. This is a
        # successful local handoff of ownership, not a request or refund.
        if e=="handoff_refuse" and a.op!="cleanup":
            o["handoff_returned"]={"class":s.permit_class,"deadline":s.deadline,"kind":"ordinary_fallback"}
            return replace(s,transferred=False,fallback=True),o
        m.permit(o,a,"NoRequest")
        disposition="handoff_refused" if e=="handoff_refuse" else "handoff_expired"
        m.error(o,a,disposition,"not_attempted")
        o["pre_request"]={"kind":"AcquireRefused" if e=="handoff_refuse" else "AdmissionExpired",
                          "deadline":s.deadline,"class":s.permit_class}
        t=m.finish_attempt(b,o,a,"not_attempted")
        return replace(s,base=t,permit_class=None,transferred=False,fallback=False),o
    if e=="start":
        if not (b.phase=="granted" and s.permit_class==s.requested_class and b.now<s.deadline): return None
        if b.caps.scheduler and not (s.transferred or s.fallback): return None
    r=m.raw(b,e)
    if r is None: return None
    t,old_o=r
    o.update(old_o)
    q=replace(s,base=t)
    if e=="grant":
        q=replace(q,permit_class=s.requested_class,transferred=False,fallback=False)
        o["grant_class"]=s.requested_class
        o["attempt_deadline"]=s.deadline
    if e=="start" and o["backend_calls"]:
        o["actual_start_class"]=s.permit_class
        o["start_path"]="returned_fallback" if s.fallback else "context" if s.transferred else "legacy"
        o["attempt_deadline"]=s.deadline
    if b.phase in m.HELD and t.phase not in m.HELD:
        q=replace(q,permit_class=None,transferred=False,fallback=False)
    if e=="wake":
        q=replace(q,deadline=t.now+2,attempt=s.attempt+1)
        o["attempt_deadline"]=q.deadline
    # Successful primary delivery starts an independent cleanup operation.
    if t.active and t.active.op=="cleanup" and (not b.active or b.active.op!="cleanup"):
        q=replace(q,deadline=t.now+2,attempt=0,requested_class="A")
    # Generation is independent from the externally chosen numeric identifier.
    if e=="reply_ok" and b.active and b.active.op=="commit" and s.native:
        new_id=s.chosen_id if s.chosen_id is not None else 1-s.draft_id
        q=replace(q,generation=s.generation+1,draft_id=new_id)
        o["generation_change"]={"before":s.generation,"after":q.generation,"id_before":s.draft_id,
                                 "id_after":q.draft_id,"caller_selected":s.chosen_id}
    return q,o

def inv(s):
    errors=m.invariant(s.base)
    if (s.permit_class is not None)!=(s.base.phase in m.HELD): errors.append("permit_class_lifetime")
    if s.transferred and (not s.base.caps.scheduler or s.base.phase not in m.HELD): errors.append("transfer_lifetime")
    if s.fallback and (not s.base.caps.scheduler or s.base.phase not in m.HELD or s.transferred): errors.append("fallback_lifetime")
    if s.base.phase=="started" and s.base.caps.scheduler and not (s.transferred or s.fallback): errors.append("started_without_transfer_or_fallback")
    if s.generation<0 or s.generation>m.MAX_SEG+1: errors.append("generation_bound")
    return errors

def check(s,e,t,o):
    b,q=s.base,t.base
    errors=inv(s)+inv(t)+m.check(b,e,q,o)
    if e=="transfer":
        if not (stage(s)=="granted" and stage(t)=="transferred" and
                s.base.caps.scheduler and s.permit_class==s.requested_class and
                o["transfer"]=={"class":s.permit_class,"deadline":s.deadline} and
                t.deadline==s.deadline and not o["backend_calls"] and not o["permit"]): errors.append("transfer_contract")
    if e=="grant":
        if t.permit_class!=s.requested_class or o["grant_class"]!=s.requested_class or t.deadline!=s.deadline:
            errors.append("stale_grant_class_or_deadline")
    if o["backend_calls"]:
        if not (e=="start" and b.phase=="granted" and s.permit_class==s.requested_class and
                (not b.caps.scheduler or s.transferred or s.fallback) and o["actual_start_class"]==s.requested_class and
                o["start_path"]==("returned_fallback" if s.fallback else "context" if s.transferred else "legacy") and
                o["attempt_deadline"]==s.deadline and b.now<s.deadline):
            errors.append("start_without_valid_handoff")
    ordinary_fallback=e=="handoff_refuse" and b.active.op!="cleanup"
    if ordinary_fallback:
        if not (b.phase=="granted" and t.fallback and not t.transferred and t.permit_class==s.permit_class and
                t.deadline==s.deadline and o["handoff_returned"]=={"class":s.permit_class,"deadline":s.deadline,"kind":"ordinary_fallback"} and
                not o["permit"] and not o["backend_calls"] and o["pre_request"] is None):
            errors.append("ordinary_fallback_lost_permit_or_deadline")
    elif o["handoff_returned"] is not None: errors.append("phantom_fallback")
    if e in {"handoff_refuse","handoff_expire"} and not ordinary_fallback:
        expected_kind="AcquireRefused" if e=="handoff_refuse" else "AdmissionExpired"
        expected_disp="handoff_refused" if e=="handoff_refuse" else "handoff_expired"
        if not (b.phase=="granted" and t.deadline==s.deadline and
            o["pre_request"]=={"kind":expected_kind,"deadline":s.deadline,"class":s.permit_class} and
            o["permit"]==[{"op":b.active.op,"completion":"NoRequest"}] and not o["backend_calls"] and
            o["observer"]==[{"kind":"error","op":b.active.op,"disposition":expected_disp,"certainty":"not_attempted"}]):
            errors.append("handoff_not_refunded_or_misclassified")
    elif o["pre_request"] is not None: errors.append("phantom_handoff_error")
    changed=e=="reply_ok" and b.active and b.active.op=="commit" and s.native
    if changed:
        expected_id=s.chosen_id if s.chosen_id is not None else 1-s.draft_id
        if t.generation!=s.generation+1 or t.draft_id!=expected_id or o["generation_change"]!={"before":s.generation,"after":t.generation,"id_before":s.draft_id,"id_after":t.draft_id,"caller_selected":s.chosen_id}:
            errors.append("native_commit_generation")
    elif t.generation!=s.generation or t.draft_id!=s.draft_id or o["generation_change"] is not None:
        errors.append("generation_changed_without_commit_confirmation")
    return errors
