"""Independent finite coordinate products and literal Lean expectations."""
import collections,hashlib,itertools,json
from pathlib import Path
R=Path(__file__).parent
def canon(v):return json.dumps(v,sort_keys=True,separators=(",",":"),ensure_ascii=False)
def ident(domain,x):return domain+"-"+hashlib.sha256(canon(x).encode()).hexdigest()[:20]
def b(x):return "true" if x else "false"
CLASSES=[
 {"kind":"RetryAfter","scope":"global","delay":3},
 {"kind":"RetryAfter","scope":"chat","delay":5},
 {"kind":"Transient","retry_safe":True},{"kind":"Transient","retry_safe":False},
 {"kind":"InvalidPayload"},{"kind":"Permanent"},{"kind":"Ambiguous"},
]
CERT=("NotAttempted","Rejected","Unknown")
OPS=("commit","finish")
# Extensional retry whitelist, not a copy of the Lean implementation.
SAFE={("RetryAfter",None),("Transient",True)}
def classkey(c):return c["kind"],c.get("retry_safe")
def terminal_expected(x):
    c=x["class"]
    eligible=(classkey(c) in SAFE and x["delivery"] in {"NotAttempted","Rejected"}
              and x["budget"] in {1,2} and x["fits_deadline"])
    feedback=None
    if c["kind"]=="RetryAfter":
        feedback={"owner":"matchingSchedulerReceipt" if x["matching_receipt"] else "workerLocal",
                  "scope":c["scope"],"delay":c["delay"]}
    return {"retry":eligible,"feedback":feedback,"additional_budget_after":x["budget"]-int(eligible),
            "allocated_retry_slots_increment":int(eligible),"terminal_after":not eligible}
def leanclass(c):
    if c["kind"]=="RetryAfter":return f"(.retryAfter .{c['scope']} {c['delay']})"
    if c["kind"]=="Transient":return f"(.transient {b(c['retry_safe'])})"
    return "."+c["kind"][0].lower()+c["kind"][1:]
def leanfeedback(y):
    return "none" if y is None else f"some ⟨.{y['owner']},.{y['scope']},{y['delay']}⟩"
f8=[];code=["import TerminalRetry","import RefreshScheduling","", "namespace F8Coordinates","open TerminalRetry",""]
negative8=collections.Counter()
for op,c,d,budget,fit,matched in itertools.product(OPS,CLASSES,CERT,range(3),(False,True),(False,True)):
    x={"op":op,"class":c,"delivery":d,"budget":budget,"fits_deadline":fit,"matching_receipt":matched}
    y=terminal_expected(x);rid=ident("F8",x)
    f8.append({"schema":"terminal-retry-coordinate-v1","id":rid,"input":x,"expected":y})
    lc=leanclass(c);ld="."+d[0].lower()+d[1:]
    code.append(f"example : decideTerminal .{op} {lc} {ld} {budget} {b(fit)} {b(matched)} = ⟨{b(y['retry'])},{leanfeedback(y['feedback'])}⟩ := by decide")
    code.append(f"example : respond ⟨.{op},{budget},1,false⟩ {lc} {ld} {b(fit)} {b(matched)} = (⟨.{op},{y['additional_budget_after']},{1+y['allocated_retry_slots_increment']},{b(y['terminal_after'])}⟩,some ⟨{b(y['retry'])},{leanfeedback(y['feedback'])}⟩) := by decide")
    # Model-level negative controls, independent expected table.
    if classkey(c) in SAFE and budget>0 and fit and d=="Unknown":negative8["class_only_repeats_unknown"]+=1
    if classkey(c) in SAFE and d!="Unknown" and fit and budget==0:negative8["ignores_budget"]+=1
    if classkey(c) in SAFE and d!="Unknown" and budget>0 and not fit:negative8["ignores_deadline"]+=1
    if c["kind"]=="RetryAfter" and not y["retry"]:negative8["suppresses_feedback_when_repeat_denied"]+=1
    if c["kind"]=="RetryAfter" and not matched:negative8["always_scheduler_owner"]+=1
    if c["kind"]=="RetryAfter" and matched:negative8["always_local_owner"]+=1
    if c["kind"]=="Transient" and not c["retry_safe"] and d!="Unknown" and budget>0 and fit:negative8["unsafe_transient_retried"]+=1
    if c["kind"] in {"InvalidPayload","Permanent","Ambiguous"} and d!="Unknown" and budget>0 and fit:negative8["certainty_alone_retries_nonretryable_class"]+=1
assert len(f8)==504 and len({x["id"] for x in f8})==504
for n in negative8.values():assert n>0
code+=["","-- Concrete response histories: budget and feedback remain separate.",
"def start : State := ⟨.commit,2,1,false⟩",
"def first : State := ⟨.commit,1,2,false⟩",
"def stopped : State := ⟨.commit,1,2,true⟩",
"example : respond start (.retryAfter .chat 5) .rejected true true = (first,some ⟨true,some ⟨.matchingSchedulerReceipt,.chat,5⟩⟩) := by decide",
"example : respond first (.retryAfter .global 3) .unknown true false = (stopped,some ⟨false,some ⟨.workerLocal,.global,3⟩⟩) := by decide",
"example : respond stopped (.retryAfter .global 3) .rejected true false = (stopped,none) := by decide",
"def exhausted : State := ⟨.finish,0,3,false⟩",
"example : respond exhausted (.retryAfter .chat 5) .rejected true false = (⟨.finish,0,3,true⟩,some ⟨false,some ⟨.workerLocal,.chat,5⟩⟩) := by decide",
"end F8Coordinates","","namespace F9Coordinates","open RefreshScheduling",""]

def refresh_expected(x,mutant=None):
    if x["phase"]!="ready" and mutant!="ignore_phase":
        return {"kind":"busy" if x["phase"]=="busy" else "closed"}
    now=x["now"];dirty=x["dirty"]
    gates=[x["min_at"],x["retry_at"]]
    if mutant=="ignore_min_gate":gates=[x["retry_at"]]
    if mutant=="ignore_retry_gate":gates=[x["min_at"]]
    gate=max(gates)
    candidates=[]
    maintenance=(x["expires"] and x["receipt"]=="confirmed")
    if mutant=="nonexpiring_maintenance":maintenance=(x["receipt"]=="confirmed")
    if maintenance and not (mutant=="no_dirty_no_maintenance" and not dirty):
        d=max(x["refresh_at"],gate)
        if mutant=="coalesce_gates_maintenance" and dirty:d=max(d,x["coalesce_at"])
        candidates.append((d,0,"refresh_due"))
    if dirty:candidates.append((max(x["coalesce_at"],gate),1,"dirty_preview"))
    ready=[v for v in candidates if v[0]<=now]
    if ready:
        if mutant=="dirty_first" and any(v[2]=="dirty_preview" for v in ready):
            return {"kind":"dirty_preview"}
        if mutant=="double_intent" and len(ready)>1:return {"kind":"two_requests"}
        # Highest priority among actionable intents, not earliest original timestamp.
        return {"kind":min(ready,key=lambda v:v[1])[2]}
    if not candidates:return {"kind":"idle"}
    return {"kind":"wait_until","deadline":min(v[0] for v in candidates)}

f9=[];negative9=collections.Counter()
axes=itertools.product((False,True),("absent","confirmed","unknown"),(False,True),
                       ("ready","busy","terminal"),(9,10,11),(9,10,15),(9,10,12),(9,10,13))
inputs=[]
for expires,receipt,dirty,phase,refresh,coalesce,minimum,retry in axes:
    inputs.append({"now":10,"expires":expires,"receipt":receipt,"dirty":dirty,"phase":phase,
                   "refresh_at":refresh,"coalesce_at":coalesce,"min_at":minimum,"retry_at":retry})
# Independent targeted relative-order cases not represented by basic timing
# relation classes: ordinary wake earlier than maintenance, equal future
# wake, and concrete post-wake due/dirty coincidence.
for now,refresh,coalesce,minimum,retry in [(10,15,11,9,9),(10,15,11,12,9),(10,11,11,9,9),
        (11,11,11,9,9),(11,11,15,9,9),(11,15,11,9,9),(12,11,15,12,9),(13,11,15,9,13)]:
    inputs.append({"now":now,"expires":True,"receipt":"confirmed","dirty":True,"phase":"ready",
                   "refresh_at":refresh,"coalesce_at":coalesce,"min_at":minimum,"retry_at":retry})
seen=set()
for x in inputs:
    rid=ident("F9",x)
    if rid in seen:continue
    seen.add(rid);y=refresh_expected(x)
    f9.append({"schema":"refresh-scheduling-coordinate-v1","id":rid,"input":x,"expected":y})
    d={"refresh_due":".refreshDue","dirty_preview":".dirtyPreview","idle":".idle","busy":".busy","closed":".closed"}.get(y["kind"])
    if d is None:d=f"(.waitUntil {y['deadline']})"
    st=f"⟨{x['now']},{b(x['expires'])},.{x['receipt']},{b(x['dirty'])},{x['coalesce_at']},{x['refresh_at']},{x['min_at']},{x['retry_at']},.{x['phase']}⟩"
    code.append(f"example : schedule {st} = {d} := by decide")
    for mutant in ("coalesce_gates_maintenance","dirty_first","ignore_min_gate","ignore_retry_gate","no_dirty_no_maintenance","nonexpiring_maintenance","double_intent","ignore_phase"):
        if refresh_expected(x,mutant)!=y:negative9[mutant]+=1
assert len(f9)==2924 and len({x["id"] for x in f9})==2924
assert all(v>0 for v in negative9.values()) and len(negative9)==8
code+=["end F9Coordinates",""]
for name,rows in [("terminal-coordinate.jsonl",f8),("refresh-coordinate.jsonl",f9)]:
    (R/name).write_text("".join(canon(x)+"\n" for x in rows))
(R/"Corpus.lean").write_text("\n".join(code))
summary={"f8":{"rows":len(f8),"retry_authorized":sum(q["expected"]["retry"] for q in f8),
               "unknown_rows":sum(q["input"]["delivery"]=="Unknown" for q in f8),
               "retry_after_feedback_rows":sum(q["expected"]["feedback"] is not None for q in f8),
               "negative_controls":dict(sorted(negative8.items()))},
         "f9":{"rows":len(f9),"decisions":dict(collections.Counter(q["expected"]["kind"] for q in f9)),
               "negative_controls":dict(sorted(negative9.items()))},
         "scope":"independent literal finite coordinate coverage, no Rust runtime claims"}
(R/"coverage.json").write_text(canon(summary)+"\n")
print(canon(summary))
