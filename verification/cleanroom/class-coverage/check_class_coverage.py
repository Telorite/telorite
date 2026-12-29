#!/usr/bin/env python3
"""Bounded independent class coverage checker (structural, no CI authentication).
Never calls the product, builds, or contacts a service. See README for the
separate trusted CI/finalizer boundary. Synthetic self-tests are not evidence.
"""
import argparse, copy, hashlib, itertools, json, re
from pathlib import Path

REGISTRY = "167184aa1428e7cf78ee7bdcf795c05c927bd1de399f7f78e26703ac7d9dc29c"
CELLS = {f"{letter}{n:02}" for letter,count in [("D",10),("O",8),("S",9)] for n in range(1,count+1)}
MARKER="CLASS_TRACE_RAW"
ID=re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.:-]{0,159}")
HASH=re.compile(r"[0-9a-f]{64}")
HEAD=re.compile(r"[0-9a-f]{40}")
class Invalid(ValueError): pass

def require(ok, why):
    if not ok: raise Invalid(why)

def canon(v):return json.dumps(v,ensure_ascii=True,sort_keys=True,separators=(",",":"),allow_nan=False)
def sha(b):return hashlib.sha256(b).hexdigest()
def unique_object(items):
    d={}
    for key,value in items:
        require(key not in d,"duplicate JSON key: "+key);d[key]=value
    return d

def load_json(s):return json.loads(s,object_pairs_hook=unique_object,parse_constant=lambda x: (_ for _ in ()).throw(Invalid("non-finite JSON")))
def exact(d,fields,label):require(isinstance(d,dict) and set(d)==set(fields.split()),"wrong fields: "+label)
def identifier(x):return isinstance(x,str) and ID.fullmatch(x) is not None

def rows(b):
    require(isinstance(b,bytes) and b.endswith(b"\n") and b"\r" not in b,"witness must be LF JSONL")
    result=[]
    for l in b.decode("utf-8").split("\n")[:-1]:
        require(bool(l),"empty witness row");r=load_json(l)
        require(l==canon(r),"witness JSONL not canonical");result.append(r)
    return result

def cover(ws,mode="state_path"):
    e=set();a=set()
    for w in ws:
        previous=None
        for x in w["transitions"]:
            require(isinstance(x,list) and len(x)==3 and identifier(x[1]) and all(isinstance(s,str) and 0<len(s)<=8192 and all(ord(ch)>=32 for ch in s) for s in (x[0],x[2])),"malformed transition")
            c=tuple(x);e.add(c)
            if previous is not None:
                if mode=="state_path":require(previous[2]==c[0],"noncontiguous independent model transition path")
                else:require(mode=="categorical_sequence","unknown transition semantics")
                a.add(previous+c)
            previous=c
    return sorted(map(list,e)),sorted(map(list,a))

def cartesian(domain):
    axes=domain["axes"]
    require(isinstance(axes,dict) and axes,"empty axes")
    for key,vals in axes.items():
        require(identifier(key) and isinstance(vals,list) and vals and len(set(map(canon,vals)))==len(vals),"invalid axis "+key)
        require(all(isinstance(x,(str,bool,int)) for x in vals),"axis must be literal")
    combinations=1
    for v in axes.values(): combinations*=len(v)
    require(combinations<=100000,"finite axes exceed review bound")
    for rule in domain["excluded"]:
        require(isinstance(rule,dict) and rule and set(rule)<=set(axes),"invalid excluded pattern")
        require(all(v in axes[k] for k,v in rule.items()),"excluded value out of axis")
    return {canon(dict(zip(axes,vs))) for vs in itertools.product(*axes.values())
            if not any(all(dict(zip(axes,vs))[k]==v for k,v in rule.items()) for rule in domain["excluded"])}

def pair_inventory(input_rows):
    result=set()
    for r in input_rows:
        r=load_json(r)
        for k,l in itertools.combinations(sorted(r),2):result.add(canon([k,r[k],l,r[l]]))
    return sorted(result)

def plan_validate(plan,registry):
    exact(plan,"schema registry_sha256 classes domains", "plan")
    require(plan["schema"]==1 and plan["registry_sha256"]==REGISTRY and sha(registry)==REGISTRY,"frozen registry mismatch")
    registry_ids={l.split("\t",1)[0] for l in registry.decode().splitlines()}&CELLS
    require(registry_ids==CELLS,"frozen class inventory changed")
    require(isinstance(plan["classes"],list),"classes not list");seen=set()
    for c in plan["classes"]:
        exact(c,"cell axes critical_cuts boundary state domains","class")
        cell=c["cell"];require(cell in CELLS and cell not in seen,"missing/duplicate/unknown class "+str(cell));seen.add(cell)
        require(isinstance(c["axes"],list) and c["axes"] and all(isinstance(x,str) and x for x in c["axes"]),"missing class axes")
        require(isinstance(c["critical_cuts"],list) and c["critical_cuts"] and all(isinstance(x,str) and x for x in c["critical_cuts"]),"missing critical cuts")
        require(isinstance(c["boundary"],str) and c["boundary"],"missing external boundary")
        require(c["state"] in ("pending","model_only","runtime_planned","qualified"),"invalid class state")
        require(isinstance(c["domains"],list) and len(set(c["domains"]))==len(c["domains"]),"invalid class domain references")
        require((c["state"]=="pending")== (not c["domains"]),"pending state mismatch")
        # Do not let a local declaration self-certify admission. A future
        # authenticated per-class finalizer must enforce the existing 5-kind gate.
        require(c["state"]!="qualified","qualification requires existing authenticated semantic admission, not plan self-assertion")
    require(seen==CELLS,"missing class IDs: "+str(sorted(CELLS-seen)))
    require(isinstance(plan["domains"],dict) and plan["domains"],"no implemented seed domains")
    for name,d in plan["domains"].items():
        require(identifier(name),"invalid domain")
        exact(d,"cells scope oracle_kind oracle_sha256 witness_sha256 enumeration axes axis_order excluded transition_mode required_edges required_adjacent observer critical_mutations assumption", "domain")
        require(d["oracle_kind"]=="independent_public_contract","source-derived or runtime-derived expectation not admissible")
        require(all(isinstance(d[k],str) and HASH.fullmatch(d[k]) for k in ("oracle_sha256","witness_sha256")),"missing frozen hashes")
        require(isinstance(d["cells"],list) and d["cells"] and set(d["cells"])<=CELLS and len(set(d["cells"]))==len(d["cells"]),"invalid domain cells")
        require({c["cell"] for c in plan["classes"] if name in c["domains"]}==set(d["cells"]),"class/domain map mismatch")
        require(d["enumeration"] in ("cartesian","frozen_reachable"),"unknown enumeration mode")
        if d["enumeration"]=="cartesian":require(bool(cartesian(d)),"empty feasible universe")
        require(d["transition_mode"] in ("state_path","categorical_sequence"),"invalid transition semantics")
        order=d["axis_order"];require(order is None or (isinstance(order,list) and len(set(order))==len(order) and set(order)==set(d["axes"])),"invalid positional axis order")
        require(isinstance(d["scope"],str) and d["scope"] and isinstance(d["assumption"],str) and d["assumption"],"missing scope/boundary")
        require(isinstance(d["required_edges"],list) and d["required_edges"] and isinstance(d["required_adjacent"],list) and d["required_adjacent"],"missing edge/adjacent classes")
        exact(d["observer"],"package target test state","observer")
        require(all(identifier(d["observer"][k]) for k in ("package","target","test")) and d["observer"]["state"] in ("planned","implemented"),"invalid observer")
        require(isinstance(d["critical_mutations"],dict) and d["critical_mutations"] and all(identifier(k) and isinstance(v,str) and v for k,v in d["critical_mutations"].items()),"missing reviewed mutation requirements")
    require(all(set(c["domains"])<=set(plan["domains"]) for c in plan["classes"]),"unknown class-domain reference")
    return len(seen)

def verify_model(domain_name,d,witness,oracle,regenerated):
    require(sha(oracle)==d["oracle_sha256"],"independent oracle digest mismatch")
    require(sha(witness)==d["witness_sha256"],"frozen witness digest mismatch")
    require(witness==regenerated,"actual independent generator output differs from frozen witness")
    ws=rows(witness);seen=set();inputs=set()
    require(ws,"zero witnesses")
    for w in ws:
        exact(w,"id domain inputs transitions expected","witness")
        require(w["domain"]==domain_name and identifier(w["id"]) and w["id"] not in seen,"duplicate/unknown witness identity")
        seen.add(w["id"])
        require(w["inputs"] is not None and canon(w["inputs"]) not in inputs,"duplicate replay input")
        value=w["inputs"]
        if d["axis_order"] is not None:
            require(isinstance(value,list) and len(value)==len(d["axis_order"]),"invalid positional replay input")
            value=dict(zip(d["axis_order"],value))
        require(canon(value) not in inputs,"duplicate canonical replay input")
        inputs.add(canon(value))
        require(isinstance(w["expected"],(dict,list)) and w["expected"],"empty expected observation (no-effect must be explicit)")
        require(isinstance(w["transitions"],list) and w["transitions"],"no reachable transition evidence")
    e,a=cover(ws,d["transition_mode"])
    require(e==d["required_edges"] and a==d["required_adjacent"],"missing/unexpected transition or adjacent cut class")
    pairs=[]
    if d["enumeration"]=="cartesian":
        feasible=cartesian(d);require(inputs==feasible,"missing/unexpected feasible axis combination")
        pairs=pair_inventory(feasible);require(pairs==pair_inventory(inputs),"missing feasible pair")
    return ws,len(e),len(a),len(pairs)

def verify_runtime(domain_name,d,ws,transcript,local_only=False):
    require(local_only or d["observer"]["state"]=="implemented","observer not implemented; cannot qualify")
    expected={w["id"]:w["expected"] for w in ws};actual={};marker_count=0;ok_count=0
    test_line="test "+d["observer"]["test"]+" ... ok"
    prefix="test "+d["observer"]["test"]+" ... "
    prefixed=[];loose_ok=[];summary=[];running=[]
    for lineno,line in enumerate(transcript.decode("utf-8").split("\n"),1):
        if line.endswith("\r"):line=line[:-1]
        if line=="running 1 test":running.append(lineno)
        elif line.startswith("running ") and (" test" in line):raise Invalid("not a single-test observer transcript")
        if line.startswith("test result:"):
            require(re.fullmatch(r"test result: ok\. 1 passed; 0 failed; 0 ignored; 0 measured; [0-9]+ filtered out; finished in [0-9.]+s",line) is not None,"observer summary is not one successful test")
            summary.append(lineno)
        if line==test_line:ok_count+=1
        elif line=="ok":loose_ok.append(lineno)
        elif line.startswith("test ") and " ... " in line:
            require(line.startswith(prefix+MARKER+"\t"),"unexpected or failed named test record")
        if MARKER not in line:continue
        marker_count+=1;raw=line
        if line.startswith(prefix):
            require(marker_count==1 and not prefixed,"duplicate/misplaced named trace prefix")
            prefixed.append(lineno);line=line[len(prefix):]
        parts=line.split("\t",3)
        require(len(parts)==4 and parts[0]==MARKER and parts[1]==domain_name,"malformed/foreign trace marker line "+str(lineno))
        tid=parts[2];require(tid in expected and tid not in actual,"unknown/duplicate actual witness "+tid)
        observed=load_json(parts[3]);require(canon(observed)==canon(expected[tid]),"wrong actual state/effect observation "+tid)
        actual[tid]={"line":lineno,"raw_line_sha256":sha(raw.encode()),"observed_sha256":sha(canon(observed).encode())}
    require(set(actual)==set(expected) and marker_count==len(expected),"missing actual witnesses")
    require(len(running)==len(summary)==1 and running[0]<summary[0],"missing/duplicate single-test execution envelope")
    require(all(running[0]<x["line"]<summary[0] for x in actual.values()),"trace outside test execution envelope")
    if prefixed:
        require(ok_count==0 and len(loose_ok)==1 and max(x["line"] for x in actual.values())<loose_ok[0]<summary[0],"missing/duplicate or mixed nocapture completion")
    else:
        require(ok_count==1 and not loose_ok,"exact named observer did not pass exactly once (skipped or duplicate)")
    return actual

def verify_context(context, candidate, plan_hash, log_hash, domain, d):
    exact(context,"candidate_sha workflow run_id attempt job_id step_name head_sha conclusion artifact_id artifact_sha256 plan_sha256 log_sha256 domain observer", "external CI context")
    require(isinstance(candidate,str) and HEAD.fullmatch(candidate) and context["candidate_sha"]==candidate==context["head_sha"],"stale CI candidate")
    require(context["domain"]==domain and context["observer"]==d["observer"]["test"] and context["log_sha256"]==log_hash and context["plan_sha256"]==plan_hash,"wrong CI artifact binding")
    require(context["conclusion"]=="success" and all(isinstance(context[k],int) and not isinstance(context[k],bool) and context[k]>0 for k in ("run_id","attempt","job_id","artifact_id")),"incomplete run identity")
    require(all(isinstance(context[k],str) and context[k] for k in ("workflow","step_name")) and isinstance(context["artifact_sha256"],str) and HASH.fullmatch(context["artifact_sha256"]),"missing workflow/step/archive digest")
    # The caller MUST supply actual context from a trusted independent official
    # CI finalizer, not local JSON. This function checks binding, not authenticity.

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--self-test",action="store_true")
    p.add_argument("--plan",type=Path);p.add_argument("--plan-sha256");p.add_argument("--registry",type=Path)
    p.add_argument("--domain");p.add_argument("--witness",type=Path);p.add_argument("--oracle",type=Path);p.add_argument("--regenerated-witness",type=Path)
    p.add_argument("--runtime-log",type=Path);p.add_argument("--local-runtime-log",type=Path);p.add_argument("--candidate-sha");p.add_argument("--external-ci-context",type=Path)
    args=p.parse_args()
    if args.self_test:
        require(not any(v for k,v in vars(args).items() if k!="self_test"),"self-test has no real evidence input")
        self_test();return
    require(all((args.plan,args.plan_sha256,args.registry,args.domain,args.witness,args.oracle,args.regenerated_witness)),"explicit reviewed model inputs required")
    b=args.plan.read_bytes();require(sha(b)==args.plan_sha256,"reviewed plan SHA mismatch")
    plan=load_json(b.decode());count=plan_validate(plan,args.registry.read_bytes())
    require(args.domain in plan["domains"],"unknown domain");d=plan["domains"][args.domain]
    ws,e,a,pairs=verify_model(args.domain,d,args.witness.read_bytes(),args.oracle.read_bytes(),args.regenerated_witness.read_bytes())
    print(f"STRUCTURAL INDEPENDENT MODEL COVERAGE: {count} registry cells visible, {len(ws)} replay inputs, {e} edges, {a} adjacent cuts ({d['transition_mode']}), {pairs} feasible pairs for {args.domain}")
    require(not (args.runtime_log and args.local_runtime_log),"choose local or CI runtime log, not both")
    if args.local_runtime_log:
        require(not args.external_ci_context and not args.candidate_sha,"local observation cannot claim CI context")
        log=args.local_runtime_log.read_bytes();observed=verify_runtime(args.domain,d,ws,log,local_only=True)
        print(f"LOCAL STRUCTURE ONLY: {len(observed)} exact named runtime observations, raw log sha256 {sha(log)}; no authenticated CI/mutation qualification")
    elif args.runtime_log:
        require(args.external_ci_context and args.candidate_sha,"exact externally authenticated CI context required for runtime binding")
        log=args.runtime_log.read_bytes();verify_context(load_json(args.external_ci_context.read_text()),args.candidate_sha,sha(b),sha(log),args.domain,d)
        observed=verify_runtime(args.domain,d,ws,log);print(f"STRUCTURE ONLY: {len(observed)} exact named runtime observations. CI context binding checked; authentication and mutation qualification separate.")
    else:
        require(not args.external_ci_context and not args.candidate_sha,"context without runtime evidence")
        print("MODEL ONLY: no runtime observations or mutation qualification")
    print("No cell admission; use reviewed existing five-kind semantic admission and authenticated functional mutation finalizer.")

# Self-test does not pretend a synthetic registry has real digest. Exercise
# plan validation with the actual checked-in frozen registry when supplied
# through the separate sibling fixture; synthetic rows never leave self-test.
def self_test():
    import class_oracle as oracle
    ws=oracle.witnesses();raw=("\n".join(canon(w) for w in ws)+"\n").encode();ob=Path(oracle.__file__).read_bytes()
    d=load_json((Path(__file__).parent/"class-plan.json").read_text())["domains"][oracle.DOMAIN]
    d["observer"]["state"]="implemented" # synthetic fixture only
    def reject(label,f):
        try:f()
        except (Invalid,ValueError,TypeError,KeyError):print("REJECTED SYNTHETIC:",label);return
        raise AssertionError("accepted synthetic negative: "+label)
    verify_model(oracle.DOMAIN,d,raw,ob,raw)
    lines=[MARKER+"\t"+oracle.DOMAIN+"\t"+w["id"]+"\t"+canon(w["expected"]) for w in ws]
    ok="test "+d["observer"]["test"]+" ... ok"
    summary="test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
    def run(ls,dd=d):return verify_runtime(oracle.DOMAIN,dd,ws,("\n".join(["running 1 test",*ls,summary])+"\n").encode())
    assert len(run([ok,*lines]))==len(ws)
    prefix="test "+d["observer"]["test"]+" ... "
    nocapture=[prefix+lines[0],*lines[1:],"ok"]
    assert len(run(nocapture))==len(ws)
    reject("mixed capture forms",lambda:run([ok,*nocapture]))
    reject("nocapture missing standalone completion",lambda:run(nocapture[:-1]))
    reject("nocapture duplicate standalone completion",lambda:run([*nocapture,"ok"]))
    reject("arbitrary prefixed marker",lambda:run(["test other ... "+lines[0],*lines[1:],"ok"]))
    reject("failed test summary",lambda:verify_runtime(oracle.DOMAIN,d,ws,("\n".join(["running 1 test",*nocapture,summary.replace("ok. 1 passed; 0 failed","FAILED. 0 passed; 1 failed")])+"\n").encode()))
    reject("duplicate test summary",lambda:run([*nocapture,summary]))
    reject("missing trace",lambda:run([ok,*lines[:-1]]))
    reject("duplicate trace / copied grep",lambda:run([ok,*lines,lines[0]]))
    reject("unknown trace",lambda:run([ok,*lines,lines[0].replace(ws[0]["id"],"unknown")]))
    reject("skipped observer",lambda:run([*lines]))
    reject("duplicate observer",lambda:run([ok,ok,*lines]))
    reject("wrong test",lambda:run(["test other ... ok",*lines]))
    reject("false green wrong actual state",lambda:run([ok,*lines[:-1],lines[-1].rsplit("\t",1)[0]+"\t[]"]))
    reject("malformed marker",lambda:run([ok,*lines,MARKER+" bogus"]))
    reject("foreign domain",lambda:run([ok,*lines[:-1],lines[-1].replace(oracle.DOMAIN,"other",1)]))
    reject("duplicate observation JSON key",lambda:run([ok,*lines[:-1],lines[-1].rsplit("\t",1)[0]+'\t{"x":1,"x":2}']))
    reject("wrong oracle digest",lambda:verify_model(oracle.DOMAIN,d,raw,b"runtime",raw))
    reject("replay differs",lambda:verify_model(oracle.DOMAIN,d,raw,ob,b"different"))
    bad=copy.deepcopy(d);bad["observer"]["state"]="planned";reject("unimplemented observer",lambda:run([ok,*lines],bad))
    # Even if the witness digest is re-pinned, the independently declared
    # feasible Cartesian universe and cut coverage refuse omission.
    reduced=("\n".join(canon(w) for w in ws[:-1])+"\n").encode();bad=copy.deepcopy(d);bad["witness_sha256"]=sha(reduced)
    reject("omitted feasible axis combination with new witness hash",lambda:verify_model(oracle.DOMAIN,bad,reduced,ob,reduced))
    bad=copy.deepcopy(d);bad["required_edges"]=bad["required_edges"][:-1];reject("missing transition class",lambda:verify_model(oracle.DOMAIN,bad,raw,ob,raw))
    bad=copy.deepcopy(d);bad["required_adjacent"]=bad["required_adjacent"][:-1];reject("missing adjacent class",lambda:verify_model(oracle.DOMAIN,bad,raw,ob,raw))
    # Local copy is exact public frozen registry, no generated expectations.
    base=Path(__file__).parent;registry_path=base/"semantic-transition-registry.tsv"
    if not registry_path.is_file():registry_path=base.parent/"semantic-transition-registry.tsv"
    registry=registry_path.read_bytes();plan=load_json((base/"class-plan.json").read_text());plan_validate(plan,registry)
    bad=copy.deepcopy(plan);bad["classes"].pop();reject("missing registry class",lambda:plan_validate(bad,registry))
    bad=copy.deepcopy(plan);bad["classes"].append(bad["classes"][0]);reject("duplicate registry class",lambda:plan_validate(bad,registry))
    bad=copy.deepcopy(plan);bad["domains"][oracle.DOMAIN]["oracle_kind"]="derived_from_runtime";reject("source-derived expectation",lambda:plan_validate(bad,registry))
    bad=copy.deepcopy(plan);bad["classes"][0]["state"]="qualified";reject("self-asserted qualified cell",lambda:plan_validate(bad,registry))
    bad=copy.deepcopy(plan);bad["domains"][oracle.DOMAIN]["critical_mutations"]={};reject("omitted mutation sensitivity obligation",lambda:plan_validate(bad,registry))
    print("PASS SYNTHETIC STRUCTURAL CLASS COVERAGE CONTROLS; no actual runtime/CI evidence")

if __name__=="__main__":
    try:main()
    except (Invalid,ValueError,TypeError,KeyError,OSError) as exc:raise SystemExit("BLOCKED CLASS COVERAGE: "+str(exc))
