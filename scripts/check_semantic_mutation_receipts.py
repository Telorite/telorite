#!/usr/bin/env python3
"""Proposed structural verifier for reviewed, isolated functional mutation receipts.

Never edits/executes a patch or test. Trust rests on the separately reviewed
manifest and the authenticated producer/CI artifact handoff. No admission mapping
is written. --self-test generates only synthetic metadata/logs.
"""
from __future__ import annotations
import argparse, copy, hashlib, json, pathlib, re, tempfile
from pathlib import Path, PurePosixPath

REGISTRY = "167184aa1428e7cf78ee7bdcf795c05c927bd1de399f7f78e26703ac7d9dc29c"
CELLS = {f"{p}{i:02}" for p,n in [('O',8),('S',9),('D',10),('P',6),('V',8),('W',2),('E',2)] for i in range(1,n+1)}
REPO = "Telorite/telorite"
WORKFLOW = ".github/workflows/semantic-functional-mutations.yml"
STEP = "Run reviewed semantic functional mutation cases"
PHASES = ("baseline","mutant","restored")
EMPTY = hashlib.sha256(b"").hexdigest()
HEX64 = re.compile(r"[a-f0-9]{64}\Z")
HEX40 = re.compile(r"[a-f0-9]{40}\Z")
TOKEN = re.compile(r"[A-Za-z0-9_.-]+\Z")
TESTNAME = re.compile(r"[A-Za-z0-9_:]+\Z")
RESULT = re.compile(r"test ([A-Za-z0-9_:]+) \.\.\. (ok|FAILED|ignored)\Z")
SUMMARY = re.compile(r"test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out; finished in [0-9.]+s\Z")

class Invalid(ValueError): pass

def req(ok, why):
    if not ok: raise Invalid(why)

def sha(raw): return hashlib.sha256(raw).hexdigest()
def json_raw(raw):
    def pairs(xs):
        d = {}
        for k,v in xs:
            req(k not in d, "duplicate JSON key: "+k)
            d[k]=v
        return d
    def constants(x): raise Invalid("nonfinite JSON value: "+x)
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=constants)

def fields(x, keys, label):
    req(type(x) is dict and set(x)==set(keys.split()), label+": unexpected fields")
def regex(x, r): return type(x) is str and r.fullmatch(x) is not None
def pos(x): return type(x) is int and x>0
def unique(xs, key, label):
    req(type(xs) is list and bool(xs), label+": empty")
    out={}
    for x in xs:
        req(type(x) is dict and regex(x.get(key),TOKEN), label+": invalid "+key)
        req(x[key] not in out, label+": duplicate "+x[key])
        out[x[key]]=x
    return out

def checked_path(x):
    req(type(x) is str and x and re.fullmatch(r"[A-Za-z0-9_.\-/]+",x), "bad relative path")
    p=PurePosixPath(x)
    req(not p.is_absolute() and ".." not in p.parts and str(p)==x, "bad relative path")
    return p

def policy_path(x):
    p=checked_path(x)
    req(len(p.parts)>=4 and p.parts[0]=="crates" and p.parts[2]=="src" and x.endswith(".rs"),"non-production path")
    req("tests" not in p.parts and p.name not in ("tests.rs","test.rs"), "test path in mutation")

def expected_build(c):
    argv=["cargo","+"+c["toolchain"],"test","--locked","--offline","--no-run","--message-format","json","-p",c["package"]]
    if c["kind"]=="test": argv += ["--test",c["target"]]
    else: argv += ["--lib"]
    if not c["default_features"]: argv += ["--no-default-features"]
    if c["features"]: argv += ["--features",",".join(c["features"])]
    return argv

def validate_manifest(m):
    fields(m,"schema registry_sha256 cases", "manifest")
    req(type(m["schema"]) is int and m["schema"]==2 and m["registry_sha256"]==REGISTRY,"manifest schema or registry digest")
    cases=unique(m["cases"],"id","manifest cases")
    for cid,c in cases.items():
        fields(c,"id cell patch_sha256 paths affected_packages toolchain package target kind default_features features observers", cid)
        req(c["cell"] in CELLS and regex(c["patch_sha256"],HEX64),cid+": invalid cell or patch hash")
        req(type(c["paths"]) is list and bool(c["paths"]) and c["paths"]==sorted(set(c["paths"])),cid+": paths not unique sorted")
        for p in c["paths"]: policy_path(p)
        req(type(c["affected_packages"]) is list and bool(c["affected_packages"]) and all(regex(p,TOKEN) for p in c["affected_packages"]) and c["affected_packages"]==sorted(set(c["affected_packages"])),cid+": invalid affected package inventory")
        req(all(regex(c[k],TOKEN) for k in ("toolchain","package","target")) and c["kind"] in ("lib","test"),cid+": unsupported build identity")
        req(type(c["default_features"]) is bool and type(c["features"]) is list and all(regex(f,TOKEN) for f in c["features"]) and c["features"]==sorted(set(c["features"])),cid+": features")
        obs=unique(c["observers"],"id",cid+" observers")
        names=set(); failures=0
        for o in obs.values():
            fields(o,"id name mutant failure_line",cid+" observer")
            req(regex(o["name"],TESTNAME) and o["name"] not in names,cid+": duplicate/invalid exact test name")
            names.add(o["name"])
            req(o["mutant"] in ("ok","FAILED"),cid+": invalid mutant result")
            if o["mutant"]=="FAILED":
                failures+=1
                line=o["failure_line"]
                req(type(line) is str and len(line.strip())>=16 and line==line.strip() and "\n" not in line and "\r" not in line and not re.match(r"^(test |test result:|running |failures:|SEMANTIC_RUN|SEMANTIC_BUILD|thread .*panicked at|assertion failed$)",line),cid+": insufficient contract-specific failure line")
            else: req(o["failure_line"] is None,cid+": unexpected failure line")
        req(failures>0,cid+": no expected failing observer")
    return cases

class Artifacts:
    def __init__(self,root): self.root=root.resolve(strict=True); self.paths=set(); self.ids=set()
    def read(self,a):
        fields(a,"path sha256","artifact")
        p=checked_path(a["path"]); full=(self.root/p).resolve(strict=True)
        req(full.is_file() and full.is_relative_to(self.root) and full==self.root/p,"artifact outside root or symlink")
        req(full not in self.paths,"reused artifact path "+str(p))
        self.paths.add(full); data=full.read_bytes()
        req(regex(a["sha256"],HEX64) and sha(data)==a["sha256"],"artifact hash mismatch "+str(p))
        return data
    def exec_id(self,x,expected):
        req(type(x) is str and x==expected and x not in self.ids,"unexpected or reused execution id")
        self.ids.add(x)

def envelope(raw,start,end):
    # No universal-newline remapping; markers and body records must be exact.
    text=raw.decode("utf-8")
    req(not any(ch in text for ch in "\r\x00\v\f\x1c\x1d\x1e\x85\u2028\u2029"),"unexpected record separator in transcript")
    req(text.endswith("\n"),"unterminated transcript")
    lines=text[:-1].split("\n")
    req(len(lines)>=3 and lines[0]==start and lines[-1]==end and lines.count(start)==lines.count(end)==1,"missing/duplicate/misplaced execution marker")
    req(not any(x.startswith(("SEMANTIC_RUN ","SEMANTIC_BUILD ","SEMANTIC_PREBUILD ")) for x in lines[1:-1]),"unexpected nested marker")
    return lines[1:-1]

def patch_paths(raw):
    # Version 1 accepts only standard git diff for modifications of existing
    # tracked regular source files; independent review still checks semantics.
    text=raw.decode("utf-8")
    lines=text.splitlines()
    req(lines and lines[0].startswith("diff --git "),"not a git diff")
    req(not any(x.startswith(("new file mode ","deleted file mode ","old mode ","new mode ","rename from ","rename to ","copy from ","copy to ","GIT binary patch","Binary files ")) for x in lines),"non-modification patch")
    names=[]; sections=[]
    for line in lines:
        if line.startswith("diff --git "):
            m=re.fullmatch(r"diff --git a/([A-Za-z0-9_.\-/]+) b/([A-Za-z0-9_.\-/]+)",line)
            req(m is not None and m[1]==m[2],"patch path mismatch")
            policy_path(m[1]); names.append(m[1]); sections.append([])
        else: sections[-1].append(line)
    req(len(set(names))==len(names),"duplicate patch sections")
    for name,part in zip(names,sections):
        req(part.count("--- a/"+name)==1 and part.count("+++ b/"+name)==1 and any(x.startswith("@@ ") for x in part),"patch not a reviewed text modification")
    return sorted(names)

def verify_source_pair(item, source, label):
    req(item["source_before"]==source and item["source_after"]==source,label+": checkout/diff/status changed during execution")

def package_id_matches(package_id,pkg):
    return type(package_id) is str and (("#"+pkg+"@") in package_id or ("/"+pkg+"#") in package_id or package_id.startswith(pkg+" "))

def cleanup_packages(c):
    return sorted(set(c["affected_packages"]+[c["package"]]))

def cleanup_argvs(c,td):
    return [["cargo","+"+c["toolchain"],"clean","--locked","--offline","-p",pkg,"--target-dir",td] for pkg in cleanup_packages(c)]

def verify_product_artifacts(records,c):
    # A fresh test executable alone does not establish a freshly compiled
    # library. Every affected package must have a fresh product target record,
    # including dependencies of the selected integration test.
    kinds={"lib","rlib","dylib","cdylib","staticlib","proc-macro","bin"}
    for pkg in c["affected_packages"]:
        selected=[r for r in records if r["reason"]=="compiler-artifact" and package_id_matches(r.get("package_id"),pkg) and bool(kinds & set(r.get("target",{}).get("kind",[])))]
        req(bool(selected) and all(r.get("fresh") is False for r in selected),"affected package not freshly compiled: "+pkg)
        if c["kind"]=="test" or pkg!=c["package"]:
            req(any(r.get("profile",{}).get("test") is False for r in selected),"missing freshly compiled ordinary product target: "+pkg)

def verify_prebuild(pre,c,artifacts,eid,td,prior,seen,source):
    fields(pre,"id method argv previous_executable previous_sha256 rc guard source_before source_after log","prebuild")
    artifacts.exec_id(pre["id"],eid)
    verify_source_pair(pre,source,"prebuild")
    req(type(pre["rc"]) is int and pre["rc"]==0 and pre["guard"]=="normal","prebuild cleanup interrupted or failed")
    req(pre["method"] in ("new-cache","package-scoped"),"whole affected package rebuild required")
    if prior is None:
        req(pre["previous_executable"] is None and pre["previous_sha256"] is None,"unbound prior executable")
    else:
        req(pre["previous_executable"]==prior["executable"] and pre["previous_sha256"]==prior["binary_sha256"],"stale or different previous executable")
        prev=PurePosixPath(prior["executable"])
        req(prev.is_absolute() and ".." not in prev.parts and prev.is_relative_to(PurePosixPath(td)),"previous executable outside isolated cache")
    lines=envelope(artifacts.read(pre["log"]),"SEMANTIC_PREBUILD "+eid+" START","SEMANTIC_PREBUILD "+eid+" END 0 normal")
    if pre["method"]=="new-cache":
        req(not seen and prior is None and pre["argv"]==[],"existing cache not eligible for new-cache")
        req(lines==["NEW_TARGET_CACHE "+td],"missing verified empty-cache observation")
    else:
        req(pre["argv"]==cleanup_argvs(c,td),"cleanup not limited to every affected/test package and isolated cache")
        expected=["PACKAGE_SCOPED_CLEAN "+pkg+" "+td for pkg in cleanup_packages(c)]
        req([line for line in lines if line.startswith("PACKAGE_SCOPED_CLEAN ")]==expected,"missing/duplicate/extra package cleanup observation")
        if prior is not None:
            req(lines.count("PREVIOUS_EXECUTABLE "+prior["binary_sha256"]+" "+prior["executable"])==1 and lines.count("SELECTED_EXECUTABLE_ABSENT "+prior["executable"])==1,"missing verified prior executable removal")
    return pre["method"]

def verify_build(b,c,artifacts,eid,prior,seen,source):
    fields(b,"id argv target_dir executable binary_sha256 rc guard source_before source_after prebuild log", "build")
    artifacts.exec_id(b["id"],eid)
    verify_source_pair(b,source,"build")
    req(b["argv"]==expected_build(c),"unexpected Cargo build argv")
    req(type(b["rc"]) is int and b["rc"]==0 and b["guard"]=="normal","compile failure or interrupted build")
    req(regex(b["binary_sha256"],HEX64),"missing actual executable digest")
    td=PurePosixPath(b["target_dir"]); exe=PurePosixPath(b["executable"])
    req(td.is_absolute() and exe.is_absolute() and str(td)==b["target_dir"] and str(exe)==b["executable"] and ".." not in td.parts and ".." not in exe.parts and exe.is_relative_to(td),"executable outside controlled target")
    method=verify_prebuild(b["prebuild"],c,artifacts,eid+".prebuild",str(td),prior,seen,source)
    raw=artifacts.read(b["log"])
    lines=envelope(raw,"SEMANTIC_BUILD "+eid+" START","SEMANTIC_BUILD "+eid+" END 0 normal")
    records=[json_raw((x+"\n").encode()) for x in lines if x.strip()]
    req(records and all(type(x) is dict and type(x.get("reason")) is str for x in records),"invalid Cargo JSON record")
    finished=[r for r in records if r["reason"]=="build-finished"]
    req(len(finished)==1 and finished[0].get("success") is True and records[-1] is finished[0],"compile did not finish successfully")
    req(not any(r["reason"]=="compiler-message" and r.get("message",{}).get("level") in ("error","failure-note","fatal") for r in records),"compiler error in transcript")
    selected=[r for r in records if r["reason"]=="compiler-artifact" and r.get("target",{}).get("name")==c["target"] and r.get("target",{}).get("kind")==[c["kind"]] and r.get("profile",{}).get("test") is True and r.get("executable")==b["executable"]]
    req(len(selected)==1 and selected[0].get("fresh") is False,"no unique newly compiled test executable")
    pkg=selected[0].get("package_id","")
    # Cargo path package ids can use a checkout-specific URI; path/binary
    # identity is independently fixed by manifest and trusted producer.
    req(package_id_matches(pkg,c["package"]),"unexpected compiler artifact package")
    verify_product_artifacts(records,c)
    return str(td),method

def verify_test(t,o,c,b,phase,artifacts,eid,source):
    fields(t,"id observer argv binary_sha256 binary_after_sha256 rc guard source_before source_after log", "test")
    artifacts.exec_id(t["id"],eid)
    verify_source_pair(t,source,"test")
    req(t["observer"]==o["id"] and t["binary_sha256"]==t["binary_after_sha256"]==b["binary_sha256"],"observer/binary mismatch or executable changed")
    argv=[b["executable"],"--exact",o["name"],"--format","pretty","--test-threads=1"]
    req(t["argv"]==argv,"unexpected exact test argv")
    expected=o["mutant"] if phase=="mutant" else "ok"
    rc=101 if expected=="FAILED" else 0
    req(type(t["rc"]) is int and t["rc"]==rc and t["guard"]=="normal","wrong test exit or interrupted test")
    raw=artifacts.read(t["log"])
    prefix="SEMANTIC_RUN "+eid
    lines=envelope(raw,prefix+" START "+b["binary_sha256"],prefix+" END "+str(rc)+" normal")
    req(lines.count("running 1 test")==1 and [x for x in lines if re.fullmatch(r"running \d+ tests?",x)]==["running 1 test"],"not exactly one executed test")
    results=[m.groups() for x in lines if (m:=RESULT.fullmatch(x))]
    req(results==[(o["name"],expected)],"missing/duplicate/wrong named test result")
    summaries=[m.groups() for x in lines if (m:=SUMMARY.fullmatch(x))]
    counts=("0","1") if expected=="FAILED" else ("1","0")
    req(len(summaries)==1 and summaries[0][0:5]==(expected,*counts,"0","0"),"invalid exact test summary")
    req(not any("could not compile" in x or "error: test failed" in x for x in lines),"child output is not direct compiled-test result")
    if expected=="FAILED": req(lines.count(o["failure_line"])==1,"contract-specific failure observation missing/duplicated")
    elif o["failure_line"]: req(o["failure_line"] not in lines,"failure marker in successful observer")

def verify(manifest,bundle,candidate,manifest_hash,root,context=None,bundle_hash=None):
    cases=validate_manifest(manifest)
    req(regex(candidate,HEX40) and regex(manifest_hash,HEX64),"invalid candidate or manifest hash")
    fields(bundle,"schema candidate_sha manifest_sha256 registry_sha256 scope invocation completed run cases","bundle")
    req(type(bundle["schema"]) is int and bundle["schema"]==3 and bundle["candidate_sha"]==candidate and bundle["manifest_sha256"]==manifest_hash and bundle["registry_sha256"]==REGISTRY,"stale bundle candidate, manifest or registry")
    req(bundle["completed"] is True and bundle["scope"] in ("local","ci","synthetic") and regex(bundle["invocation"],TOKEN),"incomplete or invalid bundle")
    inv=bundle["invocation"]
    if bundle["scope"]=="ci":
        fields(bundle["run"],"run_id attempt job_id","CI binding")
        req(all(pos(bundle["run"][k]) for k in bundle["run"]),"invalid CI binding")
    else: req(bundle["run"] is None,"local/synthetic run cannot claim CI")
    got=unique(bundle["cases"],"id","receipt cases")
    req(got.keys()==cases.keys(),"missing or extra reviewed cases")
    artifacts=Artifacts(root); targets=set(); latest={}
    for cid,c in cases.items():
        receipt=got[cid]; fields(receipt,"id phases",cid+" receipt")
        phases=unique(receipt["phases"],"phase",cid+" phases")
        req(list(phases)==list(PHASES),"missing, duplicate, or unordered phases")
        for phase in PHASES:
            p=phases[phase]
            fields(p,"phase head_sha status paths diff build tests",cid+"/"+phase)
            req(p["head_sha"]==candidate,"stale phase checkout")
            diff=artifacts.read(p["diff"])
            if phase=="mutant":
                req(sha(diff)==c["patch_sha256"] and p["paths"]==c["paths"] and patch_paths(diff)==c["paths"],"wrong actual production patch")
                req(p["status"]==[" M "+name for name in c["paths"]],"unexpected dirty paths")
            else: req(diff==b"" and p["paths"]==[] and p["status"]==[],"baseline/restored source not clean")
            eid=inv+"."+cid+"."+phase
            source={"head_sha":candidate,"status":p["status"],"diff_sha256":sha(diff)}
            td=p["build"]["target_dir"]
            key=(td,c["package"],c["kind"],c["target"],c["toolchain"],c["default_features"],tuple(c["features"]))
            target_dir,method=verify_build(p["build"],c,artifacts,eid+".build",latest.get(key),td in targets,source)
            if method=="package-scoped":
                latest={k:v for k,v in latest.items() if not (k[0]==td and k[1] in cleanup_packages(c))}
            targets.add(target_dir)
            latest[key]=p["build"]
            if phase=="baseline": baseline_binary=p["build"]["binary_sha256"]
            elif phase=="mutant": req(p["build"]["binary_sha256"]!=baseline_binary,"mutant executable identical to baseline")
            tests=unique(p["tests"],"observer",cid+" "+phase+" tests")
            obs=unique(c["observers"],"id",cid+" observers")
            req(tests.keys()==obs.keys(),"missing/extra observer execution")
            for oid,o in obs.items(): verify_test(tests[oid],o,c,p["build"],phase,artifacts,eid+"."+oid,source)
    ci_bound=False
    if context is not None:
        req(bundle["scope"]=="ci","local/synthetic receipts cannot be CI evidence")
        fields(context,"repository workflow job_name step_name run_id attempt job_id head_sha status conclusion job_status job_conclusion step_status step_conclusion artifact_id artifact_sha256 bundle_sha256 manifest_sha256", "external CI context")
        req(context["repository"]==REPO and context["workflow"]==WORKFLOW and context["job_name"]=="semantic-functional-mutations" and context["step_name"]==STEP,"wrong CI producer")
        req(context["head_sha"]==candidate and context["manifest_sha256"]==manifest_hash and context["bundle_sha256"]==bundle_hash,"stale or different downloaded bundle")
        req(all(context[k]==bundle["run"][k] for k in ("run_id","attempt","job_id")) and pos(context["artifact_id"]) and regex(context["artifact_sha256"],HEX64),"wrong CI attempt/job/artifact")
        req(all(context[k]=="completed" for k in ("status","job_status","step_status")) and all(context[k]=="success" for k in ("conclusion","job_conclusion","step_conclusion")),"CI run/job/step not completed successfully")
        ci_bound=True
    return sorted({c["cell"] for c in cases.values()}), len(cases), ci_bound

def self_test():
    # Synthetic snippets only; no real code, compile, mutation, test or CI.
    candidate="1"*40; patch=b"diff --git a/crates/toy/src/example.rs b/crates/toy/src/example.rs\nindex 1111111..2222222 100644\n--- a/crates/toy/src/example.rs\n+++ b/crates/toy/src/example.rs\n@@ -1 +1 @@\n-old\n+new\n"
    c={"id":"toy","cell":"S01","patch_sha256":sha(patch),"paths":["crates/toy/src/example.rs"],"affected_packages":["toy"],"toolchain":"stable","package":"toy","target":"sample","kind":"test","default_features":True,"features":[],"observers":[{"id":"observe","name":"toy_observer","mutant":"FAILED","failure_line":"toy contract assertion disagrees"}]}
    m={"schema":2,"registry_sha256":REGISTRY,"cases":[c]}
    mh=sha(json.dumps(m,sort_keys=True).encode())
    with tempfile.TemporaryDirectory(prefix="synthetic-mutation-receipt-") as tmp:
        root=Path(tmp); inv="toy-invocation"
        def artifact(name,raw):
            p=root/name; p.write_bytes(raw)
            return {"path":name,"sha256":sha(raw)}
        def alter(a,raw): (root/a["path"]).write_bytes(raw);a["sha256"]=sha(raw)
        phases=[]
        for phase in PHASES:
            eid=inv+".toy."+phase; td="/toy/shared-target"; exe=td+"/sample"; bh=("b" if phase=="mutant" else "a")*64
            source={"head_sha":candidate,"status":[" M "+c["paths"][0]] if phase=="mutant" else [],"diff_sha256":sha(patch if phase=="mutant" else b"")}
            method={"baseline":"new-cache","mutant":"package-scoped","restored":"package-scoped"}[phase]
            prior=phases[-1]["build"] if phases else None
            pre={"id":eid+".build.prebuild","method":method,"argv":cleanup_argvs(c,td) if method=="package-scoped" else [],"previous_executable":prior["executable"] if prior else None,"previous_sha256":prior["binary_sha256"] if prior else None,"rc":0,"guard":"normal","source_before":copy.deepcopy(source),"source_after":copy.deepcopy(source)}
            if method=="new-cache": obs=["NEW_TARGET_CACHE "+td]
            else:
                obs=["PREVIOUS_EXECUTABLE "+prior["binary_sha256"]+" "+prior["executable"],"SELECTED_EXECUTABLE_ABSENT "+prior["executable"]]
                if method=="package-scoped": obs.append("PACKAGE_SCOPED_CLEAN "+c["package"]+" "+td)
            pre["log"]=artifact(phase+".prebuild",("SEMANTIC_PREBUILD "+pre["id"]+" START\n"+"\n".join(obs)+"\nSEMANTIC_PREBUILD "+pre["id"]+" END 0 normal\n").encode())
            build={"id":eid+".build","argv":expected_build(c),"target_dir":td,"executable":exe,"binary_sha256":bh,"rc":0,"guard":"normal","source_before":copy.deepcopy(source),"source_after":copy.deepcopy(source),"prebuild":pre}
            js=[{"reason":"compiler-artifact","package_id":"path+file:///toy#toy@1.0.0","target":{"name":"toy","kind":["lib"]},"profile":{"test":False},"executable":None,"fresh":False},{"reason":"compiler-artifact","package_id":"path+file:///toy#toy@1.0.0","target":{"name":"sample","kind":["test"]},"profile":{"test":True},"executable":exe,"fresh":False},{"reason":"build-finished","success":True}]
            log=("SEMANTIC_BUILD "+build["id"]+" START\n"+"\n".join(map(json.dumps,js))+"\nSEMANTIC_BUILD "+build["id"]+" END 0 normal\n").encode()
            build["log"]=artifact(phase+".build",log)
            expected="FAILED" if phase=="mutant" else "ok";rc=101 if expected=="FAILED" else 0
            test={"id":eid+".observe","observer":"observe","argv":[exe,"--exact","toy_observer","--format","pretty","--test-threads=1"],"binary_sha256":bh,"binary_after_sha256":bh,"rc":rc,"guard":"normal","source_before":copy.deepcopy(source),"source_after":copy.deepcopy(source)}
            body="running 1 test\ntest toy_observer ... "+expected+"\n"
            if rc: body+="toy contract assertion disagrees\n"
            body+=f"test result: {expected}. {0 if rc else 1} passed; {1 if rc else 0} failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n"
            transcript=("SEMANTIC_RUN "+test["id"]+" START "+bh+"\n"+body+"SEMANTIC_RUN "+test["id"]+" END "+str(rc)+" normal\n").encode()
            test["log"]=artifact(phase+".test",transcript)
            phases.append({"phase":phase,"head_sha":candidate,"status":[" M "+c["paths"][0]] if rc else [],"paths":c["paths"] if rc else [],"diff":artifact(phase+".diff",patch if rc else b""),"build":build,"tests":[test]})
        b={"schema":3,"candidate_sha":candidate,"manifest_sha256":mh,"registry_sha256":REGISTRY,"scope":"synthetic","invocation":inv,"completed":True,"run":None,"cases":[{"id":"toy","phases":phases}]}
        assert verify(m,b,candidate,mh,root)==(["S01"],1,False)
        # Keep raw fixture bytes independently restored after each negative.
        original={p.name:p.read_bytes() for p in root.iterdir()}
        def bad(label,change,ctx=None):
            x=copy.deepcopy(b)
            change(x)
            try: verify(m,x,candidate,mh,root,ctx)
            except Invalid: print("REJECTED synthetic:",label)
            else: raise AssertionError("accepted negative: "+label)
            finally:
                for n,data in original.items(): (root/n).write_bytes(data)
        def p(x,i=1):return x["cases"][0]["phases"][i]
        def t(x):return p(x)["tests"][0]
        def rewrite(x,new,artifact_get=lambda x:t(x)["log"]):
            a=artifact_get(x);raw=(root/a["path"]).read_bytes();alter(a,new(raw))
        bad("stale candidate SHA",lambda x:x.update(candidate_sha="2"*40))
        bad("pending bundle",lambda x:x.update(completed=False))
        bad("missing reviewed case",lambda x:x.update(cases=[]))
        bad("missing restore",lambda x:x["cases"][0]["phases"].pop())
        bad("dirty restore",lambda x:p(x,2).update(status=[" M crates/toy/src/example.rs"]))
        bad("duplicate phase",lambda x:x["cases"][0]["phases"].append(p(x)))
        bad("compile failure",lambda x:p(x)["build"].update(rc=101))
        bad("compile not finished",lambda x:rewrite(x,lambda y:y.replace(b'"success": true',b'"success": false'),lambda x:p(x)["build"]["log"]))
        bad("unviable cached binary",lambda x:rewrite(x,lambda y:y.replace(b'"fresh": false',b'"fresh": true'),lambda x:p(x)["build"]["log"]))
        bad("timeout",lambda x:t(x).update(guard="deadline"))
        bad("wrong-test failure",lambda x:rewrite(x,lambda y:y.replace(b"test toy_observer ... FAILED",b"test unrelated ... FAILED")))
        bad("missing result marker",lambda x:rewrite(x,lambda y:y.replace(b"test toy_observer ... FAILED\n",b"")))
        bad("duplicate result marker",lambda x:rewrite(x,lambda y:y.replace(b"test toy_observer ... FAILED\n",b"test toy_observer ... FAILED\n"*2)))
        bad("missing assertion line",lambda x:rewrite(x,lambda y:y.replace(b"toy contract assertion disagrees\n",b"")))
        bad("wrong patch",lambda x:alter(p(x)["diff"],patch.replace(b"+new",b"+different")))
        bad("reused log",lambda x:t(x).update(log=p(x,0)["tests"][0]["log"]))
        bad("reused execution ID",lambda x:t(x).update(id=p(x,0)["tests"][0]["id"]))
        bad("zero tests run",lambda x:rewrite(x,lambda y:y.replace(b"running 1 test",b"running 0 tests")))
        bad("duplicate envelope",lambda x:rewrite(x,lambda y:y.splitlines(keepends=True)[0]+y))
        bad("binary mismatch",lambda x:t(x).update(binary_sha256="c"*64))
        bad("unchanged mutant executable",lambda x:p(x)["build"].update(binary_sha256=p(x,0)["build"]["binary_sha256"]))
        bad("missing observer",lambda x:p(x)["tests"].clear())
        bad("duplicate observer",lambda x:p(x)["tests"].append(t(x)))
        bad("wrong compiler artifact",lambda x:rewrite(x,lambda y:y.replace(b'"package_id": "path+file:///toy#toy@1.0.0"',b'"package_id": "path+file:///evil#evil@1.0.0"'),lambda x:p(x)["build"]["log"]))
        bad("failed baseline",lambda x:p(x,0)["tests"][0].update(rc=101))
        bad("existing cache masquerades as new",lambda x:p(x)["build"]["prebuild"].update(method="new-cache"))
        bad("stale previous executable hash",lambda x:p(x)["build"]["prebuild"].update(previous_sha256="e"*64))
        bad("stale previous executable path",lambda x:p(x)["build"]["prebuild"].update(previous_executable="/toy/shared-target/wrong"))
        bad("missing selected artifact absence",lambda x:rewrite(x,lambda y:y.replace(b"SELECTED_EXECUTABLE_ABSENT /toy/shared-target/sample\n",b""),lambda x:p(x)["build"]["prebuild"]["log"]))
        bad("broad package cleanup",lambda x:p(x,2)["build"]["prebuild"].update(argv=["cargo","+stable","clean"]))
        bad("interrupted cleanup",lambda x:p(x)["build"]["prebuild"].update(guard="deadline"))
        bad("checkout changed during build",lambda x:p(x)["build"]["source_after"].update(diff_sha256="f"*64))
        bad("checkout changed during test",lambda x:t(x)["source_after"].update(head_sha="2"*40))
        bad("binary changed during test",lambda x:t(x).update(binary_after_sha256="c"*64))
        bad("selected-executable only cleanup",lambda x:p(x)["build"]["prebuild"].update(method="selected-artifact"))
        bad("stale product library despite fresh test",lambda x:rewrite(x,lambda y:y.replace(b'"fresh": false',b'"fresh": true',1),lambda x:p(x)["build"]["log"]))
        bad("missing affected package cleanup marker",lambda x:rewrite(x,lambda y:y.replace(b"PACKAGE_SCOPED_CLEAN toy /toy/shared-target\n",b""),lambda x:p(x)["build"]["prebuild"]["log"]))
        x=copy.deepcopy(b);x["scope"]="ci";x["run"]={"run_id":42,"attempt":1,"job_id":7}
        ctx={"repository":REPO,"workflow":WORKFLOW,"job_name":"semantic-functional-mutations","step_name":STEP,"run_id":42,"attempt":1,"job_id":7,"head_sha":candidate,"status":"completed","conclusion":"success","job_status":"completed","job_conclusion":"success","step_status":"completed","step_conclusion":"success","artifact_id":9,"artifact_sha256":"a"*64,"bundle_sha256":"b"*64,"manifest_sha256":mh}
        assert verify(m,x,candidate,mh,root,ctx,"b"*64)==(["S01"],1,True)
        for label,change in [("CI still running",{"status":"in_progress"}),("step skipped",{"step_conclusion":"skipped"}),("stale CI attempt",{"attempt":2}),("wrong downloaded bundle",{"bundle_sha256":"c"*64}),("wrong CI head",{"head_sha":"2"*40})]:
            try: verify(m,x,candidate,mh,root,ctx|change,"b"*64)
            except Invalid: print("REJECTED synthetic:",label)
            else: raise AssertionError("accepted negative: "+label)
        print("PASS SYNTHETIC STRUCTURE ONLY: 42 negative controls; no real semantic evidence")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--self-test",action="store_true")
    p.add_argument("--candidate-sha");p.add_argument("--manifest-sha256")
    p.add_argument("--manifest",type=Path);p.add_argument("--bundle",type=Path)
    p.add_argument("--artifact-root",type=Path);p.add_argument("--externally-verified-ci-context",type=Path)
    p.add_argument("--require-ci",action="store_true")
    a=p.parse_args()
    if a.self_test:
        req(not any((a.manifest,a.bundle,a.candidate_sha,a.manifest_sha256,a.artifact_root,a.externally_verified_ci_context,a.require_ci)),"self-test cannot be real evidence")
        self_test();return 0
    req(all((a.manifest,a.bundle,a.candidate_sha,a.manifest_sha256,a.artifact_root)),"missing verification inputs")
    m=a.manifest.read_bytes(); b=a.bundle.read_bytes()
    req(sha(m)==a.manifest_sha256,"manifest hash differs from independently reviewed exact source")
    ctx=json_raw(a.externally_verified_ci_context.read_bytes()) if a.externally_verified_ci_context else None
    cells,n,bound=verify(json_raw(m),json_raw(b),a.candidate_sha,a.manifest_sha256,a.artifact_root,ctx,sha(b))
    req(not a.require_ci or bound,"no independently authenticated completed CI context supplied")
    print("STRUCTURAL VERIFICATION ONLY:",n,"reviewed cases;",len(cells),"represented cells:",",".join(cells))
    print("CI CONTEXT MATCH" if bound else "NO CI CLAIM; LOCAL/SYNTHETIC ONLY")
    print("No cell admission; verify manifest adequacy, producer authenticity, model/proof/runtime/CI independently.")
    return 0
if __name__=="__main__":
    try: raise SystemExit(main())
    except (Invalid,OSError,UnicodeError,TypeError,KeyError,ValueError) as e:
        print("FAIL:",e)
        raise SystemExit(1)
