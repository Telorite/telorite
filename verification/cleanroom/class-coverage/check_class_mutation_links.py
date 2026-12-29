#!/usr/bin/env python3
"""Bind class cut obligations to already authenticated mutation receipts.
This does NOT authenticate caller-supplied context; the existing official
GitHub finalizer and structural verifier must succeed first, on exact archive.
Synthetic controls are never qualification.
"""
import argparse, copy, json, re, tempfile
from pathlib import Path
import check_class_coverage as C


def inspect_log(root,t,marker,failure=None):
    C.exact(t["log"],"path sha256","receipt log")
    rel=Path(t["log"]["path"])
    C.require(not rel.is_absolute() and ".." not in rel.parts and rel.as_posix()==t["log"]["path"],"unsafe receipt path")
    path=root/rel
    C.require(path.resolve(strict=True)==path and path.is_file(),"unsafe receipt file")
    b=path.read_bytes();C.require(C.sha(b)==t["log"]["sha256"],"receipt log digest mismatch")
    lines=b.decode().splitlines();C.require(lines.count(marker)==1,"wrong/duplicate receipt test marker")
    if failure is not None:C.require(lines.count(failure)==1,"missing/duplicate intended witness failure")


def verify(plan, domain, witnesses, links, manifest, bundle, context, root, candidate, plan_bytes, manifest_bytes, bundle_bytes):
    C.exact(links,"schema candidate_sha plan_sha256 domain cuts","cut links")
    C.require(links["schema"]==1 and links["candidate_sha"]==candidate and links["plan_sha256"]==C.sha(plan_bytes) and links["domain"]==domain,"stale cut link binding")
    C.require(isinstance(candidate,str) and C.HEAD.fullmatch(candidate),"invalid exact head")
    d=plan["domains"][domain];cut_names=set(d["critical_mutations"])
    C.require(isinstance(links["cuts"],dict) and set(links["cuts"])==cut_names,"missing/unknown required mutant cut")
    C.require(d["observer"]["state"]=="implemented","observer not implemented")
    C.require(bundle["schema"]==3 and bundle["completed"] is True and bundle["scope"]=="ci" and bundle["candidate_sha"]==candidate,"incomplete or non-CI bundle")
    C.require(manifest["schema"]==2 and manifest["registry_sha256"]==plan["registry_sha256"]==bundle["registry_sha256"],"registry mismatch")
    # The existing finalizer verifies official archive and supplies this exact
    # context. Here we rebind it to actual bundle bytes, not a PASS string.
    C.require(context["head_sha"]==candidate and context["bundle_sha256"]==C.sha(bundle_bytes) and context["manifest_sha256"]==C.sha(manifest_bytes)==bundle["manifest_sha256"],"official CI context does not bind bundle/manifest")
    C.require(context["status"]==context["job_status"]==context["step_status"]=="completed" and context["conclusion"]==context["job_conclusion"]==context["step_conclusion"]=="success","incomplete CI status")
    C.require(all(isinstance(context[k],int) and not isinstance(context[k],bool) and context[k]>0 for k in ("run_id","attempt","job_id","artifact_id")),"missing official metadata")
    C.require(isinstance(context["artifact_sha256"],str) and C.HASH.fullmatch(context["artifact_sha256"]),"missing official archive hash")
    expected={w["id"] for w in witnesses};used_cases=set();used_receipts=set()
    m={c["id"]:c for c in manifest["cases"]};r={c["id"]:c for c in bundle["cases"]}
    C.require(len(m)==len(manifest["cases"]) and len(r)==len(bundle["cases"]) and set(m)==set(r),"duplicate or incomplete mutation inventory")
    for cut,link in sorted(links["cuts"].items()):
        C.exact(link,"case_id observer_id witness_id","cut link")
        cid,oid,wid=link["case_id"],link["observer_id"],link["witness_id"]
        C.require(cid in m and cid not in used_cases and wid in expected,"unknown/reused mutant or unknown witness")
        used_cases.add(cid);c=m[cid];receipt=r[cid]
        C.require(c["cell"] in d["cells"] and c["package"]==d["observer"]["package"] and c["target"]==d["observer"]["target"],"mutant not bound to class observer target")
        matching=[o for o in c["observers"] if o["id"]==oid]
        C.require(len(matching)==1,"unknown/duplicate mutant observer");o=matching[0]
        C.require(o["name"]==d["observer"]["test"] and o["mutant"]=="FAILED" and isinstance(o["failure_line"],str) and re.search(r"(?<![A-Za-z0-9_.:-])"+re.escape(wid)+r"(?![A-Za-z0-9_.:-])",o["failure_line"]),"mutant failure not tied to precise witness ID")
        C.require([p["phase"] for p in receipt["phases"]]==["baseline","mutant","restored"],"missing baseline/mutant/restored")
        for p in receipt["phases"]:
            tests=[t for t in p["tests"] if t["observer"]==oid]
            C.require(len(tests)==1,"missing/duplicate observation receipt");t=tests[0];rid=t["id"]
            C.require(rid not in used_receipts and t["guard"]=="normal" and p["build"]["rc"]==0 and p["build"]["guard"]=="normal","duplicate receipt, compile failure or timeout")
            used_receipts.add(rid);is_mutant=p["phase"]=="mutant"
            C.require(t["rc"]==(101 if is_mutant else 0),"wrong exact observer exit")
            inspect_log(root,t,"test "+o["name"]+" ... "+("FAILED" if is_mutant else "ok"),o["failure_line"] if is_mutant else None)
    return len(used_cases),len(used_receipts)


def self_test():
    # Tiny synthetic records exercise linkage only, never production evidence.
    with tempfile.TemporaryDirectory(prefix="class-links-synthetic-") as temp:
        root=Path(temp).resolve();candidate="a"*40;domain="toy";wid="toy-1"
        plan={"registry_sha256":C.REGISTRY,"domains":{domain:{"critical_mutations":{"cut":"required"},"cells":["D04"],"observer":{"state":"implemented","package":"toy","target":"test","test":"toy_test"}}}}
        manifest={"schema":2,"registry_sha256":C.REGISTRY,"cases":[{"id":"toy-mutant","cell":"D04","package":"toy","target":"test","observers":[{"id":"observe","name":"toy_test","mutant":"FAILED","failure_line":"actual projection mismatch: toy-1"}]}]}
        receipt={"id":"toy-mutant","phases":[]}
        for phase in ("baseline","mutant","restored"):
            file=root/(phase+".log");b=("test toy_test ... "+("FAILED\nactual projection mismatch: toy-1\n" if phase=="mutant" else "ok\n")).encode();file.write_bytes(b)
            receipt["phases"].append({"phase":phase,"build":{"rc":0,"guard":"normal"},"tests":[{"observer":"observe","id":phase,"guard":"normal","rc":101 if phase=="mutant" else 0,"log":{"path":file.name,"sha256":C.sha(b)}}]})
        pb=C.canon(plan).encode();mb=C.canon(manifest).encode();bundle={"schema":3,"completed":True,"scope":"ci","candidate_sha":candidate,"registry_sha256":C.REGISTRY,"manifest_sha256":C.sha(mb),"cases":[receipt]};bb=C.canon(bundle).encode()
        context={"head_sha":candidate,"bundle_sha256":C.sha(bb),"manifest_sha256":C.sha(mb),"status":"completed","job_status":"completed","step_status":"completed","conclusion":"success","job_conclusion":"success","step_conclusion":"success","run_id":1,"attempt":1,"job_id":1,"artifact_id":1,"artifact_sha256":"b"*64}
        links={"schema":1,"candidate_sha":candidate,"plan_sha256":C.sha(pb),"domain":domain,"cuts":{"cut":{"case_id":"toy-mutant","observer_id":"observe","witness_id":wid}}}
        def run(l=links,m=manifest,b=bundle,c=context,p=plan):return verify(p,domain,[{"id":wid}],l,m,b,c,root,candidate,pb,mb,bb)
        assert run()==(1,3)
        def reject(label,f):
            try:f()
            except (C.Invalid,ValueError,TypeError,KeyError,OSError):print("REJECTED SYNTHETIC:",label);return
            raise AssertionError("accepted synthetic negative: "+label)
        bad=copy.deepcopy(links);bad["cuts"]={};reject("missing mutant cut",lambda:run(l=bad))
        bad=copy.deepcopy(links);bad["cuts"]["cut"]["witness_id"]="other";reject("unknown witness",lambda:run(l=bad))
        bad=copy.deepcopy(links);bad["candidate_sha"]="b"*40;reject("stale candidate",lambda:run(l=bad))
        bad=copy.deepcopy(manifest);bad["cases"][0]["observers"][0]["failure_line"]="generic failure";reject("generic unrelated failure",lambda:run(m=bad))
        bad=copy.deepcopy(bundle);bad["cases"][0]["phases"][1]["build"]["rc"]=101;reject("compile failure",lambda:run(b=bad))
        bad=copy.deepcopy(bundle);bad["cases"][0]["phases"][1]["tests"][0]["guard"]="timeout";reject("timeout",lambda:run(b=bad))
        bad=copy.deepcopy(bundle);bad["cases"][0]["phases"][1]["tests"][0]["id"]="baseline";reject("reused observation",lambda:run(b=bad))
        bad=copy.deepcopy(context);bad["head_sha"]="b"*40;reject("wrong authenticated head",lambda:run(c=bad))
        bad=copy.deepcopy(context);bad["bundle_sha256"]="b"*64;reject("wrong authenticated bundle",lambda:run(c=bad))
        bad=copy.deepcopy(context);bad["conclusion"]="failure";reject("failed CI",lambda:run(c=bad))
        bad=copy.deepcopy(bundle);bad["completed"]=False;reject("incomplete mutation",lambda:run(b=bad))
        bad=copy.deepcopy(bundle);bad["cases"][0]["phases"][1]["tests"][0]["log"]["path"]="../escape";reject("unsafe log path",lambda:run(b=bad))
        print("PASS SYNTHETIC MUTATION-LINK STRUCTURE; no authenticated evidence")


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--self-test",action="store_true")
    for n in ("plan","registry","witness","links","manifest","bundle","context","artifact-root"):p.add_argument("--"+n,type=Path)
    p.add_argument("--candidate-sha");p.add_argument("--plan-sha256");p.add_argument("--domain")
    a=p.parse_args()
    if a.self_test:
        C.require(not any(v for k,v in vars(a).items() if k!="self_test"),"synthetic controls cannot use real evidence");self_test();return
    C.require(all(v for k,v in vars(a).items() if k!="self_test"),"all exact evidence inputs required")
    pb=a.plan.read_bytes();mb=a.manifest.read_bytes();bb=a.bundle.read_bytes();plan=C.load_json(pb.decode());C.require(C.sha(pb)==a.plan_sha256,"reviewed plan SHA mismatch")
    C.plan_validate(plan,a.registry.read_bytes());d=plan["domains"][a.domain];w=a.witness.read_bytes();C.require(C.sha(w)==d["witness_sha256"],"frozen witness SHA mismatch")
    n,r=verify(plan,a.domain,C.rows(w),C.load_json(a.links.read_text()),C.load_json(mb.decode()),C.load_json(bb.decode()),C.load_json(a.context.read_text()),a.artifact_root.resolve(strict=True),a.candidate_sha,pb,mb,bb)
    print(f"STRUCTURE ONLY: {n} reviewed cut links / {r} actual receipt references, externally verified CI context matched. Authentication and semantic adequacy separate; no admission.")

if __name__=="__main__":
    try:main()
    except (C.Invalid,ValueError,TypeError,KeyError,OSError) as exc:raise SystemExit("BLOCKED MUTATION LINKS: "+str(exc))
