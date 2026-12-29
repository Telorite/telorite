#!/usr/bin/env python3
"""Validate seven actual captured independent observer domains in ordinary CI.
No Cargo invocations. Independent regeneration uses only reviewed Python
contract inputs and disposable output. CI metadata is a self-observation;
authentication remains outside this checker.
"""
from collections import Counter
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path
import check_class_coverage as C
import controlled_preview_gate as P
import class_source_provenance as S

DOMAINS={"scheduler","outbox","drafter","terminal_cleanup_stage","scheduler_accounting","outbox_lifecycle",P.DOMAIN}
CORE_EXTRA={'scheduler_accounting': ('verification/cleanroom/generate_scheduler_accounting_traces.py', 'crates/teloxide-core/tests/fixtures/scheduler-accounting-traces.jsonl'), 'outbox_lifecycle': ('verification/cleanroom/generate_outbox_lifecycle_traces_v2.py', 'crates/teloxide-core/tests/fixtures/outbox-lifecycle-traces-v2.jsonl')}
PLAN_DIR="verification/cleanroom/class-coverage"
REGISTRY="verification/cleanroom/semantic-transition-registry.tsv"
OUTBOUND_GENERATOR="verification/cleanroom/generate_outbound_class_traces.py"
OUTBOUND_FIXTURE="crates/teloxide-core/tests/fixtures/outbound-class-traces.jsonl"
DRAFTER_FIXTURE="crates/teloxide/tests/fixtures/cleanroom/drafter-public-traces.jsonl"
TERMINAL_FIXTURE="crates/teloxide/tests/fixtures/cleanroom/terminal-cleanup-stage.witnesses.jsonl"


def combined(plan, witnesses, raw):
    """Consume actual --show-output transcript, not a grep-generated proxy.
    Raw marker must belong to exact libtest stdout section and one successful
    named test in same completed test-binary group. Reject every extra marker.
    """
    observers={plan["domains"][d]["observer"]["test"]:d for d in DOMAINS}
    C.require(len(observers)==len(DOMAINS),"duplicate composed observer name")
    expected={d:{w["id"]:w["expected"] for w in witnesses[d]} for d in DOMAINS}
    actual={d:{} for d in DOMAINS};seen_tests=Counter();seen_sections=Counter();groups=set()
    run=None;section=None;group_tests=Counter();group_sections=Counter();group_actual=set()
    result_re=re.compile(r"test result: ok\. ([0-9]+) passed; 0 failed; ([0-9]+) ignored; ([0-9]+) measured; ([0-9]+) filtered out; finished in [0-9.]+s")
    for number,line in enumerate(raw.decode("utf-8").split("\n"),1):
        if line.endswith("\r"):line=line[:-1]
        start=re.fullmatch(r"running ([0-9]+) tests?",line)
        if start:
            C.require(run is None,"previous libtest group missing result")
            run=int(start[1]);section=None;group_tests=Counter();group_sections=Counter();group_actual=set();continue
        header=re.fullmatch(r"---- (.+) stdout ----",line)
        if header:
            C.require(run is not None,"stdout section outside libtest group")
            section=observers.get(header[1])
            if section:
                group_sections[section]+=1;seen_sections[section]+=1
                C.require(group_sections[section]==seen_sections[section]==1,"duplicate observer stdout section")
            continue
        if line.startswith("test result:"):
            C.require(run is not None,"test result without running group")
            result=result_re.fullmatch(line);C.require(result is not None,"non-successful runtime group")
            C.require(sum(int(result[i]) for i in (1,2,3))==run,"libtest group count mismatch")
            for d in group_sections:
                C.require(group_tests[d]==group_sections[d]==1 and d in group_actual,"missing exact test success / stdout marker in group")
                C.require(d not in groups,"duplicate observer group");groups.add(d)
            C.require(set(group_tests)==set(group_sections),"named observer had no actual captured stdout section")
            run=None;section=None;continue
        if line in ("successes:","failures:","----"):
            section=None;continue
        for name,d in observers.items():
            prefix="test "+name+" ... "
            if line.startswith(prefix):
                C.require(run is not None and line==prefix+"ok","named observer skipped, failed or unexpected interleaving")
                group_tests[d]+=1;seen_tests[d]+=1
                C.require(group_tests[d]==seen_tests[d]==1,"duplicate named observer result")
                section=None
                break
        markers={"OUTBOUND_ACCOUNTING_TRACE_RAW":"scheduler_accounting","OUTBOX_LIFECYCLE_TRACE_RAW":"outbox_lifecycle"}
        if C.MARKER in line:
            parts=line.split("\t",3)
            C.require(len(parts)==4 and parts[0]==C.MARKER and parts[1] in DOMAINS-set(markers.values()),"malformed or unsupported class trace marker")
            d,tid=parts[1:3]
        elif any(k in line for k in markers):
            raw_parts=line.split("\t",2);C.require(len(raw_parts)==3 and raw_parts[0] in markers,"malformed dedicated class trace marker")
            d=markers[raw_parts[0]];tid=raw_parts[1];parts=[raw_parts[0],d,tid,raw_parts[2]]
        else:continue
        C.require(run is not None and section==d,"trace in wrong/missing stdout section")
        C.require(tid in expected[d] and tid not in actual[d],"unknown/duplicate actual class witness "+tid)
        observed=C.load_json(parts[3]);C.require(C.canon(observed)==C.canon(expected[d][tid]),"wrong actual class observation "+tid)
        actual[d][tid]={"line":number,"raw_line_sha256":C.sha(line.encode()),"observed_sha256":C.sha(C.canon(observed).encode())};group_actual.add(d)
    C.require(run is None,"unfinished libtest output")
    C.require(set(seen_tests)==set(seen_sections)==groups==DOMAINS,"missing required class domain observer")
    for d in DOMAINS:C.require(set(actual[d])==set(expected[d]),"missing class witnesses for "+d)
    return actual


def call(argv,cwd,timeout=60):
    return subprocess.run(argv,cwd=cwd,check=True,stdout=subprocess.PIPE,timeout=timeout).stdout


def safe_tracked(root,rel):
    path=root/rel
    C.require(not Path(rel).is_absolute() and ".." not in Path(rel).parts and path.resolve(strict=True)==path and path.is_file(),"unsafe independent source path")
    tracked=call(["git","ls-files","--error-unmatch","--",rel],root).decode().splitlines();C.require(tracked==[rel],"untracked input: "+rel)
    return path


def source_hashes(root):
    required={REGISTRY,OUTBOUND_GENERATOR,OUTBOUND_FIXTURE,DRAFTER_FIXTURE,TERMINAL_FIXTURE,*[PLAN_DIR+"/"+p for p in ("class-plan.json","class_oracle.py","check_class_coverage.py","check_class_mutation_links.py","split_outbound_witnesses.py","wrap_drafter_public.py","drafter-oracle-inputs.sha256","dpu-regeneration/model.py","dpu-regeneration/public.py","check_composed_class_ci.py")]}
    required.update({p for pair in CORE_EXTRA.values() for p in pair})
    required.update({"verification/cleanroom/verify_scheduler_accounting_trace.py","verification/cleanroom/verify_outbox_lifecycle_trace.py"});required.update(P.HASHES);required.add(PLAN_DIR+"/controlled_preview_gate.py");required.add(PLAN_DIR+"/class_source_provenance.py")
    file=safe_tracked(root,PLAN_DIR+"/SOURCE-SHA256SUMS");seen={}
    for line in file.read_text().splitlines():
        digest,sep,rel=line.partition("  ");C.require(sep and C.HASH.fullmatch(digest) and rel in required and rel not in seen,"unknown/duplicate source input hash")
        p=safe_tracked(root,rel);C.require(C.sha(p.read_bytes())==digest,"reviewed source digest drift: "+rel);seen[rel]=digest
    C.require(set(seen)==required,"missing exact independent source input hash")
    return seen,C.sha(file.read_bytes())


def regenerate(root,work):
    base=root/PLAN_DIR;plan=C.load_json((base/"class-plan.json").read_text());C.plan_validate(plan,(root/REGISTRY).read_bytes())
    C.require({d for d,x in plan["domains"].items() if x["observer"]["state"]=="implemented"}==DOMAINS,"implemented domain inventory mismatch")
    # Terminal cleanup now has its own actual bounded adapter in the same
    # independent_* test step. Reuse that execution, not another Cargo build.
    terminal=call([sys.executable,"-B",str(base/"class_oracle.py")],work)
    C.require(terminal==(root/TERMINAL_FIXTURE).read_bytes(),"runtime terminal cleanup fixture differs from independent generator")
    outbound=work/"outbound.jsonl";call([sys.executable,"-B",str(root/OUTBOUND_GENERATOR),"--out",str(outbound)],work)
    C.require(outbound.read_bytes()==(root/OUTBOUND_FIXTURE).read_bytes(),"runtime outbound fixture differs from independent generator")
    call([sys.executable,"-B",str(base/"split_outbound_witnesses.py"),"--input",str(outbound),"--output-dir",str(work)],work)
    for file in ("model.py","public.py"):(work/file).write_bytes((base/"dpu-regeneration"/file).read_bytes())
    call([sys.executable,"-B",str(work/"public.py")],work)
    native=work/"public-traces.jsonl"
    C.require(native.read_bytes()==(root/DRAFTER_FIXTURE).read_bytes(),"runtime Drafter fixture differs from independent generator")
    wrapped=call([sys.executable,"-B",str(base/"wrap_drafter_public.py"),"--input",str(native)],work)
    source_list=(base/"drafter-oracle-inputs.sha256").read_bytes();required={"dpu-regeneration/model.py","dpu-regeneration/public.py","wrap_drafter_public.py"};seen=set()
    for line in source_list.decode().splitlines():
        digest,_,rel=line.partition("  ");C.require(rel in required and rel not in seen and C.sha((base/rel).read_bytes())==digest,"Drafter source manifest mismatch");seen.add(rel)
    C.require(seen==required,"missing Drafter generator input")
    witnesses={}
    for d,w,o in [("drafter",wrapped,source_list),("terminal_cleanup_stage",terminal,(base/"class_oracle.py").read_bytes()),*((d,(work/(d+".witnesses.jsonl")).read_bytes(),(root/OUTBOUND_GENERATOR).read_bytes()) for d in ("scheduler","outbox"))]:
        ws,e,a,pairs=C.verify_model(d,plan["domains"][d],w,o,w);witnesses[d]=ws
        print(f"INDEPENDENT CLASS MODEL {d}: {len(ws)} replay inputs, {e} edges, {a} adjacent cuts, {pairs} feasible pairs ({plan['domains'][d]['transition_mode']})")
    for d,(generator,fixture) in CORE_EXTRA.items():
        regenerated=work/(d+".jsonl")
        call([sys.executable,"-B",str(root/generator),"--out",str(regenerated)],work)
        raw=regenerated.read_bytes();C.require(raw==(root/fixture).read_bytes(),"runtime core fixture differs from independent generator: "+d)
        ws=C.rows(raw);edges,adjacent=C.cover(ws,"state_path")
        wrapped=[{**w,"transitions":[["cut",x[1],"observation"] for x in w["transitions"]]} for w in ws]
        payload="".join(C.canon(w)+"\n" for w in wrapped).encode()
        witnesses[d],_,_,_=C.verify_model(d,plan["domains"][d],payload,(root/generator).read_bytes(),payload)
        print(f"INDEPENDENT CLASS MODEL {d}: {len(ws)} replay inputs, {len(edges)} full model edges, {len(adjacent)} full adjacent cuts")
    frozen,diagnostics,pending,admissions=P.load(root)
    rows=[P.unique_json(l) for l in (root/P.FIXTURE).read_bytes().splitlines()]
    wrapped=[{"id":r["trace_id"],"domain":P.DOMAIN,"inputs":{"caps":r["caps"],"config":r["config"],"steps":[{"cut":s["cut"],"actions":s["actions"]} for s in r["steps"]]},"transitions":[["cut",s["cut"],"projected" if s["expected"] else "unprojected"] for s in r["steps"]],"expected":frozen[r["trace_id"]]} for r in rows]
    payload="".join(C.canon(w)+"\n" for w in wrapped).encode()
    # The independent fixture is frozen/reviewed, not regenerated from a product or runtime.
    # Wrapper identity is checked; this is NOT a full original graph regeneration.
    witnesses[P.DOMAIN],_,_,_=C.verify_model(P.DOMAIN,plan["domains"][P.DOMAIN],payload,(root/P.PLAN).read_bytes(),payload)
    print(f"FROZEN INDEPENDENT PUBLIC MODEL {P.DOMAIN}: {len(frozen)} replay inputs, {len(pending['original_recovery'])} pending recovery suffixes, {len(pending['later_admission'])} pending late-admission boundary")
    return plan,witnesses


def self_test():
    plan={"domains":{d:{"observer":{"test":"check_"+d}} for d in DOMAINS}};ws={d:[{"id":d+"-1","expected":[["decision",False]]}] for d in DOMAINS}
    marker=lambda d:({"scheduler_accounting":"OUTBOUND_ACCOUNTING_TRACE_RAW","outbox_lifecycle":"OUTBOX_LIFECYCLE_TRACE_RAW"}.get(d,C.MARKER+"\t"+d))+"\t"+d+"-1\t"+C.canon(ws[d][0]["expected"])
    # One successful core group (two tests), one separate facade group.
    core=["running 2 tests","test check_scheduler ... ok","test check_outbox ... ok","successes:","---- check_scheduler stdout ----",marker("scheduler"),"---- check_outbox stdout ----",marker("outbox"),"successes:","test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 1 filtered out; finished in 0.01s"]
    facade=["running 1 test","test check_drafter ... ok","successes:","---- check_drafter stdout ----",marker("drafter"),"successes:","test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 5 filtered out; finished in 0.02s"]
    terminal=["running 1 test","test check_terminal_cleanup_stage ... ok","successes:","---- check_terminal_cleanup_stage stdout ----",marker("terminal_cleanup_stage"),"successes:","test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 4 filtered out; finished in 0.02s"]
    extra=[]
    for d in sorted(DOMAINS-{"scheduler","outbox","drafter","terminal_cleanup_stage"}):
        extra += ["running 1 test","test check_"+d+" ... ok","successes:","---- check_"+d+" stdout ----",marker(d),"successes:","test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 1 filtered out; finished in 0.01s"]
    text="\n".join(core+facade+terminal+extra)+"\n"
    def run(x):return combined(plan,ws,x.encode())
    assert sum(map(len,run(text).values()))==len(DOMAINS)
    negatives={"missing domain": "\n".join(core)+"\n","missing trace":text.replace(marker("scheduler")+"\n",""),"duplicate marker":text.replace(marker("outbox"),marker("outbox")+"\n"+marker("outbox")),"wrong domain section":text.replace("---- check_scheduler stdout ----","---- another stdout ----"),"unknown marker":text.replace(marker("drafter"),marker("drafter").replace("drafter-1","unknown")),"duplicate observer":text.replace("test check_scheduler ... ok","test check_scheduler ... ok\ntest check_scheduler ... ok"),"skipped observer":text.replace("test check_drafter ... ok","test check_drafter ... ignored"),"wrong test group":text.replace("---- check_drafter stdout ----","---- check_scheduler stdout ----"),"incorrect actual no-effect":text.replace('["decision",false]','["decision",true]',1),"failed group":text.replace("2 passed; 0 failed","1 passed; 1 failed"),"unclosed group":text.rsplit("test result:",1)[0],"extra marker after group":text+marker("outbox")+"\n","duplicate stdout header":text.replace("---- check_outbox stdout ----","---- check_outbox stdout ----\n---- check_outbox stdout ----"),"missing named success":text.replace("test check_outbox ... ok\n",""),"glued marker":text.replace(marker("scheduler"),"noise "+marker("scheduler"))}
    for name,x in negatives.items():
        try:run(x)
        except C.Invalid: print("REJECTED SYNTHETIC COMBINED:",name)
        else:raise AssertionError("accepted synthetic negative: "+name)
    print("PASS SYNTHETIC COMBINED STRUCTURE:",len(negatives),"negative controls; no product observations")


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--self-test",action="store_true");p.add_argument("--root",type=Path);p.add_argument("--report",type=Path);p.add_argument("--evidence-dir",type=Path);p.add_argument("--ci",action="store_true");p.add_argument("--capture-before",type=Path);p.add_argument("--before-source",type=Path);a=p.parse_args()
    if a.self_test:
        C.require(not any((a.root,a.report,a.evidence_dir,a.ci,a.capture_before,a.before_source)),"synthetic tests cannot use real evidence");self_test();S.self_test();return
    C.require(a.root,"explicit source path required");root=a.root.resolve(strict=True)
    if a.ci:C.require(os.environ.get("GITHUB_ACTIONS")=="true","CI mode outside GitHub Actions")
    if a.capture_before:
        C.require(a.ci and not any((a.report,a.evidence_dir,a.before_source)),"pre-test capture is a separate exact CI action")
        out=a.capture_before.resolve()
        C.require(not out.is_relative_to(root) and not out.exists(),"pre-test capture must be new and outside checkout")
        # Validate frozen independent inputs separately from actual source bytes.
        source_hashes(root)
        pre=S.capture(root,exact=True)
        C.require(pre["head_reference_sha"]==os.environ["GITHUB_SHA"],"pre-test checkout differs from CI event SHA")
        with out.open("x") as f:json.dump(pre,f,indent=2,sort_keys=True);f.write("\n")
        print("CAPTURED EXACT TRACKED SOURCE BEFORE CLASS TEST:",len(pre["tracked_files"]),"files")
        return
    C.require(a.report and a.evidence_dir,"explicit report/evidence paths required")
    evidence=a.evidence_dir.resolve();C.require(not evidence.is_relative_to(root) and not evidence.exists(),"evidence dir must be new and outside checkout")
    C.require(bool(a.before_source)==a.ci,"exact CI requires the pre-test source capture; local logs are diagnostic only")
    pre_bytes=None
    if a.ci:
        before=a.before_source.resolve(strict=True)
        C.require(not before.is_relative_to(root) and before.is_file(),"pre-test capture must be a file outside checkout")
        pre_bytes=before.read_bytes();pre=C.load_json(pre_bytes)
    hashes,hash_manifest=source_hashes(root)
    source_at_check=S.capture(root,exact=a.ci)
    if a.ci:
        S.require_pre_capture(pre,source_at_check)
        C.require(source_at_check["head_reference_sha"]==os.environ["GITHUB_SHA"],"ordinary CI checkout differs from event SHA")
    raw=a.report.read_bytes();evidence.mkdir(mode=0o700)
    with tempfile.TemporaryDirectory(prefix="independent-class-models-",dir=evidence) as temp:
        plan,ws=regenerate(root,Path(temp));actual=combined(plan,ws,raw)
        controlled=P.verify_section(root,raw)
    after=source_hashes(root);C.require(after==(hashes,hash_manifest),"independent source changed during check")
    source_after=S.capture(root,exact=a.ci)
    C.require(source_after==source_at_check,"tracked source changed during check")
    if a.ci:S.require_pre_capture(pre,source_after)
    snap=(json.dumps(source_after,indent=2,sort_keys=True)+"\n").encode()
    snapshot_name="source.after.json" if a.ci else "source.local-at-check.json"
    provenance={"schema":2,"scope":"ordinary-ci-self-observation" if a.ci else "local-diagnostic-unbound-to-runtime-source","head_reference_sha":source_after["head_reference_sha"],"head_reference_tree":source_after["head_reference_tree"],"independent_source_sha256":hashes,"independent_input_manifest_sha256":hash_manifest,"source_capture_scope":source_after["scope"],"tracked_source_capture":{"path":snapshot_name,"sha256":C.sha(snap),"tracked_file_count":len(source_after["tracked_files"])},"actual_observer_support_files":source_after["actual_observer_support_files"],"raw_log_sha256":C.sha(raw),"class_observations":actual,"controlled_preview_boundary":controlled,"pending_classes":[c["cell"] for c in plan["classes"]],"note":"Class trace equality and tracked source capture only; no authenticated CI receipt, Rust binary build binding, continuous source immutability, or semantic admission."}
    if a.ci:
        provenance["checkout_sha"]=source_after["head_reference_sha"];provenance["checkout_tree"]=source_after["head_reference_tree"]
        provenance["pre_test_source_capture"]={"path":"source.before.json","sha256":C.sha(pre_bytes)}
        event=C.load_json(Path(os.environ["GITHUB_EVENT_PATH"]).read_text());pr=event.get("pull_request") or {};provenance["ci"]={"repository":os.environ["GITHUB_REPOSITORY"],"run_id":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],"job":os.environ["GITHUB_JOB"],"workflow":os.environ["GITHUB_WORKFLOW"],"workflow_ref":os.environ["GITHUB_WORKFLOW_REF"],"workflow_sha":os.environ["GITHUB_WORKFLOW_SHA"],"event":os.environ["GITHUB_EVENT_NAME"],"event_sha":os.environ["GITHUB_SHA"],"pr_head_sha":(pr.get("head") or {}).get("sha"),"pr_base_sha":(pr.get("base") or {}).get("sha"),"pr_number":(pr.get("number")),"lane":os.environ["CLASS_TEST_LANE"],"step":"Model-generated asynchronous trace inventory"}
        with (evidence/"source.before.json").open("xb") as f:f.write(pre_bytes)
    with (evidence/snapshot_name).open("xb") as f:f.write(snap)
    with (evidence/"runtime.raw.log").open("xb") as f:f.write(raw)
    with (evidence/"class-observation.json").open("x") as f:json.dump(provenance,f,indent=2,sort_keys=True);f.write("\n")
    qualification="exact tracked source before/after CI test" if a.ci else "LOCAL DIAGNOSTIC ONLY: source captured at check time, not bound to prior log"
    print("PASS CLASS RUNTIME OBSERVATION EQUALITY:",sum(map(len,actual.values())),"actual traces, seven domains;",qualification,"; all 27 registry cells still require separate admission. Official CI authentication/functional mutations not inferred.")

if __name__=="__main__":
    try:main()
    except (C.Invalid,ValueError,TypeError,KeyError,OSError,subprocess.SubprocessError) as exc:raise SystemExit("BLOCKED CLASS CI: "+str(exc))
