#!/usr/bin/env python3
"""Proposed read-only authenticated semantic mutation receipt finalizer.

Only canonical GitHub GETs through ordinary gh auth; no credentials inspected.
Verifies completed exact run/job/step/artifact and workflow bytes, then invokes
the separately reviewed structural V3 verifier. No semantic cell admission.
--self-test is synthetic metadata/zip coverage only, with no network.
"""
from __future__ import annotations
import argparse, base64, copy, hashlib, io, json, os, re, stat, subprocess
import sys, tempfile, zipfile, shutil
from pathlib import Path, PurePosixPath

REPO="Telorite/telorite"
REPO_ID=1314387664
WORKFLOW=".github/workflows/semantic-functional-mutations.yml"
JOB="semantic-functional-mutations"
MANIFEST="verification/cleanroom/semantic-functional-mutations.json"
VERIFIER="scripts/check_semantic_mutation_receipts.py"
STEP="Run reviewed semantic functional mutation cases"
STEPS=("Bind exact reviewed source","Verify synthetic receipt and producer controls",
       "Prepare reviewed toolchains and locked dependencies",
       "Bind current public GitHub run and job",STEP,
       "Upload completed structural mutation receipts")
INCOMPLETE="Upload incomplete diagnostics (never admission)"
HEX40=re.compile(r"[a-f0-9]{40}\Z")
HEX64=re.compile(r"[a-f0-9]{64}\Z")
SHA256_META=re.compile(r"sha256:[a-f0-9]{64}\Z")
MAX_ARCHIVE=512*2**20
MAX_UNPACKED=2*2**30
MAX_FILE=256*2**20
MAX_ENTRIES=20000

class Blocked(ValueError): pass
def req(ok,why):
    if not ok: raise Blocked(why)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def file_sha(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda:f.read(1024*1024),b""):h.update(chunk)
    return h.hexdigest()
def valid(x,r):return type(x) is str and r.fullmatch(x) is not None
def pos(x):return type(x) is int and x>0
def fields(x,keys,label):
    req(type(x) is dict and set(x)==set(keys.split()),label+": unexpected fields")
def canonical(x):
    return type(x) is dict and x.get("id")==REPO_ID and x.get("full_name")==REPO
def strict_json(raw):
    def pairs(xs):
        result={}
        for k,v in xs:
            req(k not in result,"duplicate JSON key: "+k);result[k]=v
        return result
    def constants(x):raise Blocked("nonfinite JSON value: "+x)
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=constants)

def command(*args,cwd=None,timeout=60,env=None):
    try:
        return subprocess.check_output(args,cwd=cwd,timeout=timeout,stderr=subprocess.PIPE,env=env)
    except (OSError,subprocess.SubprocessError) as e:
        # Never output raw gh auth/header/stderr material.
        raise Blocked(str(args[0])+" read/check failed") from e

def local_git(root,*args):
    return command("git","-C",str(root),*args)
def checkout(root,candidate):
    req(local_git(root,"rev-parse","--show-toplevel").decode().strip()==str(root),"not canonical checkout root")
    req(local_git(root,"rev-parse","HEAD").decode().strip()==candidate,"checkout not exact candidate")
    req(not local_git(root,"status","--porcelain","--untracked-files=all"),"checkout not clean")
    return local_git(root,"rev-parse",candidate+"^{tree}").decode().strip()

def tracked(root,candidate,path):
    obj=candidate+":"+path
    req(local_git(root,"cat-file","-t",obj).strip()==b"blob","missing tracked blob "+path)
    oid=local_git(root,"rev-parse",obj).decode().strip()
    raw=local_git(root,"show",obj)
    file=root/path
    req(file.is_file() and file.resolve(strict=True)==file and file.read_bytes()==raw,"tracked bytes differ: "+path)
    return oid,raw

def api(suffix=""):
    endpoint=f"repos/{REPO}"+("/"+suffix if suffix else "")
    return strict_json(command("gh","api","--hostname","github.com","--method","GET",endpoint))

def check_run(r,candidate,run_id,attempt=None):
    req(r["id"]==run_id and canonical(r["repository"]) and canonical(r["head_repository"]),"wrong canonical repo/run")
    req(r["head_sha"]==candidate and r["event"] in ("pull_request","workflow_dispatch"),"wrong event/head SHA")
    req(r["path"].split("@",1)[0]==WORKFLOW and pos(r["workflow_id"]),"wrong workflow")
    req(pos(r["run_attempt"]) and (attempt is None or r["run_attempt"]==attempt),"current run attempt changed")
    req(r["status"]=="completed" and r["conclusion"]=="success","run not completed successfully")
    return r["run_attempt"]

def check_job(data,candidate,run_id,attempt):
    jobs=data["jobs"]
    req(data["total_count"]==1 and type(jobs) is list and len(jobs)==1,"wrong job inventory")
    j=jobs[0]
    req(j["name"]==JOB and pos(j["id"]) and j["run_id"]==run_id and j["run_attempt"]==attempt and j["head_sha"]==candidate,"wrong exact job/head/attempt")
    req(j["status"]=="completed" and j["conclusion"]=="success","job not completed successfully")
    req(j["labels"]==["ubuntu-26.04"],"unexpected hosted runner")
    for step in STEPS:
        req([(x["status"],x["conclusion"]) for x in j["steps"] if x["name"]==step]==[("completed","success")],"required step did not complete successfully: "+step)
    req([(x["status"],x["conclusion"]) for x in j["steps"] if x["name"]==INCOMPLETE]==[("completed","skipped")],"incomplete diagnostic step was not skipped")
    return j["id"]

def artifact_name(candidate,attempt):
    return f"semantic-functional-mutations-{candidate}-{attempt}"

def check_artifact(a,candidate,run_id,attempt,head_branch,artifact_id=None):
    req(pos(a["id"]) and (artifact_id is None or a["id"]==artifact_id),"wrong artifact ID")
    req(a["name"]==artifact_name(candidate,attempt) and a["expired"] is False,"wrong/expired artifact name")
    req(pos(a["size_in_bytes"]) and a["size_in_bytes"]<=MAX_ARCHIVE,"artifact outside compressed size budget")
    req(valid(a.get("digest"),SHA256_META),"missing or invalid official artifact SHA256 digest")
    r=a["workflow_run"]
    req(r["id"]==run_id and r["repository_id"]==REPO_ID and r["head_repository_id"]==REPO_ID and r["head_sha"]==candidate and r["head_branch"]==head_branch,"wrong artifact canonical run/head")
    return a["id"],a["digest"].removeprefix("sha256:"),a["size_in_bytes"]

def select_artifact(data,candidate,run_id,attempt,head_branch,artifact_id=None):
    matches=[a for a in data["artifacts"] if a["name"]==artifact_name(candidate,attempt)]
    req(data["total_count"]==1 and len(data["artifacts"])==1 and len(matches)==1,"missing/duplicate/ambiguous completed artifact")
    return check_artifact(matches[0],candidate,run_id,attempt,head_branch,artifact_id)

def get_commit(sha_value):
    req(valid(sha_value,HEX40),"invalid Git commit identifier")
    c=api("git/commits/"+sha_value)
    req(c["sha"]==sha_value and valid(c["tree"]["sha"],HEX40),"wrong Git commit/tree identity")
    return c

def official_blob(commit,path):
    # Walk nonrecursive immutable trees; reject truncation or duplicate names.
    current=get_commit(commit)["tree"]["sha"]
    parts=PurePosixPath(path).parts
    for i,part in enumerate(parts):
        tree=api("git/trees/"+current)
        req(tree["sha"]==current and tree["truncated"] is False,"wrong/truncated Git tree")
        found=[x for x in tree["tree"] if x["path"]==part]
        req(len(found)==1 and valid(found[0]["sha"],HEX40),"missing/ambiguous Git path "+part)
        found=found[0];current=found["sha"]
        if i<len(parts)-1:req(found["type"]=="tree","non-tree workflow parent")
        else:req(found["type"]=="blob" and found["mode"] in ("100644","100755"),"workflow is not regular tracked blob")
    b=api("git/blobs/"+current)
    req(b["sha"]==current and b["encoding"]=="base64" and type(b["content"]) is str,"wrong Git blob identity")
    # GitHub base64 content includes wrapping LF. Reject any other whitespace.
    raw=base64.b64decode(b["content"].replace("\n",""),validate=True)
    req(type(b["size"]) is int and b["size"]==len(raw),"Git blob size mismatch")
    git_sha=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\x00"+raw).hexdigest()
    req(git_sha==current,"Git blob byte digest mismatch")
    return current,raw

def check_source_binding(s,r,candidate,run_id,attempt):
    fields(s,"schema repository repository_id event event_ref event_sha candidate_sha checked_out_sha pr workflow_path workflow_ref workflow_sha head_workflow_blob executed_workflow_blob workflow_sha256 run_id attempt","source binding")
    req(type(s["schema"]) is int and s["schema"]==1 and s["repository"]==REPO and s["repository_id"]==REPO_ID,"invalid source binding schema/repo")
    req(s["candidate_sha"]==candidate==s["checked_out_sha"] and s["run_id"]==run_id and s["attempt"]==attempt and s["event"]==r["event"],"stale source binding")
    req(s["workflow_path"]==WORKFLOW and s["workflow_ref"]==REPO+"/"+WORKFLOW+"@"+s["event_ref"] and valid(s["workflow_sha"],HEX40) and valid(s["event_sha"],HEX40),"invalid workflow/event source binding")
    req(valid(s["head_workflow_blob"],HEX40) and s["head_workflow_blob"]==s["executed_workflow_blob"] and valid(s["workflow_sha256"],HEX64),"workflow blob identity mismatch")
    if s["event"]=="pull_request":
        p=s["pr"];fields(p,"number head_ref head_sha base_ref base_sha","PR binding")
        req(pos(p["number"]) and p["head_sha"]==candidate and valid(p["base_sha"],HEX40) and p["base_ref"] in ("master","next") and p["head_ref"]==r["head_branch"],"wrong PR head/base binding")
        req(s["event_ref"]==f"refs/pull/{p['number']}/merge","wrong PR merge ref")
        matches=[x for x in r["pull_requests"] if x.get("number")==p["number"]]
        req(len(matches)==1,"missing/ambiguous API PR")
        x=matches[0]
        req(x["head"]["sha"]==candidate and x["head"]["ref"]==p["head_ref"] and x["head"]["repo"]["id"]==REPO_ID and
            x["base"]["sha"]==p["base_sha"] and x["base"]["ref"]==p["base_ref"] and x["base"]["repo"]["id"]==REPO_ID,"API PR identity differs")
    elif s["event"]=="workflow_dispatch":
        req(s["pr"] is None and s["event_sha"]==candidate and s["event_ref"]=="refs/heads/"+r["head_branch"],"wrong dispatch source")
    else:raise Blocked("unsupported source event")

def check_job_binding(b,s,r,job_id):
    fields(b,"schema repository repository_id event candidate_sha run_id attempt workflow_id workflow_path run_head_sha job_id job_name job_head_sha observed_run_status observed_job_status pr","job binding")
    req(type(b["schema"]) is int and b["schema"]==1 and b["repository"]==REPO and b["repository_id"]==REPO_ID,"invalid job binding schema/repo")
    req(b["event"]==s["event"] and b["pr"]==s["pr"] and b["candidate_sha"]==s["candidate_sha"]==b["job_head_sha"]==b["run_head_sha"],"job/head binding differs")
    req(b["run_id"]==r["id"] and b["attempt"]==r["run_attempt"] and b["workflow_id"]==r["workflow_id"] and b["workflow_path"]==WORKFLOW and b["job_id"]==job_id and b["job_name"]==JOB,"job/attempt/workflow binding differs")
    req(b["observed_run_status"]==b["observed_job_status"]=="in_progress","producer did not bind its current running attempt")

def check_workflow_blobs(s,local,head,executed):
    local_oid,raw=local
    req(local_oid==s["head_workflow_blob"]==s["executed_workflow_blob"]==head[0]==executed[0],"workflow blob IDs differ")
    req(raw==head[1]==executed[1] and sha(raw)==s["workflow_sha256"],"workflow bytes differ")

def check_event_merge(s,commit):
    if s["event"]=="pull_request":
        # Explicit checkout is HEAD, not this event SHA. Verify synthetic
        # event merge parents only; do not treat its tree as reviewed source.
        req(commit["sha"]==s["event_sha"] and [p["sha"] for p in commit["parents"]]==[s["pr"]["base_sha"],s["candidate_sha"]],"event merge parents do not bind reviewed HEAD/base")

def download_zip(artifact_id,expected_hash,expected_size,dest):
    with dest.open("xb") as f:
        try:
            subprocess.run(["gh","api","--hostname","github.com","--method","GET",
                            f"repos/{REPO}/actions/artifacts/{artifact_id}/zip"],
                           stdout=f,stderr=subprocess.PIPE,timeout=180,check=True)
        except (OSError,subprocess.SubprocessError) as e:
            raise Blocked("official artifact download failed") from e
    verify_zip_hash(dest,expected_hash,expected_size)

def verify_zip_hash(path,expected_hash,expected_size):
    req(valid(expected_hash,HEX64),"missing expected official digest")
    req(pos(expected_size) and expected_size<=MAX_ARCHIVE and path.stat().st_size==expected_size,"artifact archive size mismatch")
    req(file_sha(path)==expected_hash,"artifact SHA256 mismatch")

def safe_zip(archive,dest):
    dest.mkdir(mode=0o700)
    try:
        with zipfile.ZipFile(archive) as z:
            infos=z.infolist()
            req(0<len(infos)<=MAX_ENTRIES,"archive entry budget")
            names={};total=0
            for i in infos:
                original=i.orig_filename;name=i.filename
                req(original==name and "\x00" not in name and "\\" not in name,"unsafe ZIP filename")
                directory=i.is_dir();clean=name[:-1] if directory else name
                p=PurePosixPath(clean)
                req(re.fullmatch(r"[A-Za-z0-9_.\-/]+",clean) is not None and
                    not p.is_absolute() and ".." not in p.parts and str(p)==clean and clean not in (".",""),"ZIP traversal/noncanonical path")
                folded=clean.casefold()
                req(folded not in names,"duplicate/case-colliding ZIP path")
                names[folded]=(p,directory)
                mode=(i.external_attr>>16)&0o170000
                req(mode in ((0,stat.S_IFDIR) if directory else (0,stat.S_IFREG)),"ZIP symlink or special entry")
                req(not (i.flag_bits&1),"encrypted ZIP entry")
                req(type(i.file_size) is int and 0<=i.file_size<=MAX_FILE and (not directory or i.file_size==0),"ZIP entry size budget")
                total+=i.file_size
                req(total<=MAX_UNPACKED,"ZIP uncompressed size budget")
            # Validate entire namespace before writing any file.
            ancestors={}
            for p,directory in names.values():
                for parent in p.parents:
                    if parent==PurePosixPath("."):break
                    folded_parent=str(parent).casefold()
                    existing=names.get(folded_parent)
                    req(existing is None or (existing[0]==parent and existing[1]),"ZIP file/ancestor collision")
                    req(folded_parent not in ancestors or ancestors[folded_parent]==parent,"ZIP implicit ancestor case collision")
                    ancestors[folded_parent]=parent
            actual=0
            for i in infos:
                p=dest/i.filename.rstrip("/")
                req(p.resolve().is_relative_to(dest.resolve()),"unsafe extracted path")
                if i.is_dir():
                    p.mkdir(parents=True,exist_ok=True)
                    continue
                p.parent.mkdir(parents=True,exist_ok=True)
                count=0
                with z.open(i) as source,p.open("xb") as out:
                    while True:
                        chunk=source.read(1024*1024)
                        if not chunk:break
                        count+=len(chunk);actual+=len(chunk)
                        req(count<=i.file_size and actual<=MAX_UNPACKED,"actual ZIP decompressed size budget")
                        out.write(chunk)
                req(count==i.file_size,"ZIP entry length mismatch")
    except (zipfile.BadZipFile,RuntimeError) as e:raise Blocked("invalid ZIP archive") from e
    req(actual==total,"ZIP total size mismatch")

def finalize(root,candidate,run_id,scratch_parent,expected_artifact_id=None):
    req(valid(candidate,HEX40) and pos(run_id),"expected exact reviewed SHA and numeric run ID")
    root=root.resolve(strict=True);scratch_parent=scratch_parent.resolve(strict=True)
    req(scratch_parent.is_dir() and not scratch_parent.is_relative_to(root),"scratch parent must be outside canonical checkout")
    local_tree=checkout(root,candidate)
    local_wf=tracked(root,candidate,WORKFLOW)
    _,manifest=tracked(root,candidate,MANIFEST)
    tracked(root,candidate,VERIFIER)
    req(canonical(api()),"canonical GitHub repository changed")
    req(get_commit(candidate)["tree"]["sha"]==local_tree,"local reviewed tree differs from official candidate")
    r=api(f"actions/runs/{run_id}")
    attempt=check_run(r,candidate,run_id)
    jobs_path=f"actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100"
    job_id=check_job(api(jobs_path),candidate,run_id,attempt)
    name=artifact_name(candidate,attempt)
    artifacts_path=f"actions/runs/{run_id}/artifacts?name={name}&per_page=100"
    expected=select_artifact(api(artifacts_path),candidate,run_id,attempt,r["head_branch"],expected_artifact_id)
    aid,archive_hash,archive_size=expected
    artifact_path=f"actions/artifacts/{aid}"
    req(check_artifact(api(artifact_path),candidate,run_id,attempt,r["head_branch"],aid)==expected,"artifact metadata changed")
    req(shutil.disk_usage(scratch_parent).free>=archive_size+MAX_UNPACKED+2**30,"insufficient disk space for bounded artifact extraction")
    with tempfile.TemporaryDirectory(prefix="verified-semantic-mutation-",dir=scratch_parent) as tmp:
        base=Path(tmp);archive=base/"artifact.zip";dest=base/"extracted"
        download_zip(aid,archive_hash,archive_size,archive)
        safe_zip(archive,dest)
        for n in ("source-binding.json","job-binding.json","manifest.json","bundle.json"):
            req((dest/n).is_file(),"required artifact root file missing: "+n)
        req(not (dest/"diagnostic-incomplete.json").exists(),"incomplete diagnostics cannot qualify")
        req((dest/"manifest.json").read_bytes()==manifest,"downloaded manifest differs from exact reviewed bytes")
        s=strict_json((dest/"source-binding.json").read_bytes())
        b=strict_json((dest/"job-binding.json").read_bytes())
        check_source_binding(s,r,candidate,run_id,attempt)
        check_job_binding(b,s,r,job_id)
        check_workflow_blobs(s,local_wf,official_blob(candidate,WORKFLOW),official_blob(s["workflow_sha"],WORKFLOW))
        if s["event"]=="pull_request":check_event_merge(s,get_commit(s["event_sha"]))
        bundle_hash=file_sha(dest/"bundle.json");manifest_hash=sha(manifest)
        context={"repository":REPO,"workflow":WORKFLOW,"job_name":JOB,"step_name":STEP,
                 "run_id":run_id,"attempt":attempt,"job_id":job_id,"head_sha":candidate,
                 "status":"completed","conclusion":"success","job_status":"completed","job_conclusion":"success",
                 "step_status":"completed","step_conclusion":"success","artifact_id":aid,
                 "artifact_sha256":archive_hash,"bundle_sha256":bundle_hash,"manifest_sha256":manifest_hash}
        context_path=base/"externally-verified-context.json"
        context_path.write_text(json.dumps(context,sort_keys=True,indent=2)+"\n")
        # No shell, no imported artifact code, no mutation execution. The
        # verifier itself is read from the exact clean reviewed checkout.
        checkout(root,candidate)
        tracked(root,candidate,VERIFIER)
        result=command(sys.executable,"-I","-B",str(root/VERIFIER),
                       "--manifest",str(dest/"manifest.json"),"--manifest-sha256",manifest_hash,
                       "--bundle",str(dest/"bundle.json"),"--artifact-root",str(dest),
                       "--candidate-sha",candidate,"--externally-verified-ci-context",str(context_path),
                       "--require-ci",cwd=root,timeout=180)
        # Recheck after verification; a rerun or changed artifact cannot
        # produce an admission-like marker before the final consistency check.
        r2=api(f"actions/runs/{run_id}")
        req(check_run(r2,candidate,run_id,attempt)==attempt and r2["head_branch"]==r["head_branch"] and
            r2["workflow_id"]==r["workflow_id"] and r2["event"]==r["event"],"run changed during check")
        check_source_binding(s,r2,candidate,run_id,attempt)
        req(check_job(api(jobs_path),candidate,run_id,attempt)==job_id,"job changed during check")
        req(select_artifact(api(artifacts_path),candidate,run_id,attempt,r["head_branch"],aid)==expected and
            check_artifact(api(artifact_path),candidate,run_id,attempt,r["head_branch"],aid)==expected,"artifact changed")
        req(checkout(root,candidate)==local_tree,"checkout tree changed")
        print(result.decode("utf-8").strip())
        print("AUTHENTICATED EXACT CI RECEIPTS (STRUCTURE ONLY):",candidate,run_id,attempt,job_id,aid,archive_hash)
        print("No cell qualification, no semantic admission mapping or publication authorization.")

def self_test():
    # Synthetic metadata and ZIP snippets only. No gh/API or live workflow.
    candidate="1"*40;merge="2"*40;base_sha="3"*40;blob="4"*40;run_id=42;attempt=2;job_id=78;aid=99
    repo={"id":REPO_ID,"full_name":REPO}
    pr={"number":972,"head_ref":"review","head_sha":candidate,"base_ref":"master","base_sha":base_sha}
    actual_pr={"number":972,"head":{"sha":candidate,"ref":"review","repo":{"id":REPO_ID}},
               "base":{"sha":base_sha,"ref":"master","repo":{"id":REPO_ID}}}
    run={"id":run_id,"repository":repo,"head_repository":repo,"head_sha":candidate,"event":"pull_request",
         "path":WORKFLOW,"workflow_id":12,"run_attempt":attempt,"status":"completed","conclusion":"success",
         "head_branch":"review","pull_requests":[actual_pr]}
    job={"id":job_id,"name":JOB,"run_id":run_id,"run_attempt":attempt,"head_sha":candidate,"status":"completed",
         "conclusion":"success","labels":["ubuntu-26.04"],"steps":[{"name":step,"status":"completed","conclusion":"success"} for step in STEPS]+[{"name":INCOMPLETE,"status":"completed","conclusion":"skipped"}]}
    jobs={"total_count":1,"jobs":[job]}
    wf=b"synthetic workflow bytes\n"
    source={"schema":1,"repository":REPO,"repository_id":REPO_ID,"event":"pull_request",
            "event_ref":"refs/pull/972/merge","event_sha":merge,"candidate_sha":candidate,"checked_out_sha":candidate,
            "pr":pr,"workflow_path":WORKFLOW,"workflow_ref":REPO+"/"+WORKFLOW+"@refs/pull/972/merge",
            "workflow_sha":merge,"head_workflow_blob":blob,"executed_workflow_blob":blob,"workflow_sha256":sha(wf),
            "run_id":run_id,"attempt":attempt}
    binding={"schema":1,"repository":REPO,"repository_id":REPO_ID,"event":"pull_request","candidate_sha":candidate,
             "run_id":run_id,"attempt":attempt,"workflow_id":12,"workflow_path":WORKFLOW,"run_head_sha":candidate,
             "job_id":job_id,"job_name":JOB,"job_head_sha":candidate,"observed_run_status":"in_progress",
             "observed_job_status":"in_progress","pr":pr}
    assert check_run(run,candidate,run_id)==attempt
    assert check_job(jobs,candidate,run_id,attempt)==job_id
    check_source_binding(source,run,candidate,run_id,attempt);check_job_binding(binding,source,run,job_id)
    check_workflow_blobs(source,(blob,wf),(blob,wf),(blob,wf))
    check_event_merge(source,{"sha":merge,"parents":[{"sha":base_sha},{"sha":candidate}]})
    rejected=[]
    def bad(label,fn):
        try:fn()
        except (Blocked,KeyError,ValueError,TypeError):rejected.append(label);print("REJECTED SYNTHETIC:",label)
        else:raise AssertionError("accepted negative: "+label)
    bad("wrong run ID",lambda:check_run(run|{"id":44},candidate,run_id))
    bad("wrong run head",lambda:check_run(run|{"head_sha":merge},candidate,run_id))
    bad("wrong head repository",lambda:check_run(run|{"head_repository":{"id":1,"full_name":REPO}},candidate,run_id))
    bad("wrong workflow path",lambda:check_run(run|{"path":"other.yml"},candidate,run_id))
    bad("wrong run attempt",lambda:check_run(run|{"run_attempt":3},candidate,run_id,attempt))
    bad("pending run",lambda:check_run(run|{"status":"in_progress","conclusion":None},candidate,run_id))
    bad("wrong job HEAD",lambda:check_job({"total_count":1,"jobs":[job|{"head_sha":merge}]},candidate,run_id,attempt))
    bad("wrong job attempt",lambda:check_job({"total_count":1,"jobs":[job|{"run_attempt":1}]},candidate,run_id,attempt))
    bad("extra job",lambda:check_job({"total_count":2,"jobs":[job,job]},candidate,run_id,attempt))
    bad("missing producer step",lambda:check_job({"total_count":1,"jobs":[job|{"steps":[x for x in job["steps"] if x["name"]!=STEP]}]},candidate,run_id,attempt))
    bad("duplicate step",lambda:check_job({"total_count":1,"jobs":[job|{"steps":job["steps"]+[job["steps"][0]]}]},candidate,run_id,attempt))
    bad("incomplete artifact step ran",lambda:check_job({"total_count":1,"jobs":[job|{"steps":job["steps"][:-1]+[{"name":INCOMPLETE,"status":"completed","conclusion":"success"}]}]},candidate,run_id,attempt))
    bad("source bound merge instead of HEAD",lambda:check_source_binding(source|{"checked_out_sha":merge},run,candidate,run_id,attempt))
    bad("wrong PR ref",lambda:check_source_binding(source|{"event_ref":"refs/pull/973/merge"},run,candidate,run_id,attempt))
    bad("wrong job binding ID",lambda:check_job_binding(binding|{"job_id":77},source,run,job_id))
    bad("wrong executed workflow blob",lambda:check_workflow_blobs(source,(blob,wf),(blob,wf),("5"*40,wf)))
    bad("wrong executed workflow bytes",lambda:check_workflow_blobs(source,(blob,wf),(blob,wf),(blob,b"different")))
    bad("wrong reviewed merge parents",lambda:check_event_merge(source,{"sha":merge,"parents":[{"sha":base_sha},{"sha":"9"*40}]}))
    with tempfile.TemporaryDirectory(prefix="synthetic-artifact-finalizer-") as temp:
        p=Path(temp);archive=p/"good.zip"
        with zipfile.ZipFile(archive,"w") as z:
            z.writestr("source-binding.json",b'{}')
            z.writestr("nested/example.log",b"synthetic only\n")
        digest=file_sha(archive);size=archive.stat().st_size
        a={"id":aid,"name":artifact_name(candidate,attempt),"expired":False,"size_in_bytes":size,
           "digest":"sha256:"+digest,"workflow_run":{"id":run_id,"repository_id":REPO_ID,"head_repository_id":REPO_ID,"head_branch":"review","head_sha":candidate}}
        assert select_artifact({"total_count":1,"artifacts":[a]},candidate,run_id,attempt,"review")== (aid,digest,size)
        verify_zip_hash(archive,digest,size);safe_zip(archive,p/"good")
        assert (p/"good/nested/example.log").read_bytes()==b"synthetic only\n"
        bad("wrong artifact ID",lambda:check_artifact(a,candidate,run_id,attempt,"review",100))
        bad("wrong artifact attempt/name",lambda:check_artifact(a|{"name":artifact_name(candidate,1)},candidate,run_id,attempt,"review"))
        bad("expired artifact",lambda:check_artifact(a|{"expired":True},candidate,run_id,attempt,"review"))
        bad("artifact digest absent",lambda:check_artifact({k:v for k,v in a.items() if k!="digest"},candidate,run_id,attempt,"review"))
        bad("invalid artifact digest scheme",lambda:check_artifact(a|{"digest":"md5:"+digest},candidate,run_id,attempt,"review"))
        bad("wrong archive digest",lambda:verify_zip_hash(archive,"0"*64,size))
        bad("wrong archive size",lambda:verify_zip_hash(archive,digest,size+1))
        bad("duplicate artifact",lambda:select_artifact({"total_count":2,"artifacts":[a,a]},candidate,run_id,attempt,"review"))
        bad("wrong artifact run",lambda:check_artifact(a|{"workflow_run":a["workflow_run"]|{"id":43}},candidate,run_id,attempt,"review"))
        for label,name in [("traversal","../outside.txt"),("absolute","/outside.txt"),("backslash","a\\b.txt"),("noncanonical","a//b.txt")]:
            f=p/(label+".zip")
            with zipfile.ZipFile(f,"w") as z:z.writestr(name,b"toy")
            bad(label,lambda f=f,label=label:safe_zip(f,p/label))
        f=p/"symlink.zip";info=zipfile.ZipInfo("link");info.create_system=3;info.external_attr=(stat.S_IFLNK|0o777)<<16
        with zipfile.ZipFile(f,"w") as z:z.writestr(info,"../outside.txt")
        bad("ZIP symlink",lambda:safe_zip(f,p/"symlink"))
        f=p/"duplicate.zip"
        with zipfile.ZipFile(f,"w") as z:z.writestr("same",b"x");z.writestr("Same",b"y")
        bad("ZIP case duplicate",lambda:safe_zip(f,p/"duplicate"))
        f=p/"collision.zip"
        with zipfile.ZipFile(f,"w") as z:z.writestr("a",b"x");z.writestr("a/b",b"y")
        bad("ZIP ancestor file collision",lambda:safe_zip(f,p/"collision"))
        f=p/"implicit.zip"
        with zipfile.ZipFile(f,"w") as z:z.writestr("a/x",b"x");z.writestr("A/y",b"y")
        bad("ZIP implicit ancestor case collision",lambda:safe_zip(f,p/"implicit"))
        assert not (p/"outside.txt").exists()
    print("PASS SYNTHETIC FINALIZER STRUCTURE:",len(rejected),"negative checks; no API/authenticated run or semantic evidence")

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test",action="store_true")
    parser.add_argument("--repo-root",type=Path)
    parser.add_argument("--candidate-sha")
    parser.add_argument("--run-id",type=int)
    parser.add_argument("--artifact-id",type=int)
    parser.add_argument("--scratch-parent",type=Path)
    a=parser.parse_args()
    if a.self_test:
        req(not any((a.repo_root,a.candidate_sha,a.run_id,a.artifact_id,a.scratch_parent)),"synthetic test cannot receive real inputs")
        self_test();return 0
    req(a.repo_root is not None and a.scratch_parent is not None and valid(a.candidate_sha,HEX40) and pos(a.run_id) and (a.artifact_id is None or pos(a.artifact_id)),"missing exact finalizer inputs")
    finalize(a.repo_root,a.candidate_sha,a.run_id,a.scratch_parent,a.artifact_id)
    return 0
if __name__=="__main__":
    try:raise SystemExit(main())
    except (Blocked,OSError,UnicodeError,TypeError,KeyError,ValueError,base64.binascii.Error) as e:
        print("BLOCKED FINALIZER:",e,file=sys.stderr)
        raise SystemExit(1)
