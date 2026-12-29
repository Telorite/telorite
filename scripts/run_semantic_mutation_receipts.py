#!/usr/bin/env python3
"""Proposed producer: actual isolated local functional mutation receipts.

Never runs against a live service. Only reviewed tracked Git manifest and benign
patches; all test/build work is in one disposable local checkout/cache.
The --self-test uses a toy Git repo and fake compiler subprocess only.
"""
from __future__ import annotations
import argparse, copy, hashlib, json, os, re, shutil, signal, stat, subprocess
import sys, tempfile, time, uuid, tomllib
from pathlib import Path
import check_semantic_mutation_receipts as V

MANIFEST = "verification/cleanroom/semantic-functional-mutations.json"
PATCH_DIR = "verification/cleanroom/mutation-controls"

def require(ok, why):
    if not ok: raise V.Invalid(why)

def filehash(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda:f.read(1024*1024),b""): h.update(chunk)
    return h.hexdigest()

def artifact(root,p):
    require(p.is_relative_to(root) and p.is_file(),"missing receipt artifact")
    return {"path":p.relative_to(root).as_posix(),"sha256":filehash(p)}

def write_bytes(p,data):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("xb") as f:f.write(data)
    return p

def json_bytes(value):
    return (json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()

def environment(target=None,overrides=None):
    # No dumping/copying arbitrary environment or CI credentials into receipts.
    # Reviewed local toolchain/dependency paths are the only inherited knobs.
    keep=("PATH","HOME","USERPROFILE","SYSTEMROOT","WINDIR","CARGO_HOME","RUSTUP_HOME",
          "TMPDIR","TMP","TEMP","LANG","LC_ALL")
    env={k:os.environ[k] for k in keep if k in os.environ}
    env.update({"LC_ALL":"C","CARGO_NET_OFFLINE":"true","CARGO_BUILD_JOBS":"1",
                "CARGO_INCREMENTAL":"0","CARGO_PROFILE_DEV_DEBUG":"0","CARGO_PROFILE_TEST_DEBUG":"0",
                "CARGO_TERM_COLOR":"never","RUST_TEST_THREADS":"1",
                "RUST_BACKTRACE":"0","GIT_TERMINAL_PROMPT":"0","GIT_CONFIG_NOSYSTEM":"1",
                "GIT_CONFIG_GLOBAL":os.devnull})
    if target is not None:env["CARGO_TARGET_DIR"]=str(target)
    if overrides:env.update(overrides) # internal synthetic fixture only
    return env

def git(cwd,*args,input=None,env=None):
    try:
        p=subprocess.run(["git","-c","core.hooksPath="+os.devnull,"-C",str(cwd),*args],
                         input=input,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                         env=env or environment(),timeout=60,check=False)
    except (OSError,subprocess.TimeoutExpired) as e:
        raise V.Invalid("Git command did not complete") from e
    require(p.returncode==0,"Git command failed: "+args[0])
    return p.stdout

def source_snapshot(repo,env):
    head=git(repo,"rev-parse","HEAD",env=env).decode().strip()
    status=git(repo,"status","--porcelain","--untracked-files=all",env=env).decode().splitlines()
    diff=git(repo,"diff","--binary","--full-index","--no-color","--no-ext-diff","HEAD","--",env=env)
    paths=sorted(git(repo,"diff","--name-only","HEAD","--",env=env).decode().splitlines())
    return {"head_sha":head,"status":status,"diff_sha256":V.sha(diff)},paths,diff

def check_source(repo,env,expected,paths):
    got,actual_paths,diff=source_snapshot(repo,env)
    require(got==expected and actual_paths==paths,"unexpected checkout/status/diff or changed paths")
    return got,diff

def read_git_blob(repo,sha,path,env):
    V.checked_path(path)
    require(git(repo,"cat-file","-t",sha+":"+path,env=env).strip()==b"blob","not a tracked blob")
    return git(repo,"show",sha+":"+path,env=env)

def memory():
    values={}
    for line in Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemAvailable:"):values["available"]=int(line.split()[1])*1024
    for line in Path("/proc/vmstat").read_text().splitlines():
        if line.startswith("pswpout "):values["swapout"]=int(line.split()[1])*os.sysconf("SC_PAGE_SIZE")
    require("available" in values and "swapout" in values,"Linux resource telemetry missing")
    return values

class Guard:
    def __init__(self,roots,min_ram_mib,min_disk_mib,max_swap_mib,total_seconds):
        self.roots=roots;self.min_ram=min_ram_mib*2**20;self.min_disk=min_disk_mib*2**20
        self.max_swap=max_swap_mib*2**20;self.start_swap=memory()["swapout"]
        self.deadline=time.monotonic()+total_seconds
    def reason(self,deadline):
        m=memory()
        if time.monotonic()>min(deadline,self.deadline):return "deadline"
        if m["available"]<self.min_ram:return "memory"
        if m["swapout"]-self.start_swap>self.max_swap:return "swap"
        if any(shutil.disk_usage(r).free<self.min_disk for r in self.roots):return "disk"
        return "normal"

def terminate_group(p):
    if p.poll() is not None:return
    try:os.killpg(p.pid,signal.SIGTERM)
    except ProcessLookupError:return
    try:p.wait(timeout=10)
    except subprocess.TimeoutExpired:
        try:os.killpg(p.pid,signal.SIGKILL)
        except ProcessLookupError:pass
        p.wait()

def run_child(argv,cwd,env,raw,stderr,guard,timeout):
    deadline=time.monotonic()+timeout
    require(guard.reason(deadline)=="normal","resource guard rejects launch")
    with raw.open("xb") as out:
        if stderr is None:
            err=subprocess.STDOUT;err_file=None
        else:
            err_file=stderr.open("xb");err=err_file
        try:
            p=subprocess.Popen(argv,cwd=cwd,env=env,stdout=out,stderr=err,
                               stdin=subprocess.DEVNULL,start_new_session=True)
            reason="normal"
            try:
                while p.poll() is None:
                    reason=guard.reason(deadline)
                    if reason!="normal":
                        terminate_group(p);break
                    try:p.wait(timeout=.5)
                    except subprocess.TimeoutExpired:pass
                rc=p.wait()
                if reason=="normal": reason=guard.reason(deadline)
                # Any retained child in our newly created process group is a
                # failed execution, not a completed observer/compile.
                try: os.killpg(p.pid,0)
                except ProcessLookupError: pass
                else:
                    reason="retained-child"
                    try: os.killpg(p.pid,signal.SIGTERM)
                    except ProcessLookupError: pass
                    time.sleep(.2)
                    try: os.killpg(p.pid,signal.SIGKILL)
                    except ProcessLookupError: pass
            except BaseException:
                terminate_group(p);raise
            return rc,reason
        finally:
            if err_file is not None:err_file.close()

def envelope_from_raw(p,start,raw,end):
    # Preserve genuine child output; only add framing newline if necessary.
    data=raw.read_bytes()
    write_bytes(p,(start+"\n").encode()+data+(b"" if not data or data.endswith(b"\n") else b"\n")+(end+"\n").encode())

def executable_digest(path,target):
    p=Path(path)
    require(p.is_absolute() and p.is_relative_to(target)
            and p.resolve(strict=True)==p and not p.is_symlink(),"executable outside controlled target")
    s=p.lstat()
    require(stat.S_ISREG(s.st_mode) and bool(s.st_mode&0o111) and s.st_uid==os.getuid(),"not owned regular executable")
    before=(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    h=filehash(p);s=p.lstat()
    require(before==(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns),"executable changed while hashing")
    return h,s

def remove_selected(prior,target):
    p=Path(prior["executable"]); h,s=executable_digest(str(p),target)
    require(h==prior["binary_sha256"],"previous executable digest mismatch")
    # Only this exact selected generated file, never dependency/cache trees or
    # a user target. Recheck inode then unlink our own controlled path.
    now=p.lstat()
    require((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==
            (now.st_dev,now.st_ino,now.st_size,now.st_mtime_ns,now.st_ctime_ns),"previous executable changed before unlink")
    p.unlink();require(not os.path.lexists(p),"selected executable still exists")
    return ["PREVIOUS_EXECUTABLE "+h+" "+str(p),"SELECTED_EXECUTABLE_ABSENT "+str(p)]

def identify_artifact(raw,c,target,repo):
    require(raw.stat().st_size<=128*2**20,"Cargo JSON log exceeds bounded parser")
    records=[V.json_raw(x) for x in raw.read_bytes().splitlines() if x.strip()]
    require(records and all(type(x) is dict and type(x.get("reason")) is str for x in records),"invalid Cargo JSON")
    done=[r for r in records if r["reason"]=="build-finished"]
    require(len(done)==1 and done[0].get("success") is True and done[0] is records[-1],"Cargo did not finish")
    selected=[r for r in records if r["reason"]=="compiler-artifact"
              and r.get("target",{}).get("name")==c["target"]
              and r.get("target",{}).get("kind")==[c["kind"]]
              and r.get("profile",{}).get("test") is True
              and r.get("executable")]
    require(len(selected)==1 and selected[0].get("fresh") is False,"no unique newly compiled test executable")
    r=selected[0];pkg=r.get("package_id","")
    require(V.package_id_matches(pkg,c["package"]),"unexpected selected package")
    V.verify_product_artifacts(records,c)
    exe=r["executable"];digest,_=executable_digest(exe,target)
    manifest=Path(r.get("manifest_path",""))
    require(manifest.is_absolute() and manifest.resolve(strict=True)==manifest
            and manifest.is_relative_to(repo) and manifest.name=="Cargo.toml"
            and manifest.is_file(),"compiler artifact manifest not in isolated checkout")
    return exe,digest,manifest.parent

def prior_key(c,target):
    return (str(target),c["package"],c["kind"],c["target"],c["toolchain"],c["default_features"],tuple(c["features"]))

CARGO_CACHE_SIGNATURE = b"Signature: 8a477f597d28d172789f06886806bc55"

def owned_cache_parent(target):
    parent=target.parent
    st=parent.lstat()
    require(parent.resolve(strict=True)==parent and stat.S_ISDIR(st.st_mode)
            and st.st_uid==os.getuid() and stat.S_IMODE(st.st_mode)==0o700,
            "target parent must be an owned private scratch directory")

def require_new_target(target):
    owned_cache_parent(target)
    require(not os.path.lexists(target),"new cache already exists")

def require_cargo_cache(target):
    owned_cache_parent(target)
    require(os.path.lexists(target),"Cargo did not create its target cache")
    st=target.lstat()
    require(target.resolve(strict=True)==target and stat.S_ISDIR(st.st_mode)
            and st.st_uid==os.getuid(),"Cargo target is not an owned ordinary directory")
    tag=target/"CACHEDIR.TAG"
    require(os.path.lexists(tag),"Cargo target missing CACHEDIR.TAG")
    st=tag.lstat()
    require(stat.S_ISREG(st.st_mode) and st.st_uid==os.getuid() and st.st_nlink==1
            and st.st_size<=4096,"Cargo target tag is not an owned ordinary file")
    with tag.open("rb") as f:
        require(f.readline(4097).rstrip(b"\r\n")==CARGO_CACHE_SIGNATURE,
                "Cargo target has invalid CACHEDIR.TAG signature")

def prebuild(case,phase_dir,target,prior,seen,env,guard,source,paths,repo,eid,root,build_timeout):
    before,_=check_source(repo,env,source,paths)
    obs=[];argv=[];rc=0;reason="normal";rawdata=b""
    if not seen:
        # Cargo creates and tags a nonexistent target directory itself.
        # Never tag an existing directory or bypass Cargo cleanup safeguards.
        require_new_target(target)
        method="new-cache";obs=["NEW_TARGET_CACHE "+str(target)]
    else:
        # Reuse ONE isolated cache, but deleting just the test executable
        # can falsely greenlight a stale library. Clean every affected package
        # plus the observer package; dependencies outside this set stay cached.
        require_cargo_cache(target)
        method="package-scoped"
        if prior is not None:
            h,_=executable_digest(prior["executable"],target)
            require(h==prior["binary_sha256"],"previous executable digest mismatch")
            obs.append("PREVIOUS_EXECUTABLE "+h+" "+prior["executable"])
        argv=V.cleanup_argvs(case,str(target))
        for pkg,command in zip(V.cleanup_packages(case),argv):
            check_source(repo,env,source,paths)
            require_cargo_cache(target)
            raw=phase_dir/("prebuild-"+pkg+".raw")
            prc,preason=run_child(command,repo,env,raw,None,guard,build_timeout)
            check_source(repo,env,source,paths)
            require(prc==0 and preason=="normal","package-scoped cleanup failed/interrupted: "+pkg)
            require_cargo_cache(target)
            data=raw.read_bytes();rawdata+=data+(b"\n" if data and not data.endswith(b"\n") else b"")
            obs.append("PACKAGE_SCOPED_CLEAN "+pkg+" "+str(target))
        if prior is not None:
            if os.path.lexists(prior["executable"]):
                # If Cargo did not remove the selected test output, remove
                # only that exact known regular artifact as an extra guard.
                remove_selected(prior,target)
            require(not os.path.lexists(prior["executable"]),"selected executable still exists after cleanup")
            obs.append("SELECTED_EXECUTABLE_ABSENT "+prior["executable"])
    after,_=check_source(repo,env,source,paths)
    eid=eid+".build.prebuild";log=phase_dir/"prebuild.log"
    body=rawdata+("\n".join(obs)+"\n").encode()
    write_bytes(log,("SEMANTIC_PREBUILD "+eid+" START\n").encode()+body+
                ("SEMANTIC_PREBUILD "+eid+" END "+str(rc)+" "+reason+"\n").encode())
    return {"id":eid,"method":method,"argv":argv,
            "previous_executable":prior["executable"] if prior else None,
            "previous_sha256":prior["binary_sha256"] if prior else None,
            "rc":rc,"guard":reason,"source_before":before,"source_after":after,"log":artifact(root,log)}

def run_phase(case,phase,repo,target,phase_dir,root,env,guard,expected,paths,prior,seen,eid,build_timeout,test_timeout):
    phase_dir.mkdir()
    actual,diff=check_source(repo,env,expected,paths)
    diffref=artifact(root,write_bytes(phase_dir/"actual.diff",diff))
    pre=prebuild(case,phase_dir,target,prior,seen,env,guard,expected,paths,repo,eid,root,build_timeout)
    before,_=check_source(repo,env,expected,paths)
    cmd=V.expected_build(case);raw=phase_dir/"build.raw.jsonl";err=phase_dir/"build.stderr"
    rc,reason=run_child(cmd,repo,env,raw,err,guard,build_timeout)
    after,_=check_source(repo,env,expected,paths)
    bid=eid+".build";log=phase_dir/"build.log"
    envelope_from_raw(log,"SEMANTIC_BUILD "+bid+" START",raw,"SEMANTIC_BUILD "+bid+" END "+str(rc)+" "+reason)
    require(rc==0 and reason=="normal","compile failed/interrupted; no viable mutation")
    require_cargo_cache(target)
    exe,digest,package_dir=identify_artifact(raw,case,target,repo)
    build={"id":bid,"argv":cmd,"target_dir":str(target),"executable":exe,"binary_sha256":digest,
           "rc":rc,"guard":reason,"source_before":before,"source_after":after,"prebuild":pre,"log":artifact(root,log)}
    tests=[]
    for o in case["observers"]:
        before,_=check_source(repo,env,expected,paths)
        h,_=executable_digest(exe,target);require(h==digest,"selected executable changed before test")
        argv=[exe,"--exact",o["name"],"--format","pretty","--test-threads=1"]
        tid=eid+"."+o["id"];raw=phase_dir/(o["id"]+".raw")
        rc,reason=run_child(argv,package_dir,env,raw,None,guard,test_timeout)
        after,_=check_source(repo,env,expected,paths)
        endhash,_=executable_digest(exe,target);require(endhash==digest,"selected executable changed during test")
        log=phase_dir/(o["id"]+".log")
        envelope_from_raw(log,"SEMANTIC_RUN "+tid+" START "+digest,raw,
                          "SEMANTIC_RUN "+tid+" END "+str(rc)+" "+reason)
        t={"id":tid,"observer":o["id"],"argv":argv,"binary_sha256":h,"binary_after_sha256":endhash,
           "rc":rc,"guard":reason,"source_before":before,"source_after":after,"log":artifact(root,log)}
        # Validate immediately; don't continue a failed/unknown baseline or
        # classify a wrong mutant failure as caught. Separate phase root avoids
        # consuming the verifier's global uniqueness state in this local check.
        try:
            V.verify_test(t,o,case,build,phase,V.Artifacts(root),tid,expected)
        except V.Invalid as exc:
            raise V.Invalid(f"case {case['id']}, phase {phase}, observer {o['id']}: {exc}") from exc
        tests.append(t)
    return {"phase":phase,"head_sha":actual["head_sha"],"status":actual["status"],"paths":paths,
            "diff":diffref,"build":build,"tests":tests}

def produce(repo,candidate,manifest_path,output,scratch_parent,limits,scope="local",run=None,env_override=None):
    require(V.regex(candidate,V.HEX40),"candidate must be full SHA")
    require(scope in ("local","ci","synthetic"),"invalid receipt scope")
    require((scope=="ci" and run is not None) or (scope!="ci" and run is None),"wrong CI run binding")
    repo=repo.resolve(strict=True);scratch_parent=scratch_parent.resolve(strict=True)
    output=output.resolve()
    require(not output.is_relative_to(repo) and not scratch_parent.is_relative_to(repo),"scratch/output must be outside canonical source")
    require(not output.exists() and output.parent.is_dir(),"new output directory required")
    rootenv=environment(overrides=env_override)
    require(git(repo,"rev-parse","HEAD",env=rootenv).decode().strip()==candidate,"source checkout not exact candidate")
    require(not git(repo,"status","--porcelain","--untracked-files=all",env=rootenv),"source checkout not clean")
    raw=read_git_blob(repo,candidate,manifest_path,rootenv);m=V.json_raw(raw);cases=V.validate_manifest(m);mh=V.sha(raw)
    patches={}
    for cid,c in cases.items():
        require(cid not in (".",".."),"case ID is not a directory name")
        path=PATCH_DIR+"/"+cid+".patch"
        patch=read_git_blob(repo,candidate,path,rootenv)
        require(V.sha(patch)==c["patch_sha256"] and V.patch_paths(patch)==c["paths"],"reviewed patch digest/path mismatch")
        affected=set()
        for changed in c["paths"]:
            line=git(repo,"ls-tree",candidate,"--",changed,env=rootenv).decode().strip()
            require(line.startswith(("100644 blob ","100755 blob ")) and line.endswith("\t"+changed),"patch is not existing regular tracked source")
            cm="/".join(changed.split("/")[:2])+"/Cargo.toml"
            package=tomllib.loads(read_git_blob(repo,candidate,cm,rootenv).decode("utf-8"))["package"]["name"]
            require(V.regex(package,V.TOKEN),"affected package name not explicit")
            affected.add(package)
        require(sorted(affected)==c["affected_packages"],"manifest affected package set differs from tracked source paths")
        patches[cid]=patch
    output.mkdir(mode=0o700)
    write_bytes(output/"manifest.json",raw)
    inv=uuid.uuid4().hex
    bundle={"schema":3,"candidate_sha":candidate,"manifest_sha256":mh,"registry_sha256":V.REGISTRY,
            "scope":scope,"invocation":inv,"completed":False,"run":run,"cases":[]}
    try:
        with tempfile.TemporaryDirectory(prefix="telorite-semantic-mutation-",dir=scratch_parent) as tmp:
            work=Path(tmp).resolve();clone=work/"checkout";target=work/"target"
            # Shared Git object store avoids duplicate history packs and leaves
            # canonical .git metadata untouched; no remote or network clone.
            git(repo,"clone","--shared","--no-checkout","--",str(repo),str(clone),env=rootenv)
            git(clone,"checkout","--detach",candidate,env=rootenv)
            env=environment(target,env_override)
            guard=Guard([work,output],limits["ram"],limits["disk"],limits["swap"],limits["total"])
            clean={"head_sha":candidate,"status":[],"diff_sha256":V.EMPTY}
            check_source(clone,env,clean,[])
            # Fail fast on stale reviewed patch registration before any build.
            # The normal per-phase source checks below remain mandatory.
            for cid,c in cases.items():
                patch=patches[cid]
                mutated={"head_sha":candidate,"status":[" M "+x for x in c["paths"]],"diff_sha256":c["patch_sha256"]}
                try:
                    check_source(clone,env,clean,[])
                    git(clone,"apply","--check","-",input=patch,env=env)
                    git(clone,"apply","-",input=patch,env=env)
                    check_source(clone,env,mutated,c["paths"])
                    git(clone,"apply","--reverse","--check","-",input=patch,env=env)
                    git(clone,"apply","--reverse","-",input=patch,env=env)
                    check_source(clone,env,clean,[])
                except Exception as exc:
                    raise RuntimeError(f"reviewed patch preflight {cid}: {exc}") from exc
            latest={};seen=False
            for cid,c in cases.items():
                receipt={"id":cid,"phases":[]};bundle["cases"].append(receipt)
                case_dir=output/cid;case_dir.mkdir()
                patch=patches[cid]
                mutated={"head_sha":candidate,"status":[" M "+x for x in c["paths"]],"diff_sha256":c["patch_sha256"]}
                write_bytes(case_dir/"reviewed.patch",patch)
                try:
                    for phase in V.PHASES:
                        if phase=="mutant":
                            check_source(clone,env,clean,[])
                            git(clone,"apply","--check","-",input=patch,env=env)
                            git(clone,"apply","-",input=patch,env=env)
                            check_source(clone,env,mutated,c["paths"])
                        elif phase=="restored":
                            check_source(clone,env,mutated,c["paths"])
                            git(clone,"apply","--reverse","--check","-",input=patch,env=env)
                            git(clone,"apply","--reverse","-",input=patch,env=env)
                            check_source(clone,env,clean,[])
                        expected,paths=(mutated,c["paths"]) if phase=="mutant" else (clean,[])
                        key=prior_key(c,target)
                        p=run_phase(c,phase,clone,target,case_dir/phase,output,env,guard,
                                    expected,paths,latest.get(key),seen,inv+"."+cid+"."+phase,limits["build"],limits["test"])
                        receipt["phases"].append(p)
                        b=p["build"]
                        if phase=="baseline":baseline=b["binary_sha256"]
                        elif phase=="mutant":require(b["binary_sha256"]!=baseline,"mutant executable identical to baseline")
                        if b["prebuild"]["method"]=="package-scoped":
                            latest={k:v for k,v in latest.items() if not (k[0]==str(target) and k[1] in V.cleanup_packages(c))}
                        latest[key]=b;seen=True
                except BaseException:
                    # No destructive reset. Only reverse the exact reviewed
                    # patch if source is still exactly that known mutation.
                    try:
                        got,paths,diff=source_snapshot(clone,env)
                        if got==mutated and paths==c["paths"] and diff==patch:
                            git(clone,"apply","--reverse","--check","-",input=patch,env=env)
                            git(clone,"apply","--reverse","-",input=patch,env=env)
                    except V.Invalid:pass
                    raise
                check_source(clone,env,clean,[])
            check_source(clone,env,clean,[])
            require(git(repo,"rev-parse","HEAD",env=rootenv).decode().strip()==candidate and
                    not git(repo,"status","--porcelain","--untracked-files=all",env=rootenv),"canonical checkout changed during run")
            bundle["completed"]=True
            cells,n,bound=V.verify(m,bundle,candidate,mh,output)
            require(not bound,"producer cannot claim completed CI during running job")
            # Do not publish completed artifact until scratch was cleaned
            # successfully and every phase was independently structurally checked.
        write_bytes(output/"bundle.json",json_bytes(bundle))
        print("COMPLETE STRUCTURAL PRODUCER RECEIPT:",n,"cases",",".join(cells),"scope",scope)
        require(scope in ("local","ci","synthetic"),"invalid receipt scope")
        print("No cell admission; completed CI authentication and semantic adequacy separate.")
        return bundle
    except BaseException:
        bundle["completed"]=False
        write_bytes(output/"diagnostic-incomplete.json",json_bytes(bundle))
        raise

def self_test():
    # Entire chain uses toy Git history and fake compiler executable; no Rust.
    with tempfile.TemporaryDirectory(prefix="synthetic-producer-") as tmp:
        base=Path(tmp).resolve();repo=base/"repo";repo.mkdir();bin=base/"bin";bin.mkdir()
        scratch=base/"scratch";scratch.mkdir();out=base/"out"
        env=environment()
        git(repo,"init","-q",env=env)
        git(repo,"config","user.name","Synthetic fixture",env=env)
        git(repo,"config","user.email","synthetic@invalid.example",env=env)
        source=repo/"crates/toy/src/example.rs";source.parent.mkdir(parents=True)
        source.write_text("old\n")
        cargo_manifest=source.parent.parent/"Cargo.toml";cargo_manifest.write_text("[package]\nname='toy'\nversion='1.0.0'\n")
        git(repo,"add","crates",env=env);git(repo,"commit","-qm","synthetic source",env=env)
        source.write_text("new\n")
        patch=git(repo,"diff","--binary","--full-index","--no-color","--no-ext-diff","HEAD","--",env=env)
        source.write_text("old\n")
        case={"id":"toy","cell":"S01","patch_sha256":V.sha(patch),"paths":["crates/toy/src/example.rs"],"affected_packages":["toy"],
              "toolchain":"stable","package":"toy","target":"sample","kind":"test","default_features":True,
              "features":[],"observers":[{"id":"observe","name":"toy_observer","mutant":"FAILED","failure_line":"toy contract assertion disagrees"}]}
        m={"schema":2,"registry_sha256":V.REGISTRY,"cases":[case]}
        mp=repo/MANIFEST;mp.parent.mkdir(parents=True);mp.write_bytes(json_bytes(m))
        pp=repo/PATCH_DIR/"toy.patch";pp.parent.mkdir(parents=True);pp.write_bytes(patch)
        git(repo,"add","verification",env=env);git(repo,"commit","-qm","synthetic reviewed manifest",env=env)
        candidate=git(repo,"rev-parse","HEAD",env=env).decode().strip()
        fake=bin/"cargo"
        fake_src="""import os,sys,json,pathlib
repo=pathlib.Path.cwd();target=pathlib.Path(os.environ['CARGO_TARGET_DIR'])
if sys.argv[2]=='clean':
 assert sys.argv[3:]==['--locked','--offline','-p','toy','--target-dir',str(target)]
 for name in ('sample','libtoy.rlib'):
  q=target/name
  if q.exists():q.unlink()
 print('synthetic package clean complete');raise SystemExit(0)
assert sys.argv[2]=='test'
# Simulation only: fake Cargo creates its own target/tag, not the producer.
if not target.exists():
 target.mkdir();(target/'CACHEDIR.TAG').write_bytes(b'Signature: 8a477f597d28d172789f06886806bc55\\n')
assert (repo/'crates/toy/src/example.rs').read_text() in ('old\\n','new\\n')
mutated=(repo/'crates/toy/src/example.rs').read_text()=='new\\n'
exe=target/'sample';assert not exe.exists()
status='FAILED' if mutated else 'ok';rc=101 if mutated else 0
lines=['running 1 test','test toy_observer ... '+status]
if mutated:lines+=['toy contract assertion disagrees']
lines += [f'test result: {status}. {0 if mutated else 1} passed; {1 if mutated else 0} failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s']
exe.write_text('#!'+sys.executable+'\\nimport sys\\nassert sys.argv[1:]==["--exact","toy_observer","--format","pretty","--test-threads=1"]\\nprint('+repr('\\n'.join(lines))+')\\nraise SystemExit('+str(rc)+')\\n')
exe.chmod(0o700)
lib=target/'libtoy.rlib';assert not lib.exists();lib.write_text('toy production artifact')
print(json.dumps({'reason':'compiler-artifact','package_id':'path+file:///toy#toy@1.0.0','manifest_path':str(repo/'crates/toy/Cargo.toml'),'target':{'name':'toy','kind':['lib']},'profile':{'test':False},'executable':None,'fresh':False}))
print(json.dumps({'reason':'compiler-artifact','package_id':'path+file:///toy#toy@1.0.0','manifest_path':str(repo/'crates/toy/Cargo.toml'),'target':{'name':'sample','kind':['test']},'profile':{'test':True},'executable':str(exe),'fresh':False}))
print(json.dumps({'reason':'build-finished','success':True}))
"""
        fake.write_text("#!"+sys.executable+"\n"+fake_src);fake.chmod(0o700)
        limits={"ram":32,"disk":32,"swap":1024,"total":60,"build":15,"test":15}
        over={"PATH":str(bin)+os.pathsep+os.environ.get("PATH","")}
        b=produce(repo,candidate,MANIFEST,out,scratch,limits,scope="synthetic",env_override=over)
        assert b["scope"]=="synthetic" and b["completed"] is True
        phases=b["cases"][0]["phases"]
        assert len({p["build"]["target_dir"] for p in phases})==1
        assert [p["build"]["prebuild"]["method"] for p in phases]==["new-cache","package-scoped","package-scoped"]
        assert phases[0]["build"]["binary_sha256"]==phases[2]["build"]["binary_sha256"]!=phases[1]["build"]["binary_sha256"]
        assert not list(scratch.iterdir()) and source.read_text()=="old\n"
        # Synthetic ownership and target/tag negatives; never touch a user cache.
        from unittest.mock import patch as mock_patch
        ct=base/"cache-controls";ct.mkdir(mode=0o700);t=ct/"target"
        def rejects(fn,label):
            try:fn(t)
            except V.Invalid:print("REJECTED SYNTHETIC "+label)
            else:raise AssertionError("accepted synthetic "+label)
        require_new_target(t);t.mkdir()
        rejects(require_new_target,"preexisting cache")
        rejects(require_cargo_cache,"missing tag")
        tag=t/"CACHEDIR.TAG";tag.write_bytes(b"not a cache tag\n")
        rejects(require_cargo_cache,"invalid tag")
        tag.unlink();tag.symlink_to(ct/"absent")
        rejects(require_cargo_cache,"symlink tag");tag.unlink()
        tag.write_bytes(CARGO_CACHE_SIGNATURE+b"\n");require_cargo_cache(t)
        with mock_patch("os.getuid",return_value=os.getuid()+1):
            rejects(require_cargo_cache,"unowned target parent")
        with mock_patch.object(Path,"lstat",autospec=True) as fake_lstat:
            # Simulate foreign ownership without chown or reading another cache.
            real_lstat=os.lstat
            def simulated(path):
                current=real_lstat(path)
                if path==t:
                    values=list(current);values[4]=os.getuid()+1
                    return os.stat_result(values)
                return current
            fake_lstat.side_effect=simulated
            rejects(require_cargo_cache,"unowned target")
        tag.unlink();t.rmdir();t.symlink_to(ct,target_is_directory=True)
        rejects(require_new_target,"preexisting symlink target")
        rejects(require_cargo_cache,"symlink target")
        t.unlink()
        # A fake compile failure must leave only incomplete diagnostics.
        original=fake.read_text();fake.write_text("#!"+sys.executable+"\nraise SystemExit(101)\n");fake.chmod(0o700)
        badout=base/"badout"
        try:produce(repo,candidate,MANIFEST,badout,scratch,limits,scope="synthetic",env_override=over)
        except V.Invalid:
            assert not (badout/"bundle.json").exists() and (badout/"diagnostic-incomplete.json").is_file()
            assert V.json_raw((badout/"diagnostic-incomplete.json").read_bytes())["completed"] is False
            print("REJECTED SYNTHETIC fake compile error as incomplete")
        else:raise AssertionError("synthetic failing compile was accepted")
        fake.write_text(original.replace("'profile':{'test':False},'executable':None,'fresh':False","'profile':{'test':False},'executable':None,'fresh':True"));fake.chmod(0o700)
        staleout=base/"staleout"
        try:produce(repo,candidate,MANIFEST,staleout,scratch,limits,scope="synthetic",env_override=over)
        except V.Invalid:
            assert not (staleout/"bundle.json").exists() and (staleout/"diagnostic-incomplete.json").is_file()
            print("REJECTED SYNTHETIC stale product artifact with fresh test executable")
        else:raise AssertionError("synthetic stale library was accepted")
        fake.write_text(original);fake.chmod(0o700)
        # Supervisor timeout: terminate own child only. No Cargo or Git action.
        g=Guard([base],32,32,1024,10)
        rc,reason=run_child([sys.executable,"-c","import time; time.sleep(10)"],base,env,
                            base/"guard.raw",None,g,.05)
        assert reason=="deadline" and rc!=0
        print("REJECTED SYNTHETIC timed-out child")
    print("PASS SYNTHETIC PRODUCER: actual subprocesses and toy Git only; no Rust/production mutation evidence")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--self-test",action="store_true")
    p.add_argument("--repo",type=Path);p.add_argument("--candidate-sha")
    p.add_argument("--manifest-path",default=MANIFEST)
    p.add_argument("--output-dir",type=Path);p.add_argument("--scratch-parent",type=Path)
    p.add_argument("--run-id",type=int);p.add_argument("--run-attempt",type=int);p.add_argument("--job-id",type=int)
    p.add_argument("--min-ram-mib",type=int,default=4096);p.add_argument("--min-disk-mib",type=int,default=8192)
    p.add_argument("--max-swapout-mib",type=int,default=256);p.add_argument("--total-seconds",type=int,default=7200)
    p.add_argument("--build-timeout",type=int,default=1200);p.add_argument("--test-timeout",type=int,default=120)
    a=p.parse_args()
    if a.self_test:
        require(not any((a.repo,a.candidate_sha,a.output_dir,a.scratch_parent,a.run_id,a.run_attempt,a.job_id)),"synthetic test cannot receive real inputs")
        self_test();return 0
    require(all((a.repo,a.candidate_sha,a.output_dir,a.scratch_parent)),"missing producer inputs")
    values=(a.min_ram_mib,a.min_disk_mib,a.max_swapout_mib,a.total_seconds,a.build_timeout,a.test_timeout)
    require(all(type(x) is int and x>0 for x in values),"invalid resource limits")
    ids=(a.run_id,a.run_attempt,a.job_id);scope="local";run=None
    if any(x is not None for x in ids):
        require(all(V.pos(x) for x in ids),"incomplete CI ID binding")
        scope="ci";run={"run_id":ids[0],"attempt":ids[1],"job_id":ids[2]}
    limits=dict(zip(("ram","disk","swap","total","build","test"),values))
    produce(a.repo,a.candidate_sha,a.manifest_path,a.output_dir,a.scratch_parent,limits,scope,run)
    return 0
if __name__=="__main__":
    try:raise SystemExit(main())
    except (V.Invalid,OSError,UnicodeError,TypeError,KeyError,ValueError) as e:
        print("BLOCKED PRODUCER:",e,file=sys.stderr)
        raise SystemExit(1)
