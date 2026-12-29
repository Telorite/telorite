"""Tracked source boundary for actual class observation logs, not build attestation.

Exact mode checks current working bytes against every tracked HEAD blob, including
literal symlink contents, and compares a source capture made before the test run
to a fresh capture afterwards. Local logs without this bracket remain diagnostic.
"""
import hashlib, os, stat, subprocess, tempfile
from pathlib import Path, PurePosixPath
import check_class_coverage as C

OBSERVERS = (
    "crates/teloxide-core/src/outbound/outbox/tests/lease_progress.rs",
    "crates/teloxide-core/src/outbound/outbox/tests/lifecycle_classes.rs",
    "crates/teloxide-core/src/outbound/scheduler/tests/outbound_class_traces.rs",
    "crates/teloxide/tests/drafter_state_oracle.rs",
    "crates/teloxide/tests/review_drafter_cleanup_admission.rs",
    "crates/teloxide/tests/support/drafter_class_adapter.rs",
    "crates/teloxide/tests/support/drafter_controlled_preview.rs",
    "crates/teloxide/tests/support/mod.rs",
    "crates/teloxide/tests/support/outbound_completion_journal.rs",
)

def git(root, *args):
    return subprocess.run(["git", *args], cwd=root, check=True,
                          stdout=subprocess.PIPE, timeout=60).stdout

def identity(root):
    h = git(root, "rev-parse", "HEAD").decode().strip()
    t = git(root, "rev-parse", "HEAD^{tree}").decode().strip()
    C.require(C.HEAD.fullmatch(h) and C.HEAD.fullmatch(t), "invalid tracked checkout identity")
    status = git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
    return h, t, status

def blob_id(raw):
    # This project has a SHA-1 Git object store. The independently recorded
    # working-byte digest is SHA-256, not a second assertion about Git SHA-1.
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def tracked(root, head):
    raw = git(root, "ls-tree", "-r", "-z", "--full-tree", head)
    rows = {}
    for entry in raw.split(b"\0"):
        if not entry:
            continue
        meta, name = entry.split(b"\t", 1)
        mode, kind, oid = meta.decode().split()
        rel = name.decode("utf-8")
        p = PurePosixPath(rel)
        C.require(kind == "blob" and mode in ("100644", "100755", "120000")
                  and C.HEAD.fullmatch(oid) and not p.is_absolute()
                  and ".." not in p.parts and str(p) == rel and rel not in rows,
                  "unsupported or unsafe tracked tree entry: " + rel)
        rows[rel] = (mode, oid)
    C.require(rows, "empty tracked tree")
    return rows

def working(root, rel):
    path = root / rel
    # Never follow an unexpected symlink in a tracked file's parent or read
    # special files. Tracked symlink entries hash the link text itself.
    C.require(path.parent.resolve() == path.parent, "symlink in tracked parent: " + rel)
    try:
        mode = path.lstat().st_mode
    except FileNotFoundError:
        return None, None
    if stat.S_ISLNK(mode):
        return "120000", os.fsencode(os.readlink(path))
    if stat.S_ISREG(mode):
        return ("100755" if mode & stat.S_IXUSR else "100644"), path.read_bytes()
    return "unsupported", None

def capture(root, *, exact, observers=OBSERVERS):
    root = root.resolve(strict=True)
    head, tree, status = identity(root)
    if exact:
        C.require(not status, "exact class source checkout is not clean")
    files = {}
    for rel, (mode, oid) in tracked(root, head).items():
        workmode, data = working(root, rel)
        actual_oid = blob_id(data) if data is not None else None
        entry = {
            "git_mode": mode, "git_blob": oid,
            "working_mode": workmode, "working_git_blob": actual_oid,
            "working_sha256": C.sha(data) if data is not None else None,
        }
        if exact:
            C.require(workmode == mode and actual_oid == oid,
                      "tracked source bytes/mode differ from HEAD: " + rel)
        files[rel] = entry
    observer_files = {}
    for rel in observers:
        entry = files.get(rel)
        if exact:
            C.require(entry is not None and entry["git_mode"] in ("100644", "100755")
                      and entry["working_sha256"] is not None,
                      "missing tracked actual observer/support file: " + rel)
        observer_files[rel] = entry
    C.require(identity(root) == (head, tree, status), "source identity/status changed during capture")
    return {
        "schema": 1,
        "scope": "exact-tracked-tree-capture" if exact else "local-diagnostic-at-check-time",
        "head_reference_sha": head, "head_reference_tree": tree,
        "status_porcelain": [x for x in status.decode("utf-8").split("\0") if x],
        "tracked_files": files, "actual_observer_support_files": observer_files,
        "note": "Tracked working-byte observation only; no binary build binding, "
                "authentication, or guarantee of unchanged intermediate state."
    }

def require_pre_capture(before, after):
    C.require(isinstance(before, dict) and before.get("scope") == "exact-tracked-tree-capture",
              "missing exact pre-test source capture")
    C.require(before == after, "pre-test and current tracked source captures differ")

def self_test():
    # Entirely synthetic temporary repository; no product execution.
    with tempfile.TemporaryDirectory(prefix="class-source-capture-controls-") as tmp:
        root = Path(tmp)
        git(root, "init", "-q")
        git(root, "config", "core.hooksPath", "/dev/null")
        git(root, "config", "core.autocrlf", "false")
        git(root, "config", "user.name", "Disposable source fixture")
        git(root, "config", "user.email", "fixture@example.invalid")
        for path, data in [("product.rs", b"product-v1\n"), ("observer.rs", b"observer-v1\n")]:
            (root/path).write_bytes(data)
        git(root,"add","--","product.rs","observer.rs")
        git(root,"-c","commit.gpgsign=false","commit","-qm","fixture")
        exact = lambda: capture(root, exact=True, observers=("observer.rs",))
        diagnostic = lambda: capture(root, exact=False, observers=("observer.rs",))
        before = exact()
        require_pre_capture(before, exact())
        negatives = 0
        def rejects(name, action):
            nonlocal negatives
            try:
                action()
            except C.Invalid:
                negatives += 1
                print("REJECTED SYNTHETIC SOURCE CAPTURE:", name)
            else:
                raise AssertionError("accepted synthetic source negative: " + name)
        rejects("missing pre capture", lambda: require_pre_capture(None, exact()))
        rejects("missing observer inventory", lambda: capture(root, exact=True, observers=("absent.rs",)))
        altered = C.load_json(C.canon(before))
        del altered["actual_observer_support_files"]["observer.rs"]
        rejects("missing observer identity", lambda: require_pre_capture(altered, exact()))
        altered = C.load_json(C.canon(before))
        del altered["tracked_files"]["product.rs"]
        rejects("missing product source identity", lambda: require_pre_capture(altered, exact()))
        altered = C.load_json(C.canon(before))
        altered["actual_observer_support_files"]["observer.rs"]["working_sha256"] = "0"*64
        rejects("stale adapter digest", lambda: require_pre_capture(altered, exact()))
        (root/"product.rs").write_bytes(b"product-dirty\n")
        rejects("dirty product", exact)
        local = diagnostic()
        assert local["scope"] == "local-diagnostic-at-check-time" and local["status_porcelain"]
        assert local["tracked_files"]["product.rs"]["working_sha256"] != before["tracked_files"]["product.rs"]["working_sha256"]
        git(root,"restore","--","product.rs")
        (root/"observer.rs").write_bytes(b"observer-dirty\n")
        rejects("dirty adapter", exact)
        git(root,"restore","--","observer.rs")
        (root/"observer.rs").unlink()
        rejects("missing observer working file", exact)
        git(root,"restore","--","observer.rs")
        git(root,"update-index","--assume-unchanged","product.rs")
        (root/"product.rs").write_bytes(b"hidden-dirty-product\n")
        assert not identity(root)[2]
        rejects("dirty source hidden by index flag", exact)
        git(root,"update-index","--no-assume-unchanged","product.rs")
        git(root,"restore","--","product.rs")
        (root/"extra.rs").write_bytes(b"untracked\n")
        rejects("untracked input", exact)
        (root/"extra.rs").unlink()
        (root/"observer.rs").write_bytes(b"observer-v2\n")
        git(root,"add","--","observer.rs")
        git(root,"-c","commit.gpgsign=false","commit","-qm","fixture-v2")
        rejects("stale pre-test checkout", lambda: require_pre_capture(before, exact()))
        assert negatives==11
        print("PASS SYNTHETIC SOURCE CAPTURE:", negatives, "negative controls; no product evidence")
