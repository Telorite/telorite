#!/usr/bin/env bash
# Independent model-only gate: source-blind, no Rust, no Cargo, no network.
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
base=verification/cleanroom/class-coverage
formal="$base/dpu-formal"
shared="$base/dpu-regeneration"
lean="${LEAN:-lean}"
export PYTHONDONTWRITEBYTECODE=1
# Exact input inventory, separate from the public runtime observer gate.
formal_files=(
  explore.py conflicts.py verify.py Kernel.lean
  extension.py extension_explore.py verify_extension.py Handoff.lean
  HandoffCorpus.lean PUBLIC_CONTRACT.txt MODEL-CONTRACT.md README.md
  GENERATED-SHA256SUMS Kernel.expected.txt Handoff.expected.txt
)
source_inputs=("$shared/model.py" "$shared/public.py" scripts/check_drafter_composed_model.sh)
for file in "${formal_files[@]}"; do source_inputs+=("$formal/$file"); done
verify_manifest() {
  local root=$1 manifest=$2
  shift 2
  python3 -B - "$root" "$manifest" "$@" <<'PY'
import hashlib
import pathlib
import re
import sys

root = pathlib.Path(sys.argv[1]).resolve(strict=True)
manifest = pathlib.Path(sys.argv[2])
expected = sys.argv[3:]
if len(set(expected)) != len(expected):
    raise SystemExit("duplicate expected manifest input")
seen = set()
for line in manifest.read_text(encoding="utf-8").splitlines():
    match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
    if not match:
        raise SystemExit(f"malformed hash manifest line: {line!r}")
    digest, rel = match.groups()
    path = root / rel
    if rel not in expected or rel in seen or pathlib.Path(rel).is_absolute() or ".." in pathlib.Path(rel).parts:
        raise SystemExit(f"unexpected/duplicate manifest path: {rel}")
    if not path.is_file() or path.resolve(strict=True) != path:
        raise SystemExit(f"not a regular reviewed input: {rel}")
    got = hashlib.sha256(path.read_bytes()).hexdigest()
    if got != digest:
        raise SystemExit(f"hash drift: {rel}: expected {digest}, got {got}")
    seen.add(rel)
if seen != set(expected):
    raise SystemExit(f"missing reviewed manifest inputs: {sorted(set(expected)-seen)}")
print(f"Verified exact hash inventory: {len(seen)} inputs")
PY
}
verify_manifest "$repo" "$repo/$formal/SOURCES-SHA256SUMS" "${source_inputs[@]}"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -- "$repo/$shared/model.py" "$repo/$shared/public.py" "$work/"
for file in "${formal_files[@]}"; do cp -- "$repo/$formal/$file" "$work/"; done
cd "$work"
python3 -B public.py
python3 -B explore.py
python3 -B conflicts.py
python3 -B extension_explore.py
# Generated data is never accepted from the checkout. Compare exact frozen
# byte hashes before replaying or passing the projection corpus to Lean.
generated=(
  public-traces.jsonl abstract-traces.jsonl.gz coverage.json projection.tsv
  conflicts.json negative-conflict-traces.jsonl handoff-traces.jsonl.gz handoff-coverage.json
)
verify_manifest "$work" "$work/GENERATED-SHA256SUMS" "${generated[@]}"
python3 -B verify.py
python3 -B verify_extension.py
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "$lean" -DwarningAsError=true --run Kernel.lean > Kernel.log
diff -u Kernel.expected.txt Kernel.log
cat Kernel.log
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "$lean" -DwarningAsError=true -o Handoff.olean Handoff.lean > Handoff.log
diff -u Handoff.expected.txt Handoff.log
cat Handoff.log
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "$lean" -DwarningAsError=true HandoffCorpus.lean
test "$(grep -c '^example :' HandoffCorpus.lean)" = 31
echo "PASS MODEL ONLY: independent Drafter composed v2 and handoff (31 literal Lean handoff witnesses); runtime classes remain open"
