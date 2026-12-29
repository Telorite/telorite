#!/usr/bin/env bash
# Independent F8/F9 policy coordinates: model-only, no Cargo/Nix/network.
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
source=verification/cleanroom/drafter-policy-coordinates
lean="${LEAN:-lean}"
export PYTHONDONTWRITEBYTECODE=1
files=(
  TerminalRetry.lean RefreshScheduling.lean generate.py runtime_slice.py
  PUBLIC_CONTRACT_EXCERPTS.txt MODEL-CONTRACT.md POLICY-PROJECTION.md README.md
  GENERATED-SHA256SUMS TerminalRetry.expected.txt RefreshScheduling.expected.txt
)
source_inputs=(scripts/check_drafter_f8_f9_model.sh)
for file in "${files[@]}"; do source_inputs+=("$source/$file"); done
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
verify_manifest "$repo" "$repo/$source/SOURCES-SHA256SUMS" "${source_inputs[@]}"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
for file in "${files[@]}"; do cp -- "$repo/$source/$file" "$work/"; done
cd "$work"
python3 -B generate.py
python3 -B runtime_slice.py
# Generated data is never accepted from the checkout.
generated=(terminal-coordinate.jsonl refresh-coordinate.jsonl runtime-priority-slice.jsonl coverage.json Corpus.lean)
verify_manifest "$work" "$work/GENERATED-SHA256SUMS" "${generated[@]}"
for name in TerminalRetry RefreshScheduling; do
  LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "$lean" -DwarningAsError=true -o "$name.olean" "$name.lean" > "$name.log"
  diff -u "$name.expected.txt" "$name.log"
  cat "$name.log"
done
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "$lean" -DwarningAsError=true Corpus.lean
test "$(grep -c '^example :' Corpus.lean)" = 3936
echo "PASS MODEL ONLY: independent Drafter F8/F9 coordinate policy (3,936 literal Lean witnesses); runtime refinement remains open"
