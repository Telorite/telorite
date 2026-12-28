#!/usr/bin/env bash
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
source="$repo/verification/cleanroom"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -- "$source"/{TelegramIdentity,GeneratedWitnesses,UnicodeContract,Scheduler,Lifecycle,PresenceModel,BotApi105Presence}.lean "$work/"
cp -- "$source"/{AsyncProtocols,TraceManifest}.lean "$work/"
cd "$work"
"${LEAN:-lean}" -DwarningAsError=true -o TelegramIdentity.olean TelegramIdentity.lean
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true GeneratedWitnesses.lean
for name in UnicodeContract Scheduler Lifecycle PresenceModel BotApi105Presence; do
  "${LEAN:-lean}" -DwarningAsError=true "$name.lean"
done
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true -o AsyncProtocols.olean AsyncProtocols.lean > async-proofs.log
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true --run TraceManifest.lean > async-manifest.log
python3 "$repo/scripts/check_async_protocol_contract.py" --formal async-proofs.log async-manifest.log
cd "$source"
PYTHONDONTWRITEBYTECODE=1 python3 -m unittest -v test_extract
