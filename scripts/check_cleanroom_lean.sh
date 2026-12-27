#!/usr/bin/env bash
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
source="$repo/verification/cleanroom"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -- "$source"/{TelegramIdentity,GeneratedWitnesses,UnicodeContract,Scheduler,Lifecycle,PresenceModel,BotApi105Presence}.lean "$work/"
cd "$work"
"${LEAN:-lean}" -DwarningAsError=true -o TelegramIdentity.olean TelegramIdentity.lean
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true GeneratedWitnesses.lean
for name in UnicodeContract Scheduler Lifecycle PresenceModel BotApi105Presence; do
  "${LEAN:-lean}" -DwarningAsError=true "$name.lean"
done
cd "$source"
PYTHONDONTWRITEBYTECODE=1 python3 -m unittest -v test_extract
