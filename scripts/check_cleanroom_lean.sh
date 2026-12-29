#!/usr/bin/env bash
set -euo pipefail
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
source="$repo/verification/cleanroom"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -- "$source"/{TelegramIdentity,GeneratedWitnesses,UnicodeContract,Scheduler,Lifecycle,PresenceModel,BotApi105Presence,AdmissionCut,ReservationFairness}.lean "$work/"
cp -- "$source"/{AsyncProtocols,TraceManifest}.lean "$work/"
cd "$work"
"${LEAN:-lean}" -DwarningAsError=true -o TelegramIdentity.olean TelegramIdentity.lean
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true GeneratedWitnesses.lean
for name in UnicodeContract Scheduler Lifecycle PresenceModel BotApi105Presence; do
  "${LEAN:-lean}" -DwarningAsError=true "$name.lean"
done
# Independently specified rolling-debit retention; model only.
cp -- "$source/RetainedDebitContract.lean" "$work/"
"${LEAN:-lean}" -DwarningAsError=true RetainedDebitContract.lean > RetainedDebitContract.log
diff -u "$source/RetainedDebitContract.axioms.txt" RetainedDebitContract.log
test "$(grep -c "^'RetainedDebit\." RetainedDebitContract.log)" = 15
cat RetainedDebitContract.log
echo "PASS: independent retained-debit 15 model theorems (not runtime admission)"
# Independent typed cleanup callback progress, not transport/runtime refinement.
cp -- "$source/CleanupProgressModel.lean" "$work/"
"${LEAN:-lean}" -DwarningAsError=true CleanupProgressModel.lean > CleanupProgressModel.log
diff -u "$source/CleanupProgressModel.axioms.txt" CleanupProgressModel.log
test "$(grep -c "^'CleanupProgress\." CleanupProgressModel.log)" = 9
cat CleanupProgressModel.log
echo "PASS: independent cleanup progress 9 model theorems (not runtime admission)"
# Separate admission and callback clock cuts, not Tokio refinement.
cp -- "$source/CleanupDeadlineModel.lean" "$work/"
"${LEAN:-lean}" -DwarningAsError=true CleanupDeadlineModel.lean > CleanupDeadlineModel.log
diff -u "$source/CleanupDeadlineModel.axioms.txt" CleanupDeadlineModel.log
test "$(grep -c "^'CleanupDeadline\." CleanupDeadlineModel.log)" = 17
cat CleanupDeadlineModel.log
echo "PASS: independent cleanup deadline 17 model theorems (not runtime admission)"
# Independently stated third-review contracts. Actual Tokio/runtime, receipt
# identity and externally known segment identity remain separate obligations.
for name in RefreshAndTerminalObservation ObserverAndRevision; do
  cp -- "$source/$name.lean" "$work/"
  "${LEAN:-lean}" -DwarningAsError=true "$name.lean" > "$name.log"
  diff -u "$source/$name.axioms.txt" "$name.log"
  cat "$name.log"
done
test "$(grep -c "^'" RefreshAndTerminalObservation.log)" = 23
test "$(grep -c "^'" ObserverAndRevision.log)" = 11
echo "PASS: independent refresh/terminal/observer/revision 34 model theorems (not runtime admission)"
# Primary terminal cutoff and actual sampled observation (model-only).
cp -- "$source/TerminalCutoffRefinement.lean" "$work/"
"${LEAN:-lean}" -DwarningAsError=true TerminalCutoffRefinement.lean > TerminalCutoffRefinement.log
diff -u "$source/TerminalCutoffRefinement.axioms.txt" TerminalCutoffRefinement.log
test "$(grep -c "^'" TerminalCutoffRefinement.log)" = 13
cat TerminalCutoffRefinement.log
echo 'PASS: independent terminal cutoff 13 model theorems (not runtime admission)'
# Independently stated original/effective lease horizons. Wall/monotonic
# sample adapter and same-write observation remain runtime obligations.
cp -- "$source/OriginalLeaseHorizon.lean" "$work/"
"${LEAN:-lean}" -DwarningAsError=true OriginalLeaseHorizon.lean > OriginalLeaseHorizon.log
diff -u "$source/OriginalLeaseHorizon.axioms.txt" OriginalLeaseHorizon.log
test "$(grep -c "^'OriginalLeaseHorizon\." OriginalLeaseHorizon.log)" = 12
cat OriginalLeaseHorizon.log
echo 'PASS: independent original/effective lease horizon 12 model theorems (not runtime admission)'
# Independent scheduler cutoff/order proofs: check exact audited reports.
"${LEAN:-lean}" -DwarningAsError=true AdmissionCut.lean > scheduler-proofs.log
"${LEAN:-lean}" -DwarningAsError=true ReservationFairness.lean >> scheduler-proofs.log
diff -u - scheduler-proofs.log <<'EXPECTED_SCHEDULER_PROOFS'
'AdmissionCut.retained' depends on axioms: [propext]
'AdmissionCut.capturedDeadline' depends on axioms: [propext]
'AdmissionCut.prefixIndependentOfSuffix' depends on axioms: [propext]
'AdmissionCut.grantOnlyAfterCapturedDeadline' depends on axioms: [propext]
'ReservationFairness.liveTicketIgnoresTail' depends on axioms: [propext]
'ReservationFairness.liveTicketWeightIsProtected' depends on axioms: [propext]
'ReservationFairness.wrongIdentityHasNoOldPlace' depends on axioms: [propext]
'ReservationFairness.twoEarlierFittingTickets' depends on axioms: [propext]
EXPECTED_SCHEDULER_PROOFS
cat scheduler-proofs.log
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true -o AsyncProtocols.olean AsyncProtocols.lean > async-proofs.log
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true --run TraceManifest.lean > async-manifest.log
python3 "$repo/scripts/check_async_protocol_contract.py" --formal async-proofs.log async-manifest.log
# Additional independently specified executor continuation and abort lifecycle proofs.
for name in ExecutorPollingContract LeaseContinuation CleanupFeedbackOwnership ReservationProgress FlushDemandContract; do
  cp -- "$source/$name.lean" "$work/"
  "${LEAN:-lean}" -DwarningAsError=true "$name.lean" > "$name.log"
  diff -u "$source/$name.axioms.txt" "$name.log"
  cat "$name.log"
done
python3 "$repo/scripts/check_drafter_abort_contract.py" --formal --lean "${LEAN:-lean}"
python3 "$repo/scripts/check_whole_pass_contract.py" --lean "${LEAN:-lean}"
# Independently frozen Event Ops role and fold-class models. The generators
# operate only on public contract classes, not Rust implementation output.
for name in EventOpsFoldClassContract EventOpsEditProjectionContract; do
  cp -- "$source/$name.lean" "$work/"
  LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true -o "$name.olean" "$name.lean" > "$name.log"
  diff -u "$source/$name.axioms.txt" "$name.log"
  cat "$name.log"
done
cp -- "$source"/{generate_event_ops_fold_contract,generate_event_ops_edit_projection}.py "$work/"
python3 generate_event_ops_fold_contract.py
python3 generate_event_ops_edit_projection.py
python3 -c 'from pathlib import Path; import hashlib; expected={"EventOpsFoldClassTraces.tsv":"d5d772fe72530df4d6c50300fc44fc012cd0b7e01de2a59a2cd4e772660e7252","EventOpsEditProjectionTraces.tsv":"be4afbaa0e50052de46bdead36eb136d44487115e6709f14505f1f9290eef2bc"}; assert all(hashlib.sha256(Path(p).read_bytes()).hexdigest()==h for p,h in expected.items())'
for name in EventOpsFoldClassWitnesses EventOpsEditProjectionWitnesses; do
  cmp "$source/$name.lean" "$name.lean"
  LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true "$name.lean"
done
echo "PASS: independent EventOps 341 fold-class and 128 edit-role witnesses"
# Independently specified scheduler admission, grant-time dual ledger,
# shutdown and explicitly lossy diagnostic observation boundaries.
cp -- "$source"/{SchedulerPermitTelemetryContract,SchedulerPermitTelemetryWitnesses}.lean "$work/"
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true -o SchedulerPermitTelemetryContract.olean SchedulerPermitTelemetryContract.lean > SchedulerPermitTelemetryContract.log
diff -u "$source/SchedulerPermitTelemetryContract.axioms.txt" SchedulerPermitTelemetryContract.log
cat SchedulerPermitTelemetryContract.log
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true SchedulerPermitTelemetryWitnesses.lean
echo "PASS: independent scheduler permit and telemetry 47 literal witnesses"
# Independently specified persisted versus confirmed prefix and owner lifetime.
cp -- "$source"/{PollingReceiptContract,PollingReceiptWitnesses}.lean "$work/"
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true -o PollingReceiptContract.olean PollingReceiptContract.lean > PollingReceiptContract.log
diff -u "$source/PollingReceiptContract.axioms.txt" PollingReceiptContract.log
cat PollingReceiptContract.log
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true PollingReceiptWitnesses.lean
test "$(grep -c '^example :' PollingReceiptWitnesses.lean)" = 48
echo "PASS: independent polling receipt and owner 48 literal witnesses"
# Independently specified refresh progress and cleanup stage.
cp -- "$source"/{DrafterRefreshContract,DrafterCleanupStageContract,DrafterRefreshCleanupWitnesses}.lean "$work/"
for name in DrafterRefreshContract DrafterCleanupStageContract; do
  LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true -o "$name.olean" "$name.lean" > "$name.log"
  diff -u "$source/$name.axioms.txt" "$name.log"
  cat "$name.log"
done
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" -DwarningAsError=true DrafterRefreshCleanupWitnesses.lean
test "$(grep -c '^example :' DrafterRefreshCleanupWitnesses.lean)" = 54
echo "PASS: independent drafter refresh and cleanup-stage 54 literal witnesses"
# Independent composed Drafter model-only coverage; no runtime classes admitted.
LEAN="${LEAN:-lean}" bash "$repo/scripts/check_drafter_composed_model.sh"
# Independent F8/F9 policy coordinate models; no runtime refinement/admission.
LEAN="${LEAN:-lean}" bash "$repo/scripts/check_drafter_f8_f9_model.sh"
cd "$source"
PYTHONDONTWRITEBYTECODE=1 python3 -m unittest -v test_extract
