# Durable polling admission: local source-linked formal candidate

The optional durable polling hook confines its pure local admission policy to
`crates/teloxide/src/update_listeners/polling/admission_policy.rs`. Ordinary
polling still has no admission hook and retains its previous `getUpdates`
watermark, drop, retry and stop semantics. No public activation or application
dependency change. This is a source-only formal candidate, not qualified for
merge or publication. The parent hook revision was verified separately through
24 local consumer wire tests; that evidence must be rerun on this revision.

## Exact boundary

The production adapter surrounds arbitrary hook constructor/poll/destructor
operations with the phase transition table. State tags 0 idle, 1 pending,
2 failed, 3 invalid-batch, 4 polling. Begin before constructor; Poll before
future poll; Wait only on actual Pending; Confirmed only after a Ready result
and successful future destruction; Unconfirmed on returned error or stop
while pending. Failed/invalid are absorbing. Pending without a live owned
future (a dropped generation or constructor panic) cannot continue; polling
with or without a future after a caught panic cannot continue. A fresh owner
starts idle but requires independently recovered durable storage; no policy
transition unpoisons a failed owner. The outer stream's acquire load observes
the sole mutable owner's terminal state. Ordinary HTTP errors do not become
storage confirmation; unknown/cancelled commit is not acknowledged.

The `offset_after` helper receives `result.is_ok()` only after the actual
future is destroyed. The candidate offset comes from the original typed
update, guarded by `strictly_increasing` relative to the prior watermark and
for each pair in the received batch. Only a confirmed result advances the
watermark and yields the original update. Both ordinary and final shutdown
requests take the same `ack_offset` checked admitted watermark of the idle
owner. No durable destructive initial drop. The `ack_offset` guard at the
request boundary is deliberately conservative; an unexpected non-idle state
fails without request. The no-admission branch uses the identical ordinary
watermark as before. No arithmetic change or implicit ID-epoch reset.

`verification/utf16/src/polling_admission_policy.rs` is a symlink to this
actual canonical production helper, not a verification copy. Five model
wrappers and independent Lean grouped-by-phase spec are in the existing
Aeneas pipeline: `model_polling_admission_event`, `_continue`, `_order`,
`_offset`, `_ack`; `Spec/PollingAdmission.lean` captures the phase/event table,
owned-future condition, signed offset comparison, prefix update and ACK.
`Proofs/PollingAdmission.lean` contains attempted refinement proofs. Additional
spec theorems characterize absorbing failure/invalid states, dropped/armed
future refusal, fresh idle, confirmed/unconfirmed offset, strict order, exact
ACK and refusal when non-idle, an unconfirmed suffix preserving the admitted
watermark, and increasing ordered batches relative to the prior watermark.
The existing source-link checker additionally anchors the production hook
construction/poll/drop order, guards, batch comparisons, original update
watermark and normal/final request offset. This is an integration anchor, not
an async control-flow proof. Existing tests cover actual local wire behavior.

### Explicitly unproved assumptions

The proof domain is the local phase/event table and arithmetic on already
computed i64 offsets. It does not prove a storage commit, cancellation/panic
unwind mechanism, Tokio scheduling, request dispatch, transport retries,
Telegram ordering or remote acknowledgement, update contents/SerDe, exactly
once handler work or external effects. It assumes the actual adapter supplies
the original typed ID and valid batch ordering before admission (including
adjacent comparisons), one mutable owner, and truthful durable confirmation;
the async edge and `UpdateId::as_offset` are covered by source anchors and
wire tests rather than extraction. The independent prefix fold is an
abstraction of unconfirmed suffixes, not a proof of the complete stream.
No ID-epoch-reset policy after long idle, no receipt expiry policy, and no
application-specific authorization/admission semantics are claimed.

### Formal status (source-only)

- Source-link symlink/integration anchor checker: PASS on this source.
- Proposed obligation and theorem inventory: registered, expected axiom
  lists are intentionally strict provisional requirements, **not** measured
  kernel baselines. Existing expectations unchanged; no additional axioms
  approved. Any exact mismatch is a blocker for review, not a reason to
  weaken gates. No `sorry`/`admit`/new `axiom` or hand-edited generated output.
- Pinned workflow (`LEAN_RUST_FLAKE` f916ea9…, cargo-lean-rust0.5.0,
  Lean4.35.0, Aeneas c5eb4a28…): local store has a cargo-lean-rust binary and
  Lean/Charon/Aeneas derivations but no cached Lean executable/output found.
  Toolchain/extraction/check/strict proved build/axiom audit: NOT RUN/BLOCKED
  until pinned runtime and dependencies are available offline or maintainer
  runs reviewed CI; no fetch/install by this work. `lean-rust.lock` and all
  generated files remain untouched. Existing strict manifest will refuse this
  incomplete candidate until exact extraction and proofs succeed.
- Rust consumer regression of the new helper: pending WARM; prior separate
  hook-only candidate's 24/24 offline alternate-graph wire evidence is not
  evidence of this source. Full workspace/release dev lock, MSRV, platform and
  feature gates remain required independently.

## Minimal downstream integration milestones (not implemented)

1. Qualify and publish the reviewed upstream additive hook through normal
   release process after exact formal and full Rust/feature/MSRV checks. Use
   a registry version with explicit compatible Cargo lock in Anatase; no local
   `[patch]`, vendored fork, overwritten registry package, hidden pin, or
   production switch based on this local candidate.
2. In selected staged native owner, bind durable receipt before Telegram
   acknowledgement to exact bot/update, owner generation, scope and first
   immutable payload; separate admission from a single handler claim to
   preserve attempts and terminal/dead vetoes. Use existing inbox and effect
   fences, not a second duplicate store. Resolve managed/ignored decisions
   before ACK; retain no raw unauthorized data. Poll/answer, membership,
   command, callback and unknown cases require their existing typed route and
   independent disposition, not a generic message replay. The actual user
   subscription must agree with the admission policy.
3. Route terminal `Admission`/`InvalidBatchOrder` errors to an actual fatal
   worker supervisor. Fence the owner; recover storage and pending/unknown
   receipts, then create a fresh owner with independently qualified update-ID
   epoch and retention/dedup policy. Do not silently rewind, retry poison,
   interpret a lost reply as failed effect, or truncate an acknowledged prefix.
4. Extend the actual retaining local Bot API fixture to all active Cursed
   routes and exact durable owner start/stop/commit uncertainty/claim/process
   recovery; reconcile latest native main+WAL and domain receipts before
   any external replay. Existing synthetic forward-copy stats proof covers
   one class, not full owner. Frozen PostgreSQL is not a valid post-ACK
   fallback without a shared authoritative receipt/dedup contract.
5. Keep existing application startup, scope/auth and public route guards until
   exact active profile, CI, resource/restore and rollback/forward gates pass.
   No production data, provider traffic, dependency switch or deployment from
   this proof candidate.
