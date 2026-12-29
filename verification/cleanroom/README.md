# Independent clean-room contracts

The expected cases and models here were derived before looking at Telorite's implementation, tests, or other formal specifications. They are intentionally independent of the source-linked Rust/Aeneas obligations. The public integration matrices in `crates/teloxide/tests/review_cleanroom_*.rs` test the actual runtime via documented public API; this directory checks the separate contracts. Neither a model passing its own tests nor a finite executable check is an unbounded proof of the production runtime.

- Telegram Bot API 10.5: <https://core.telegram.org/bots/api>; `TelegramIdentity.lean` proves 15 role/identity theorems, `GeneratedWitnesses.lean` checks 102 independent synthetic cases. V1 `event-ops` deliberately does not subscribe to channel posts or `my_chat_member`. User/author/editor and membership roles are represented separately in the oracle; compare only documented observable projections. Maintainer-approved behavior: observable self replies retain `target`; `reply_other` and `interaction` exclude self.
- Unicode 17.0, UAX15 revision 57 and UCD 17 data: <https://www.unicode.org/reports/tr15/tr15-57.html>, <https://www.unicode.org/Public/17.0.0/ucd/>. `UnicodeContract.lean` proves conditional relations for an abstract Unicode backend; it does not prove Unicode data. Telorite's application moderation profile uses lowercase, not full case folding. Full casefold differences are diagnostic, not treated as regressions; canonical-equivalence, idempotence and raw/prepared matcher properties are checked in Rust.
- Preview failure-streak contract: the standalone clean-room model was frozen before source linkage (SHA256 `94dab845a30547711608e9de84e5e64606476e045a40a25717e87782746d822d`). The resulting model is in `Spec/DrafterFailureStreak.lean`; its unbounded event traces prove confirmation provenance independence, reset after arbitrary prefix, true consecutive cutoffs, neutral preservation, disabled stickiness and finite counter saturation. Source-linked arithmetic refinements are distinct from the actual loopback trace tests: classification, scheduling/permit ownership and the wiring of the worker are runtime obligations. No full async-worker proof is claimed.
- `Scheduler.lean`: independent bounded model, checked finite guards and selected trace correspondence; no proof of actual async scheduling. `Lifecycle.lean`: independent bounded model for durable state and local teardown, using executable `#guard` (not native proof axioms), and kernel-checked ordinary cases. Runtime tests cover compatible actor, unequal window, explicit NoRequest, fencing, and pure-router cases. The abstract model does not assert remote conditional deletion or database-specific runtime behavior.
- `PresenceModel.lean`, `BotApi105Presence.lean`: independent structural model from official Bot API HTML snapshot SHA256 `f6a00ba7c5569568efa5ffd47d58986d4d48deadf2f1f6d5510a00811eb7d58c`. Extractor recognized 572 table sections (185 method, 387 object), 2,989 field/parameter rows, 8,118 structural presence cases. Three explicit parser diagnostics; tableless items, conditional constraints, authorization and server acceptance are outside this model. `extract.py` supports locally saved official HTML; fixture and 12 Python tests are synthetic and not extracted from the product's IR. No copy of the official web page is distributed here.

Run `bash scripts/check_cleanroom_lean.sh` using the pinned Formal devshell. It checks every standalone file and the schema parser's synthetic tests without editing tracked files. Runtime tests run in existing native stable/MSRV or explicitly configured webhook lanes; inspect the actual named test results. Under this contract, variants in the independent oracle are never adjusted to match observed output in Rust.

Source evidence: Telegram identity model `ea400d9adbf39b3b5fb4ecdc8fb9e42236b03f389f71cd0a36adbc936153870b`, generated witnesses `bc041483604977fb409541887725a494b2d9c44e132e8da6605869541f3ebe78`, Unicode model `caec156d7dfa70fb1ba3e106076a250381dd12a7075e12b796fc1a35ee00f810`, scheduler model `de2cc9d262cd31b6c99e34c8e8eec87b521e075ec8e3fa2c59b917f269b425c5`, lifecycle guard model `8d4fd2942801fb4a6ca9ed495d6244153cbc997dfbf3dc52fead5f8fbb8a29df`, official generated structural contract `cea3c96593247ddd9fda668311593fe1867cf2502649a23d95355a80c421337e`. The standalone modules were executed with Lean 4.35.0; the CI gate independently checks the exact candidate using its pinned toolchain.

The full local experiment included 62,797 sealed rows, 222 coverage partitions and 19/19 synthetic semantic mutations to independent models, with baseline/restored results verified. These are not mutations of Telorite production code; do not report them as such. Product proof and historical regression gates remain mandatory and independent.

## Asynchronous protocol refinement by executable traces

`AsyncProtocols.lean` was frozen independently before inspecting the Rust
observers (SHA256 `94200e3a93395afe5cf45a8b1f5d4e737d57b00de0d2766ff1ceded4da057b25`).
It proves 36 theorems over arbitrary finite admissible transition sequences:
lease freshness, durable prefixes, webhook stop completion, Drafter receipt
soundness, permit cancellation and segment admission. It is not a proof of
Tokio, transport delivery, the database implementation, or distributed
exactly-once effects. See `async-protocol-contract.md`. `TraceManifest.lean`
generates 122 bounded concrete inputs and proves the strict expiry boundary.
The Formal gate checks exact kernel axiom reports, regenerates the TSV and
compares both package-local copies. Native CI drives local synthetic Rust
observers, compares every emitted trace identity to that independent TSV
exactly once, and rejects missing, duplicate, or changed rows. The model
and observer checks are deliberately separate from source-linked proofs.

The matrix comprises 32 durable polling, 16 webhook completion, 29 lease
deadline, 13 heartbeat scheduling and 32 Drafter desired-revision traces.
The six model protocols also retain explicit historical failure witnesses;
new model-derived probes complement rather than replace existing lifetime
and cancellation regressions.


## Independent event-ops fold-class and edit projection contracts

The source-blind class oracle splits at separators/unavailable scalars and
removes orphan initial marks per run. Its 341 literal expectations are
regenerated and checked by Lean; the public synthetic runtime projection
also compares all 116,281 raw/prepared pattern-haystack pairs. The model
proves class-filter shape/idempotence, not the complete Unicode normalization
algorithm or compiler/UCD version agreement. The selected data/profile and
runtime matcher are a separate trust boundary, checked by the existing official
Unicode fixtures and the new runtime witnesses.

The source-blind edit projection keeps original observable author and target,
not an inferred editor, preserves the distinct reply relationship and denies
a new interaction for every edit. The 128 independent finite rows check three
assertions each. Created-message identity and valid-shape/command obligations
remain explicit. These models separate independent specification from the
adapter/wire and runtime; actual source-linked pure policy validation and
runtime/mutation execution remain required. No semantic cell is closed by
model theorem or corpus counts alone.


## Independent scheduler permit lifecycle and diagnostics supplement

The independent model follows the documented ingress/backlog distinction,
grant-time atomic dual-scope debit, explicit proved NoRequest refund,
conservative cancellation, and shutdown: pending waiters close, no new
grants, already granted permits remain valid locally with best-effort actor
completion after shutdown. The observer model has correlation-preserving,
truthful lifecycle attempts with bounded drop-newest and isolated callback
failure, not reliable or exactly-once telemetry. Twenty-five audited theorems
and 47 source-blind literal cuts (34 state/permit, 13 diagnostics) supplement
existing scheduler specifications. Projection into actual scheduler, permit
and bounded observer paths requires distinct local runtime and mutation
evidence; no S01/S02/S08/S09 admission closure is claimed by this model.


## Independent polling receipt and owner supplement

The source-blind model separates persisted from locally confirmed logical
prefix positions and the locally issued ACK watermark. Unknown outcome or
interruption poisons the old owner regardless of eventual physical write
outcome. Fresh owner with an explicit trusted baseline can replay an identical
logical receipt; no progress preserves the optional watermark exactly, and
explicit empty subscriptions remain explicit. Twenty-four audited theorems
and 48 independently specified literal witnesses cover these abstract
transitions. No implicit transport epoch reset, skipped unconfirmed position,
global monotonicity across explicit lower baselines, or exactly-once handler
guarantee is asserted. External stable-identity idempotence, durable success
receipt, logical-to-HTTP offset mapping, subscription serialization and
external writes/late completion timing are separate trust boundaries.
Actual Rust and wire observers and functional mutation receipts are still
required. No P03/P04 cell closure follows from this standalone model alone.


## Independent Drafter refresh and cleanup-stage supplements

The source-blind refresh model distinguishes ordinary equal-content no-op
from a mandatory due refresh; only confirmed backend feedback advances the
confirmation base. A resolved due decision requires externally evidenced
request start, positive backoff, or terminal transition, excluding an
immediate repeated unchanged decision. The independent cleanup model
distinguishes refusal or deadline before request start from timeout after
start, preserves primary result, and classifies an exact logical observation
and metric delta. The concrete event/error classes, mapping a logical event
to actual observer callbacks (including the existing timeout and cleanup
error pair), permit and actual request-start evidence, and cooperative
runtime scheduling remain runtime obligations. Thirty-two audited theorems
and 54 literal witnesses are not a proof of implementation behavior or
completion of any semantic cell.
