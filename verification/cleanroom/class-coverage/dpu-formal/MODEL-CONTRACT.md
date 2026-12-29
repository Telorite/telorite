# Drafter composed contract v2 — versioned premise correction and handoff extension

This is separate from frozen v1. The original 48 public fixtures remain
byte-identical SHA-256
885030fbcefe73c6e7cff70decb9c95e3c282ccd3ae4a49fdfd516ecb91b5366.
The contradictory actual runtime red on v1 DPU-a543177a8aa2b3cb step3
is preserved by the parent/adapter; this correction is not a Rust bug fix.

## Correction independently justified by public docs

PUBLIC_CONTRACT.txt contains extracted public trait documentation only.
The public `may_skip_preview` comment specifies this optimization is for
scheduler-aware backends, and the particular no-op hook is conditional on
that capability. v1 erroneously activated pre/post no-op optimization even
when scheduler=false. v2 requires scheduler opt-in independently of content
equality/refresh due. It does not assert that a real legacy backend cannot
internally optimize its own operation, only that this worker optimization
cannot be assumed in legacy mode. The quiescent synthetic backend journal
observes logical backend-operation entry, not actual external HTTP delivery.

Versioned public schema drafter-public-v2, DPU2- stable IDs. 48 traces /
264 steps. Exactly eight legacy pre/post equal branches have corrected
expectations, other 40 same steps. DPU-a543177a8aa2b3cb maps to
DPU2-cdb01f746ec77aa6. v1 evidence is not overwritten; v2 is a new expected
contract, not outcome selection based on observed Rust behavior.

## Corrected full base composition

The model and bounded-exhaustive algorithms are the same as v1 except the
scheduler-aware skip guard, corresponding independent negative control and
Lean obligation. v1 README describes the full domain and projection limits.
v2 regenerates the **complete base graph**, not just 48 public samples:

- 61,484 exact states, 2,638 state classes, 16,008 depth-10 frontier states;
- 194,680 valid edges and 896,744 invalid candidate actions across the
  complete 24-event table;
- 13,634 transition classes, 1,134 adjacent pair classes; 583,176 valid
  adjacent cuts, 2,698,680 invalid second actions;
- 14,477 stable DRA2- class witnesses, 105,026 literal expected cuts,
  14,768 exact class bindings; 44 named conflict directions, 41 shortest
  DRN2- invalid-action witnesses;
- 14 model negative controls: legacy illegal no-op is rejected on 282
  matching edges. Other control counts in coverage.json;
- Lean 4.35.0 base kernel: 20 axiom-audited theorems, all 233 unique
  37-bit projections represent and pass all 194,680 valid raw edges.
  The new theorem requires scheduler-aware capability for every skip.
  Like v1, the Lean guard is a projection specification, not a refinement
  proof of the composed Python model or Rust.

## Optional context transfer / returned permit / retry class / generation

`extension.py` wraps the corrected composed state machine with an optional
scheduler-aware context transfer and separate actual request start, deadline,
requested vs granted class, native generation and caller-selected identifier.
Legacy mode may start directly from its operation-level grant.

The frozen public documentation establishes per-request opt-in, context
installation at the operation boundary, and separate context-aware cleanup.
It does **not** fully specify the returned-ownership fallback policy in the
extracted wording. Therefore the following is an explicit **proposed
backward-compatible contract premise for review**, not an externally
guaranteed public API or a user-approved new contract:

- A rejected ordinary-operation context handoff that returns permit ownership
  to the caller/worker can enter fallback with the **same local permit,
  captured absolute deadline and requested class**. Returning ownership is
  neither backend invocation nor permit completion/refund. Actual fallback
  start uses the retained permit, requires matching class and unexpired
  deadline, then completes according to real outcome.
- A context-only cleanup handoff refusal has no ordinary fallback: no
  backend request started, exact typed pre-request NotAttempted disposition,
  return the unused permit as NoRequest. A deadline expiring before actual
  start (including during ordinary fallback) may similarly refund a proven
  unused permit. No unconditional refund on ordinary fallback. Exact
  public return behavior, which operations qualify as context-only,
  and mappings to public error classes require owner/reviewer confirmation.
  The model's abort operation is in the ordinary branch only as a domain
  premise; actual backend abort/cleanup capability is external.
- Reclassification of a terminal operation is external evidence. Each
  subsequent grant copies current requested class, not old retry's class.
  Transfer and actual start require matching class. The symbolic A/B labels
  are not asserted Bot API request class names. Retry wake may choose an
  explicit new absolute attempt deadline; handoff does not reset the existing
  one. Time bounds are synthetic, positive, and not a wall-clock guarantee.
- Native segment commit confirmation changes internal generation exactly
  once, independently of caller-selected identifier; same identifier can
  be selected in the synthetic model while generation changes. Rejection
  and uncertainty cannot increment generation. This does not claim that
  Telegram stale stop events contain an independent generation token, nor
  prescribe automatic ID choice or public identifier reuse policy.
  Auto-ID numerical choices in the abstract model are placeholders.

The extension enumerates 36 seeds of typed-operation/capability/native/
caller-selection variants; depth <=12, bounded base time/revision/segment.
It composes all these controlled cuts with the corrected base operation and
cleanup states. No live service or production machine implementation read.

- 4,649 exact states, 103 depth-12 frontier; 15,009 valid edges, 85,003
  invalid candidate actions; 30,773 valid / 284,751 invalid second candidates.
- 6,149 stable DHE- class witnesses / 36,970 literal expected cuts verified,
  exact class bindings, no duplicate/missing/extra IDs. Within selected
  witnesses, 52 fallback starts, 235 reclassified retry starts, 180 chosen-
  same-ID generation transitions are observed (overlapping witness count,
  not independent real requests).
- 11 model negative controls: ordinary fallback early refund / deadline
  reset 630 each; pre-request refund/deadline/uncertainty errors 228 each;
  stale class on retry 72; missing transfer-or-fallback and wrong actual
  start class 313 each; native commit failed rotation / rejection rotates
  216 each; chosen identifier lost 144.

`Handoff.lean` proves 17 named invariant families over an independent
admissible transition relation, including permit conservation across arbitrary
finite histories, transfer not equivalent to start, fallback retaining
permit/deadline, context-only refusal / pre-start expiry typed outcome,
new grant uses current class, and native confirmed generation transition.
`HandoffCorpus.lean` verifies 31/31 literal positive/negative witnesses,
including a composed two-attempt terminal history with reclassified class
and caller-selected same-ID commit. Standard propext, Classical.choice,
Quot.sound only, no sorryAx. The relation is independent of the executable
Python extension; no refinement/actual runtime behavior is proved.

## Reproduce / integrate

`sh check.sh` regenerates corrected public/base/extension data, named conflict
witnesses, verifies exact IDs/bindings/observations and checks both Lean
families. `sh check.sh --verify-only` checks frozen data + Lean. LEAN override
available. SHA256SUMS covers sources, artifacts and logs.

Runtime adapter evidence is separate: exact DPU2 public projections only,
not the abstract DRA2/DRN2/DHE controlled cuts. Actual handoff ownership,
first-poll/request start, class resolution, deadline/cancellation race,
native identity policy, observer execution and external transport/driver
semantics remain runtime/contract obligations. No automatic release
admission, Rust refinement, all real interleavings or actual deployment
qualified. No canonical modification, Rust build or external call performed.
