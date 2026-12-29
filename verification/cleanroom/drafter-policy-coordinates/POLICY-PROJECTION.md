# Chosen runtime policy and independent abstract projection

The immutable independent source model was frozen before the eea F8/F9
implementation correction. Its public-contract limits and proposed choices
remain in MODEL-CONTRACT.md, unmodified. The chosen policy for the
eea+F8/F9 correction was supplied separately by the release owner/coordinator.
This note maps the two evidence levels; it does not inspect the implementation
or assert a refinement proof.

## F8 terminal retry authorization

The independent model's positive authorization is a **safety ceiling**
over class x delivery certainty x additional budget x original deadline:
RetryAfter or Transient{retry_safe:true} with known non-applied certainty and
available budget/deadline. Unknown never authorizes fresh terminal delivery.
RetryAfter rate-limit feedback (scope/delay and actual matching receipt vs
worker local ownership) is independent of permission to repeat delivery.

The chosen runtime policy **does not widen existing terminal retry
behavior**: terminal additional attempts are limited to RetryAfter and
only when certainty is NotAttempted or Rejected, with existing budget and
overall deadline gates. Safe Transient **preview** behavior remains as
before, not changed by this terminal restriction. An approved policy that
denies an additional terminal attempt where the independent ceiling allows
one is not a mismatch with the negative safety theorem. The positive
Transient terminal rows of terminal-coordinate.jsonl are possible-policy
coordinates, not mandatory Rust repeat-observation expectations.

Retain the independent feedback obligation even when delivery retry is
denied/exhausted; actual feedback ownership and actual backend start need
separate runtime observations. The model's allocated retry slot is not a
real external request. The exact terminal result/cleanup semantics for
contradictory class/certainty remain unprojected here.

## F9 expiring-preview maintenance

The chosen runtime policy resolves the previous public ambiguity: an
existing confirmed expiring preview whose maintenance is due uses the latest
source snapshot, outranking dirty coalesce once independent minimum cadence,
retry/backoff, serialized in-flight and terminal gates permit. No hidden TTL
or wall-clock guarantee is asserted. Do not satisfy due confirmation by a
local no-op, or dispatch a second simultaneous backend request.

When ordinary dirty preview is **already eligible** at the same instant,
the chosen runtime classification remains ChangedPreview. A single genuine
preview request can satisfy the maintenance obligation if confirmed; do not
force a distinct public Refresh event or an extra request. The independent
model's RefreshDue is a *semantic maintenance obligation* and not a
public observer event spelling. When dirty coalescing has not matured and
maintenance is due, latest-snapshot maintenance takes precedence, with
unchanged independent cadence/retry constraints.

The independent eligibility model leaves payload choice abstract. The
coordinator's chosen latest-snapshot policy is a runtime contract for the
corrected candidate, not an already proved refinement property of
RefreshScheduling. Unknown/unconfirmed receipt recovery and real clock/
limiter/transport behavior remain external. Any stronger policy or
runtime-class closure requires separate exact evidence.

## Evidence boundary

The owner/coordinator reports six old-red/fixed-green regressions and 30
neighboring tests on the corrected scratch; those runtime receipts are
separate from this source-only gate. This integration does not relabel or
close any semantic cell, claim all real interleavings, authenticate CI, or
qualify the release. It checks the immutable source-blind coordinate products
and proof reports only.
