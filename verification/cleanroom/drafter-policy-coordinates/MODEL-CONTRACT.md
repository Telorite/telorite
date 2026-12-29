# eea F8/F9 independent terminal authorization and refresh scheduling products

Source-blind, based only on public API declarations/documentation and the
owner/parent-approved task contract. No production Rust method body,
implementation test or real service was inspected or modified.
PUBLIC_CONTRACT_EXCERPTS.txt records exact public excerpts from the frozen
candidate; these are not evidence of actual runtime behavior.

## F8: independent coordinates, feedback is not authorization

Public DrafterErrorDisposition has independent class and DeliveryCertainty.
RetryAfter carries scope/delay, Transient carries retry_safe, while Unknown
explicitly means the request may have been applied. Config
terminal_retry_budget counts additional attempts, terminal_timeout is the
overall operation deadline. Public scheduler documentation says guidance is
owned by the actual matching completed-permit/operation receipt, otherwise
worker-local fallback; capability alone does not establish ownership.

Minimum conservative policy for terminal SegmentCommit and Final:

| Error class | NotAttempted or Rejected | Unknown |
|---|---|---|
| RetryAfter | authorization possible with budget and deadline | never automatic repeat |
| Transient retry_safe=true | authorization possible with budget and deadline | never automatic repeat |
| Transient retry_safe=false | no auto repeat | no auto repeat |
| InvalidPayload / Permanent / Ambiguous | no auto repeat | no auto repeat |

The Unknown prohibition protects potentially already-applied effects.
A separately documented, operation-specific idempotence/retry contract
could justify a different policy, but none is presumed here. Positive
authorization for known non-applied + retry-safe class is the proposed
compatible reading of the class/budget contract, not a proof of actual
scheduler availability. Even internally contradictory class/certainty
coordinates are explored and fail closed for Unknown. InvalidPayload
specifically documents segment source reusability; local terminal state here
ends the *current delivery operation*, not the whole Drafter/source.
No exact public final error variant, cleanup behavior, or acknowledged
result reconstruction inferred from a failed response.

RetryAfter feedback scope/delay is preserved and assigned exactly one
owner (matching actual receipt vs worker local), irrespective of whether
retry authorization is denied for Unknown, budget zero or overall deadline.
A feedback action is not permission to repeat delivery. An authorized next
retry slot is a local allocation, not actual backend request start; actual
attempt requires the separate grant/transfer/start boundary and external
scheduler/transport evidence. The model's allocatedAttempts counter is
not an HTTP call counter.

Lean TerminalRetry proves all-coordinate authorization and feedback
properties, no Unknown repeat, exact budget and deadline denial, ownership,
terminal absorption, conservation of allocated attempts+remaining budget
over arbitrary finite response histories. The abstract fitsDeadline flag is
external evidence that a next attempt can proceed within the original
overall deadline; no implicit deadline reset or wall-clock liveness.

## F9: dirty coalescing and expiring-preview refresh

Public DraftConfig defines coalesce wait after first dirty update, minimum
time between attempts, native refresh interval, request timeout, preview
retry range and disable threshold. DrafterCapabilities has
expires_without_refresh. The public comments do not specify a precedence
rule when a known confirmed expiring preview approaches its maintenance
deadline during a long dirty coalesce. No numeric Telegram TTL, hidden
payload rule, or guarantee that scheduler/transport is always available is
derived.

**Proposed maintenance policy for review** (semantic minimum, not a claim
of an externally guaranteed event spelling):

- Independent eligibility times: dirty = max(coalesceAt,minAt,retryAt);
  maintenance of an existing confirmed expiring preview =
  max(refreshAt,minAt,retryAt). Busy/terminal state is an independent gate.
- Ready worker selects one actionable intent. Once maintenance is due and
  independent gates permit, due refresh outranks dirty coalescing. A long
  future coalesce cannot hide an earlier maintenance wake, and if ordinary
  dirty eligibility and refresh coincide, the selected semantic obligation
  includes maintenance. Never satisfy due confirmation by local no-op or
  dispatch two concurrent requests. A real request that updates the dirty
  preview and is confirmed can satisfy both; no required distinction in
  public observer event spelling.
- If ordinary dirty work is ready *before* maintenance, ordinary preview
  is permitted. If neither candidate actionable, wake at earliest candidate
  eligibility, not arbitrary later coalescing deadline. Minimum cadence,
  retry/backoff, serialized inflight work, terminal state and actual limiter
  admission remain independent constraints; no bypass of those gates.
- Existing confirmed preview is the modeled maintenance anchor. Initial
  absent preview or invalidated/unknown receipt is not silently treated as
  confirmed; unknown-address recovery/refresh policy needs separate contract.
- When dirty revision is not yet coalesced and refresh is due, public docs
  do not specify whether to send latest dirty snapshot or refresh last
  confirmed payload as maintenance. Both can satisfy the minimum maintenance
  obligation if genuine confirmed refresh; choice of payload/current revision
  acknowledgment remains an explicit owner/API decision. Do not mark an
  unrendered dirty revision confirmed. The model returns semantic intent
  RefreshDue, not payload or event spelling. Previous source-blind refresh
  model proved only confirmed response renews confirmation and a due cut
  cannot no-op; this is the scheduling eligibility supplement.

Lean RefreshScheduling proves earlier maintenance wake, symmetric earlier
dirty wake, due+dirty-not-coalesced and due+dirty-ready maintenance intent,
gate preservation, no maintenance without confirmed expiring anchor, and
busy/terminal exclusion. Requests/backoff/clock transitions themselves are
external. Logical wake arithmetic is not Tokio fairness, physical expiry
guarantee, actual invocation or confirmation.

## Complete finite coordinate fixtures

generate.py independently enumerates extensional expectation tables,
not Lean-defined expected output or Rust-derived values.

- terminal-coordinate.jsonl: 504 complete coordinates, commit/finish ×
  7 class/payload variants (two RetryAfter scopes/delays, both transient
  safety flags, three terminal nonretryable classes) × 3 certainty ×
  budgets 0/1/2 × deadline-fit × matching-owner. 168 Unknown rows all deny
  repeat; 144 RetryAfter rows all retain feedback, including 112 denying
  repeat. Expected retry is authorization, allocated_retry_slots_increment
  is local policy allocation; no actual backend invocation count inferred.
  Eight model negative controls have distinct expected differences.
- refresh-coordinate.jsonl: 2,916 complete coordinate rows over expiry
  bool × receipt 3 × dirty bool × phase 3 × four deadline relations
  (past/equal/future), with distinct future times, plus eight explicit
  ordering/post-wake boundaries = 2,924 rows. 52 actionable maintenance
  intents. Eight abstract mutants distinguish coalesce gating mandatory
  maintenance (30 rows), dirty-first semantic label (17), double intent (17),
  ignoring min/retry gates, no-dirty maintenance omission, nonexpiring
  maintenance, and busy/terminal bypass. The dirty-first semantic-label
  difference is not an actual bug if an ordinary genuinely confirmed
  request satisfies the coincident maintenance obligation; public event
  spelling is unprojected.
- runtime-priority-slice.jsonl: 16 exact terminal priority coordinates
  (RetryAfter certainty/owner × commit/finish, exhausted/deadline controls)
  and 13 refresh ordering/gate coordinates selected from full products.
  Intended for next mock adapter; no Rust observations are in this file.
  A mock may provide actual admission and request-start evidence separately;
  must not infer positivity from merely returning a policy decision.

All IDs are stable SHA-256-derived F8-/F9- IDs from canonical input
coordinates. coverage.json records exact products and distinguishability
counts (model negative controls, not Rust mutants). Corpus.lean has literal
expectations from independent Python tables: all 504 F8 decisions AND exact
local response/budget states, all 2,924 F9 decisions, plus four complete
response-history cuts; 3,936 literal checks. Lean 4.35.0 verifies 17 F8
and 13 F9 named theorem reports (standard propext and Quot.sound only
where used), no sorryAx. All literal checks pass with warnings as errors.

Run sh check.sh to regenerate/check Lean. No production Rust refinement,
actual handler or Telegram delivery, timer accuracy, actual scheduler
admission, observer behavior, CI/mutation qualification or release
authorization is asserted. User/owner contract review needed for the
explicit proposed positive authorization and maintenance precedence/payload
choices where public wording does not settle them.
