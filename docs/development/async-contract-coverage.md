# Async contract coverage and release review

A passing named regression is evidence for its observed boundary, not for every
reachable interleaving. The 0.21.2 review found ordinary lifecycle errors despite
passing previous CI and pure-policy proofs.

## Why earlier gates missed classes

- A preview confirmation test did not combine scheduler context capability,
  a returned permit, a request deadline and terminal retry classification.
  Test admission, transfer, actual backend entry and completion separately.
- Cleanup tests did not distinguish an unused grant, a rejected admission
  and an actual started request; a request deadline is not a backend error
  before that request begins. Observe both the terminal result and permit ledger.
- Segment generation tests used automatic identifiers and one handle only.
  Include explicit initial identifiers, generation continuity and multiple handles.
- Independent state models originally concentrated on isolated decisions.
  Represent composed state, reachable transitions, adjacent cuts and conflict
  families, then compare actual observable behavior across supported adapters.

## Evidence layers

1. Source-independent documented contract and a fixed, reproducible witness inventory.
2. Bounded reachable-state enumeration and Lean projection theorems; these do
   not establish full refinement of Rust async code or external service effects.
3. Actual mock observations: public results, backend entries, typed
   acquisition outcomes, queue transitions and completion records. Match exact
   declared fields and exact case IDs, not just test counts.
4. Negative controls: the CI parser must reject missing, duplicate, foreign
   or skipped observations. Functional regression controls must independently
   fail for the intended assertion and pass after restoration. A compilation
   failure, timeout or wrong assertion is not a semantic receipt.
5. Exact candidate CI artifacts and independent source review before release.

The local composed suite includes 48 public Drafter, 85 terminal-cleanup,
96 Scheduler, 9 Outbox, 112 Scheduler accounting, 64 InMemoryOutboxStore
lifecycle and 24 controlled preview/refresh traces. The independent cleanroom
model explores additional bounded histories. Counts describe observed
projections, not all async states or all storage backends.

## Oracle corrections are separate from product fixes

Retain failed evidence when an independent expectation turns out to exceed
public semantics. A repeated flush of an already delivered revision does not
require a new request. An in-memory store may retire an exhausted record before
issuing another claim, as in the released independent store contract; this
should not be generalized into a universal storage implementation rule.
A pre-request limiter refusal is not automatically a classified backend error.
Version the applicable contract and fixture rather than deriving the expected
result from a fresh failing implementation. Keep four unsupported recovery
suffixes open until their public timing and error policy is specified.

A new fixture or model reduces a gap but does not close it alone. The class
registry records remaining admission obligations; the release candidate is
not qualified by local trace counts or Lean theorem counts in isolation.
