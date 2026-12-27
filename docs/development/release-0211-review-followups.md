# 0.21.1 review follow-ups

Reviewed base: `f3ee42ae562b83f0042e3cf58d8b6785d8d214d7`. This is a
source-review backlog, not a declaration of test results or release readiness.
Keep changes separate from the current bug-fix release unless the maintainer
approves their compatibility implications.

## Wire and generation

- **Confirmed representation difference, migration required:** `StarAmount.amount`
  is `i32` in core; [Bot API StarAmount](https://core.telegram.org/bots/api#staramount)
  specifies a signed integer, and the current
  [TDLib reference](https://core.telegram.org/tdlib/docs/classtd_1_1td__api_1_1star_amount.html)
  represents the integral part as `int53`. Trace the exact target Bot API 10.5
  server/TDLib revision before changing the binding. Audit `AffiliateInfo.amount`
  (signed refunds) and `StarTransaction.amount` (nonnegative transferred amount)
  independently; do not convert every payment field to the same type.
  The canonical IR already models the differing nanostar constraints. A public
  field-width change also affects constructors, setters and binary persisted
  layouts. Include signed/unsigned boundaries, nested JSON with both number
  representations, CBOR/RON and explicitly versioned old/new binary fixtures.
- **Documented link coverage gap, exact oracle pending:** official
  [dialog IDs](https://core.telegram.org/api/bots/ids) distinguish ordinary
  channels (bare IDs 1–997852516352) from monoforums (1002147483649–3000000000000).
  The [link specification](https://core.telegram.org/api/links#monoforum-links)
  uses normal message links for monoforum messages. The current URL leaf's
  private-message parser/builders accept the older channel range only. Trace
  the pinned TDLib parser and add ordinary/monoforum range, gap, marked/bare,
  parse/build and scheme-variant coverage before changing acceptance. Do not
  conflate direct-message `TopicId(i64)` (up to 52 documented bits) with forum
  `ThreadId(MessageId)`. `StoryId(u64)` also has a broader representational
  range than the URL leaf's positive `i32` story IDs; determine the actual
  target protocol domain rather than widening or narrowing either type by
  inference. Keep deliberate permissive wire decoding separate from URL policy.
- **Pinned generator follow-up:** the in-crate comparison generator's historical
  GetFile documentation adaptation did not match the camelCase method name.
  Correct the documentation/link rule in the authoritative tba-schema backend
  and independent comparison path together, with exact target/text/link checks.
  Review the immutable backend revision before updating both pins
  (`tools/tba-full-codegen/run.sh` and `tools/tba-backend-parity/Cargo.toml`/
  lockfile). Use the existing stage/check commands, deterministic clean
  regeneration, parity tests and rustdoc. Do not hand-edit generated files or
  move baselines to conceal changes.

## Runtime and storage policy

- **Outbox (design decision):** the delivery-attempt budget begins immediately
  before execution; scheduler acquisition retries do not consume it.
  `claim_count` includes reclaimed leases and is not an acquisition-failure
  counter. A bounded acquisition/deadline policy needs explicit opt-in,
  durable accounting and terminal outcome semantics; retain the current
  default. Generic store renewal errors do not distinguish definite lease
  loss from uncertain outcomes. Any recovery policy needs typed, authoritative
  renewal results, fencing, and uncertainty handling without blindly continuing
  or retrying external effects. Persisted wall-clock deadlines and monotonic
  scheduling are distinct. Qualify boundary/clock tests and synthetic
  cancellation/disposition tests under the documented at-least-once contract.
- **InMem V2 (documented contract):** `InMemTx` takes a whole-store snapshot
  and commits only if the global generation is unchanged. Intervening mutations
  can conflict even on disjoint keys; this is intentionally coarse, not a
  demonstrated regression. A separately approved key-granular optimistic
  variant requires read/write/lease conflict rules, scan consistency, rollback,
  version-token and unchanged-default compatibility coverage.
- **Dispatcher (design decision):** opt-in update accounting bounds admitted
  queued/running updates, not idle per-key workers, listener buffers or total
  memory. Idle cleanup is a high-water-mark heuristic. An opt-in retained
  worker limit or idle TTL must preserve per-key FIFO, admission/backpressure,
  shutdown, failure reporting and cancellation; qualify with deterministic
  high-cardinality and quiescence cases before changing defaults.

## Evidence gaps

- Passport's RON flatten round-trip remains explicitly ignored and its known
  decode failure is pinned by an ordinary negative test (BC-021-30).
  Treat a future fix as a wire-compatibility change across variants and
  persisted archives; do not drop the exclusion until qualified.
- The shutdown Loom pilot is an opt-in custom-cfg filtered suite; Kani is a
  standalone positive suite with a separate expected-failure negative control.
  Record tool versions, bounds and exact-head results when executed. Neither
  is automatically implied by workspace Rust tests or replaces required Lean.
- Fixed-seed differential properties intentionally need no persisted failing
  seed; random properties should retain sanitized minimized reproducers,
  deterministic replay seeds and exact test configuration when they fail.
  Preserve corpus privacy. The URL mutation jobs remain report-oriented/
  advisory until a qualified baseline and budget support a gating policy.
- Distinguish isolated library-feature compile checks from real backend tests;
  keep SQLite/PG Rustls and standalone SQLx feature graphs separate from the
  native-TLS `full` test suite. Check package file lists and actual distributed
  archives independently. See [validation](testing.md) and
  [compatibility](compatibility.md) for the existing gates.
