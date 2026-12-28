# Independent async contracts (2026-12-28)

Derived from maintainer's specified behavior and prior review reports, without
reading Telorite implementations or tests during derivation. The six reference
protocols explicitly separate request and receipt, local and backend time/ownership,
durable prefix and ACK, operation admission and cancellation, and segment tickets.

- Lease: modeled monotonic logical time; a live local grant is bounded by the current
  backend lease even when a renewal acknowledgement is delivered later. Old epochs
  cannot authorize new execution after reclaim; expiry equality is not live.
  Storage V2 renewal keeps the maximum of the stored deadline and the new
  representable deadline; zero TTL retains a live lease. Release is explicit.
- Durable polling: fetched stream order (not contiguous Telegram IDs); persistence is
  prefix admission; ACK may advance only across admitted items. Retry is neutral.
  Ordinary polling orders distinct fresh IDs before yielding, refuses duplicate
  or stale batches without advancing the watermark, and initial destructive
  drop acknowledges the maximum received ID without regressing.
- Webhook: single registration owner; stopped completion waits for delete completion;
  a queued update is not a completion signal.
- Drafter: local receipt validity is separated from server payload, including lost
  edit response and definite rejection; success must prove requested payload.
- Permit: cancellation before request invocation retires reservation without irrevocable
  budget charge; buffered grant and receipt by worker are distinct.
- Segment: cancel a not-yet-admitted transition without making the source unusable;
  monotonically numbered tickets prevent a stale commit from changing the next segment.

The proofs are against mathematical transitions for arbitrary finite admissible
traces, not full Rust concurrency, process suspension, clocks across hosts,
HTTP behavior, queue fairness, or third-party exactly-once effects. No conjecture
about production correctness follows until independent trace observations are
matched to these transitions. Old concrete counterexamples are negative controls,
not evidence of new product defects.

Freeze the Lean source digest before looking at application source or runtime tests.
