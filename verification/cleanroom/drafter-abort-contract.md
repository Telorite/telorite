# Best-effort edit-preview abort contract

Independent proof scope: arbitrary finite transitions between local address,
payload receipt, saved receipt eligibility, external message existence, and
pending deletion. A success is the typed true response; the model does not
prove Telegram sends a truthful response. Uncertain/cancelled deletion may
already have happened externally, so receipt invalidation must precede the
await, without inventing a replacement send. An explicit subsequent update
after confirmed deletion may start a new message. KeepPreview and absent
address perform no request. The public best-effort abort remains successful
even if cleanup fails; the failure observation is distinct, consumed at most
once. The completion owner and worker must not both apply retry guidance.

| External outcome | Expected address | Receipt eligibility | Failure slot | Runtime note |
| --- | --- | --- | --- | --- |
| Typed success | None | None | None | Explicit reuse sends fresh synthetic ID |
| Definite refusal/no attempt, target still valid | Known | Prior confirmation only | One | No automatic retry |
| Explicit missing target | Known, untrusted | None | One | Do not infer a replacement |
| Unknown delivery | Known, untrusted | None | One | No automatic retry |
| Cancel while awaiting | Known, untrusted | None | None (no response observed) | Invalidate before await |
| KeepPreview | Unchanged | Unchanged | None | No cleanup request |
| No address | None | None | None | No cleanup request |

Runtime adapters: direct plain/rich backend x seven cases, after assertions emit
one row containing mode, case, observed address, observed no-op eligibility,
observed failure slot presence, actual request journal length before explicit
reuse, and observed replacement ID (if any). This excludes actual network,
remote authorization and Tokio all-interleaving proof claims. A separate
recording-limiter test exercises ordinary returned cleanup error vs suppressed
best-effort cleanup error and verifies one logical guidance observation, one
cleanup error observation, unchanged abort result, and no retry. Existing
completion-aware queue ownership remains a distinct integration boundary.

Formal gate: run `python3 scripts/check_drafter_abort_contract.py --formal --lean "$lean_bin"`
in the pinned Formal devshell. It checks all 14 kernel axiom reports, the exact
14 finite model-generated rows, and rejects four deliberately invalid independent
mathematical models. They are NOT production Rust mutations. The existing
Aeneas obligations/negative checks remain mandatory.

Runtime gate: run `python3 scripts/check_drafter_abort_contract.py --self-test`,
then in the existing model-generated async trace step (same compiler lane,
`cargo test ... independent_ -- --nocapture --test-threads=1`) feed the actual
report to `python3 scripts/check_drafter_abort_contract.py --runtime "$report"`.
This checks all 14 postcondition rows exactly once (not only the outer test).
Keep the existing `check_async_protocol_contract.py --runtime` unchanged and
require the separate frozen unit test as well. Rust/Aeneas linkage of the pure
delete-decision transition is qualified separately; these are independent model
and runtime refinement checks, not proof of actual async/network effects.
