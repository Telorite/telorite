# Independent retained-debit contract

This standalone cleanroom model specifies the user-selected rolling-window
retention rule. When a matching scope/family window is disabled, earlier
actually debited events remain eligible for restoration until their old
applicable horizon expires; unrestricted grants in the interval create no
retroactive debit. A new duration can carry an event still live under an
old applicable horizon only when the new window covers its original grant
time. An event expired under every applicable old horizon cannot reappear.
Capacity changes do not create a new window identity.

An event key has its fresh immutable job identifier, original grant time
and weight. Scope/family identity is outside the individual map, including
ordinary global, chat-kind, class global and class chat. Merge retains the
maximum old live horizon on a single key. A detached entry is omitted when
the new active window already covers the old horizon. The finite-support
theorems bound detached map cardinality by distinct previously debited
events rather than configuration churn. An explicit proved no-request
refund removes the exact key from both active and detached maps; terminal
outcomes not proving no-request retain debits until natural expiry.

The 15 independently audited theorems check support, duplicate merge,
strict liveness and new-window coverage, restoration of a same-width live
event, detached horizon preservation, and exact refund/non-resurrection.
The check compares the actual Lean axiom report to a frozen 15-line report.
It does not prove scheduler refinement, Rust storage complexity, scope
routing, wall/monotonic clock conversion, actor wakeup liveness, credit
aggregation across windows or actual runtime outcomes. These remain
separate implementation/runtime/mutation obligations. Model theorem
counts alone close no semantic admission cells.
