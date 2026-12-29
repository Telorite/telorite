# Functional mutation receipts: initial reviewed subset

The first lane contains nine deliberately incorrect local functional variants
for O05, O06, E01, E02, S04, S05 and S06, with source-independent named synthetic
observers. This is a rollout of sensitivity checks, **not an admission
mapping** or the complete 45-cell registry. No external service, live chat or
private data is used. Each case must compile; a compile failure, timed-out
test, wrong test or unrelated assertion does not count.

The CI workflow explicitly checks out the same-repository PR HEAD, separately
binds the GitHub event/merge/workflow revision, and compares the executed
workflow blob to reviewed HEAD. The producer uses one disposable checkout and
one reusable Cargo target. Each phase rebuilds affected product and observer
packages, requires fresh=false on the actual library/product and test
compiler-artifact, records source SHA/diff and binary hashes, then invokes the
exact test executable for baseline, reviewed mutant, and restored source. This
prevents a previously observed false-green when two different worktrees used
a shared Cargo cache and only the test artifact was rebuilt. Ordinary
dependencies are reused; debug information and incremental compilation are
disabled, and the producer removes only its owned scratch. The initially absent
target is created/tagged by Cargo inside an owned private scratch directory.
The producer checks Cargo’s cache signature before and after package cleanup;
it never writes a tag to an existing directory. On Cargo 1.100.1 an already
created empty target may build without a tag, correctly blocking cleanup.

The structural verifier's synthetic controls are not product results. An
authenticated finalizer must compare the exact manifest, workflow, completed
run/current attempt/job/step, and immutable artifact digest against GitHub
before any mutation receipt can be considered for semantic admission. The
reviewed read-only finalizer is `scripts/finalize_semantic_mutation_receipts.py`;
run it against the exact clean checked-out candidate and the completed run ID.
A missing official artifact digest, wrong attempt or unsafe archive is a
blocking result, not a local fallback.
Independent per-cell semantic adequacy, model, proof/external premise,
runtime, and CI evidence remain separately required. No gate is waived and
all open cells continue to reject release admission.

Initial local development evidence includes direct baseline/mutant/restore
observations for S04–S06, explicit every-poll O05/O06 baseline observers,
independent Unicode class+Hangul witnesses (341 class rows and 116,281
raw/prepared pairs), and the edit contract's old-source
red/new-source green observer. The manifest freezes the corresponding exact
assertion text; it must still be executed on the final reviewed source by this
producer and authenticated CI.

For O05/O06 earlier executor probes recorded readiness or successful progress,
not each Pending poll entry. The new synthetic journal observes every poll
entry, both clock observations, the renewal request/commit/reply boundary,
and the same local future’s pause/resume/drop. It does not claim that a remote
effect can be rolled back, or that a cooperatively cancelled future proves
external exactly-once behavior.
