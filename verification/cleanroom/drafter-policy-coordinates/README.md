# Independent Drafter F8/F9 coordinate model gate

This source-only gate integrates the frozen independent models in
MODEL-CONTRACT.md, with public declarations/documentation captured in
PUBLIC_CONTRACT_EXCERPTS.txt. POLICY-PROJECTION.md explicitly distinguishes
the coordinator's selected runtime policy from the model's authorization
ceiling and maintenance obligation. The immutable source and generator are
not tailored to production outcomes.

The independent corpus is generated in disposable temporary storage:
504 terminal error/class/certainty/budget/deadline/owner coordinates;
2,924 refresh/deadline/cadence/coalesce/gate coordinates; compact 29-row mock
priority slice; 3,936 literal Lean proofs, 30 audited theorem reports.
GENERATED-SHA256SUMS freezes **all five** independently generated artifacts,
including Corpus.lean. They are not committed. All source inputs and expected
axiom lists are separately hash-checked. The standalone script uses the
existing pinned Lean executable and warnings as errors, without Rust, Cargo,
Nix or network access.

Run from repository root:

```sh
LEAN=/absolute/path/to/lean bash scripts/check_drafter_f8_f9_model.sh
```

The existing independent cleanroom Formal gate invokes this same script
after the composed Drafter model check. Runtime tests, mutation execution,
source refinement and authenticated CI are separate obligations; this is
**model-only, no semantic admission**. No generated corpora, binary,
log or Python cache belongs in this directory.
