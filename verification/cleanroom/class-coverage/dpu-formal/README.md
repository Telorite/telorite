# Drafter composed v2 independent model gate

This is **model-only** evidence. It does not close any runtime semantic cell,
qualify a candidate, authenticate CI, or establish Rust refinement. The
existing public DPU runtime-class gate remains separate. It reuses the already
reviewed `../dpu-regeneration/model.py` and `public.py` byte-for-byte, rather
than introducing a second copy of the public oracle.

`MODEL-CONTRACT.md` records the source-blind contract, finite bounds, exact
class census, external assumptions and proposed ordinary fallback premise.
`PUBLIC_CONTRACT.txt` records the relevant public trait documentation excerpts.
The generated graph corpora are deliberately absent from the repository.
The independently frozen byte hashes (including deterministic gzip streams)
are in GENERATED-SHA256SUMS. A generator, compression or environment drift
must fail closed; do not silently rebaseline the expected fixture or report.
The frozen standalone v2 result had 61,484 base states / 194,680 valid edges,
14,477 selected class witnesses, 41 negative conflict witnesses, and 4,649
extension states / 15,009 valid edges / 6,149 extension class witnesses.
Kernel proofs cover the 233 unique projected base-edge rows; the independent
handoff proof checks 31 literal witnesses. This is bounded abstract evidence
only; actual controlled handoff/admission races, terminal class re-evaluation,
native generation behavior, observer delivery and all real interleavings
remain **open runtime obligations**.

Run from repository root with the pinned Lean executable:

```sh
LEAN=/absolute/path/to/lean bash scripts/check_drafter_composed_model.sh
```

The existing independent cleanroom Formal gate invokes this script using
the same pinned Lean executable as other cleanroom checks. Only explicit
reviewed sources are copied into a disposable temp directory. The script
generates all eight artifacts, verifies exact independently frozen hashes,
recomputes expected selected cuts and class bindings, and checks both Lean
axiom report lists with warnings as errors. No Cargo, Nix or network access
is required by the standalone script. Source, generated and proof hashes
are independent from ordinary runtime-observer admission. No generated
fixture, binary, log, or Python cache is stored in this source directory.
