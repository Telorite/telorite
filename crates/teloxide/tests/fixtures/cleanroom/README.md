# Independently generated runtime fixture projections

All rows are synthetic and contain no real chat data. They were frozen before running the production adapter. See `verification/cleanroom/README.md` for source provenance and boundaries. These fixtures deliberately compare the documented public projection, not unimplemented wire kinds or full Unicode casefold policy.

- `telegram.jsonl`: original 102 independent fixture rows (SHA256 `925df7c168165e8f99c3d3ae26c2a93bc44a2fd5161eaaf7391dc6c5e87c9d33`). Each row has an ID, input Telegram update and independent expected identity fields. V1 unsupported events are explicitly tested as such, not skipped silently. No fake user IDs are inferred from sender-chat. Self-reply retains observable `target` but `reply_other`/interaction remain false/None, as approved by the maintainer. On all 42 supported edit rows the observed original author (not a separately observed editor) is projected as actor, the reply target and independent distinct-user relation are retained, and no new interaction is emitted. This public projection decision was approved on 2026-12-29 and does not change the frozen fixture or its independent editor field.
- `unicode.jsonl`: lossless compact projection of the 56,025 independent input and normative relation rows generated from the Unicode 17.0 data (Perl Unicode::Normalize and Unicode::UCD 17.0.0). Each line is `[case_id, texts, canonically_equivalent_index_pairs, raw_pattern_or_null, raw_haystack_or_null]`. It preserves every input and canonical-equivalence pair; exact full-fold keys and optional literal-profile expectations are intentionally not asserted against the separately documented application profile. Assertions check idempotence, canonical equivalence and raw/prepared agreement, including rejection. Unicode data-derived fixtures are distributed under the accompanying `UNICODE-LICENSE.txt` (Unicode License V3); see https://www.unicode.org/license.txt. Input-only stream SHA `12de598d63b43abef0d7453e67d464b67293bc3f860e3e999a5f3728d9a7ed2b`; relation stream SHA `ff83477323d0657e1ef5500451879be03a999ead5f214033114f0f9c5611a2cc`; compact fixture SHA `40a01dba8a641aa11a9eacd0148f5299a23da97e10f37cd519fd98b74b8feb12`.
- `outbound.jsonl`: 488 source-blind local runtime scenarios over capacity, weight, unequal deadlines, public NoRequest refund, conservative drop, serial lane and in-memory fencing (SHA `234ef199247b4b3853259ca5de32175f681a18a4dd2f362e9ec3d48ee4da7adf`). The actor auto-grants; this compatible runtime matrix is not a replay of every manually dispatched abstract model trace.
- `webhook.tsv`: six exact action sequences (SHA `17fb6c7592290c131bb4b3db4d1758c74607751960bc9ea2fbfe2f186e4f09f2`); purely in-memory Router::oneshot, no sockets, live Telegram, remote registration or credentials. Public runtime observations are checked against independent invariants, not a captured implementation trace.

The full independently frozen corpus and detailed local mutation/qualification results were separately recorded in the maintainer's handoff. These selected public test projections are committed for deterministic native CI; all fixture expectations come from the independent specification or documented public interface, not observations of the current code. Generated cases may exceed the current semantics; any change to these expectations needs a separate independently justified contract revision.

- unicode18-marks.tsv: independent projection of every Unicode 18
  General_Category Mn/Mc/Me scalar (2,580, of which 1,390 Alphabetic).
  NFKC singleton destinations come from UAX #15 NormalizationTest (all
  remain marks; none change under lowercase; base q cannot compose).
  Inputs and expected attached output are independent of Telorite and
  the dependency under test. Regenerate with
  python3 scripts/generate_unicode18_mark_fixture.py DerivedGeneralCategory.txt DerivedCoreProperties.txt NormalizationTest.txt.
  Source URLs:
  <https://www.unicode.org/Public/18.0.0/ucd/extracted/DerivedGeneralCategory.txt>,
  <https://www.unicode.org/Public/18.0.0/ucd/DerivedCoreProperties.txt>,
  <https://www.unicode.org/Public/18.0.0/ucd/NormalizationTest.txt>.
  The generator enforces their exact SHA-256 digests and row counts; projection
  SHA-256 50a445f50f3b45659706dbd8c411d1cc4fe63f064ade424ff57ffb070abbe4e6. Distributed under
  accompanying UNICODE-LICENSE.txt. Same public runtime test runs on
  the workspace lock and isolated consumer pinned to the dependency floor.

- Unicode 18 unassigned scalar ranges: independently extracted from the same
  pinned DerivedGeneralCategory.txt (Cn, 801,723 scalars), fixture
  SHA-256 50d12d3a8cdf8dd3dd24e0a682bca43d0bfea44617010da45d66be8a81e041e8. Future Rust-only
  Alphabetic classifications are rejected when the normalization version
  still regards the scalar as unassigned. This is a versioned boundary,
  not a claim that different compilers have identical text mappings.
  Regenerate with the same generator and the --unassigned flag.

`cleanup-feedback-ownership.tsv` is the independently specified 60-row cleanup
feedback owner and public result matrix. Every row is checked against synthetic
custom-backend runtime observations; no external service is contacted.

- semantic-e02-class-traces.tsv: a lossless, independently modeled class-trace projection from the 341-row frozen source-blind corpus (original SHA256 `d5d772fe72530df4d6c50300fc44fc012cd0b7e01de2a59a2cd4e772660e7252`). Empty sequences are encoded as `_` to avoid trailing TAB lines; decoding preserves every row and order. The projection SHA256 is `86084b78eee8dfe3a7dd16ec6f70920c01e0240b5510e7acbb9768ca5c2409a1`. Public runtime tests check 116,281 class-representative raw and prepared pairs plus the independent Hangul recomposition witness; class projection is not a full Unicode scalar proof.
