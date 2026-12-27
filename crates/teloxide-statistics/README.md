# telorite-statistics

> **Experimental in the Telorite 0.21 line.** This crate is available for
> evaluation, not covered by a production-stability guarantee. Pin a reviewed
> revision when integrating it and review changes before upgrading.

**A Rust library for computing Telegram community statistics.** Reaction
sentiment, engagement, retention and reputation are computed in memory; SQL,
Telegram requests and message delivery stay in the application.

The opt-in `storage` feature adds backend-neutral persistence over
`telorite-storage` V2 contracts (scoped keys, CAS) without imposing a schema.

[Telorite](https://github.com/Telorite) · [CI](https://github.com/Telorite/telorite/actions/workflows/ci.yml) · [Releases](https://github.com/Telorite/telorite/releases) · [MIT](LICENSE)

## Features

| Feature | Functionality |
|---|---|
| With default features disabled | No modules are enabled |
| `sentiment` | Reaction sentiment (positive/negative/undefined/unknown) with aggregate counts |
| `engagement` | Engagement/answered rates, ChatKeeper-style user segments, retention cohort tables |
| `render` | `t.me/c` message links, `tg://user` mention links, truncation, display names |
| `reputation` | Versioned linear reputation heads over small stable feature vectors |
| `storage` | Stateful ingestion with dedup, author-activity projections, cumulative returns, reaction aggregates/snapshots over telorite-storage (implies `engagement`) |

## Getting started

The default feature is `render`. This example also enables `sentiment`,
`engagement` and `reputation` from the exact published source tag
`statistics-v0.2.0`. The explicit dependency alias
preserves the `teloxide_statistics::` import.

```toml
teloxide_statistics = { package = "telorite-statistics", git = "https://github.com/Telorite/telorite", rev = "f32101e8bab662798100ce1bdf9feb700d7b5c67", features = ["sentiment", "engagement", "reputation"] }
```

Reaction sentiment tables are inspired by ChatKeeper's public
classification but are our own and may differ. Unlisted emoji — including
custom reactions — are `Unknown`, never forced into a sentiment.

Reputation heads are supporting evidence, like the antispam classifier
scores: `sigmoid(dot + intercept)` over caller-computed features in
artifact order. Train heads with `tools/train_reputation.py` on
adjudicated labels; publish weights and methodology, never datasets.

## Development

```sh
cargo fmt --all -- --check
cargo test --all-targets --all-features
cargo clippy --all-targets --all-features -- -D warnings
python3 -m unittest discover -s tools -p 'test_*.py'
```

CI also tests each feature independently.

## License

[MIT](LICENSE).
