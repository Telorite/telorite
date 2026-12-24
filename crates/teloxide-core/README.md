# telorite-core

The asynchronous Telegram Bot API client behind [Telorite]. It uses
[`tokio`] and supports [Telegram Bot API] 10.5.

The installation example targets 0.17.1; check [crates.io](https://crates.io/crates/telorite-core)
for version availability. The explicit alias preserves `teloxide_core::` imports.

```toml
teloxide_core = { package = "telorite-core", version = "0.17.1" }
```
_Compiler support: requires rustc 1.94+_.

The 10.5 delta adds bot settings and the full bot-info response, write-access
events for owner-invited users and arbitrary blocks in expandable quotations.
See the [official-source audit](https://github.com/Telorite/telorite/blob/next/docs/bot-api-10.5/README.md) for the
coverage checklist. The preceding 10.4 audit is available at
[`docs/bot-api-10.4`](https://github.com/Telorite/telorite/blob/next/docs/bot-api-10.4/README.md).

The current development line exposes Telegram Bot API 10.5, including rich-message
buttons and document blocks, expandable quotations, compact tables, ephemeral
message parameters and editing methods, native draft Stop controls, disabled
buttons, force-reply flags, stopped-generation updates and new service
messages. See the repository's
[`MIGRATION_GUIDE.md`](https://github.com/Telorite/telorite/blob/next/MIGRATION_GUIDE.md) for upgrade notes.

Core 0.17.0 introduced a checked UTF-16 entity
offset map and strict entity parsing with indexed diagnostics. The existing
best-effort parser remains available. See the
[0.21.1 release notes](https://github.com/Telorite/telorite/blob/master/docs/releases/0.21.1.md)
for payment-query and managed-bot validation fixes in core 0.17.1.

[Telorite]: https://github.com/Telorite/telorite
[Telegram Bot API]: https://core.telegram.org/bots/api
[`tokio`]: https://tokio.rs
