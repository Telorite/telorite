# Telorite

**A Rust framework for Telegram bots, based on [Teloxide](https://github.com/teloxide/teloxide).**

Start with one async handler. As your bot grows, compose typed routing,
persistent state and outbound scheduling instead of rewriting how it receives
updates and sends replies.

[Quick start](#quick-start) · [Bot guide](https://github.com/Telorite/telorite/blob/next/docs/BOT_GUIDE.md) · [Examples](https://github.com/Telorite/telorite/tree/next/crates/teloxide/examples) · [Bot API 10.5 audit](https://github.com/Telorite/telorite/blob/next/docs/bot-api-10.5/README.md) · [Русский](https://github.com/Telorite/telorite/blob/next/README.ru.md)

## What's new in 0.21

Telorite 0.21.0 is published on crates.io. The quick start uses that stable
release line. See the [0.21.0 release plan](docs/releases/0.21.0.md) and the
[0.21.1 draft](docs/releases/0.21.1.md) for the next compatible update.
The candidate adds opt-in event operations and durable polling admission,
payment and managed-bot validation fixes, and prepares dptree hot reload.
The new versions are not yet published; the installation example remains 0.21.0.

| Area | What's new |
| --- | --- |
| **Telegram Bot API 10.5** | Typed requests and updates for the new API surface: bot settings, rich messages and inline rich results, draft Stop and ephemeral edits. HTML widgets, shared widgets, guest queries and TON/Stars support are documented in the API guides. The [10.5 audit](https://github.com/Telorite/telorite/blob/next/docs/bot-api-10.5/README.md) records what is covered and where the contracts differ. |
| **Dispatcher and dptree** | Uses `telorite-dptree` 0.6.0; the Rust import remains `dptree`. Adds checked dispatcher and polling configuration, opt-in typed reply routing and command cleanup, and explicit Axum webhook update subscriptions. Fixes polling offset, cancellation and shutdown behavior. |
| **Outgoing messages** | Opt-in outbound scheduling and Outbox, safer budget and lease handling, and text or rich Drafter previews. An accepted preview without a usable message ID is not treated as an editable message or automatically sent again. Multipart attachments keep distinct part names; ambiguous API errors do not authorize a retry. |
| **State and persistence** | Dialogue backends live in `telorite-storage`; atomic initialization is opt-in. Storage V2 provides scoped keys, versioned compare-and-set, transactions and fenced leases, with InMem, SQLite, PostgreSQL and optional Turso backends. Redis remains available for dialogues. Check existing SQLite paths and versioned binary dialogue state before migration. |
| **Text and links** | Checked UTF-16 offsets and entity parsing, improved HTML/MarkdownV2 and rich rendering, and `telorite-url` for Telegram links, deep links and text extraction. Unknown entity data can be archived without being accepted for sending. |
| **Wire compatibility and fixes** | Preserves replies on typed Invoice and Dice messages, retains unfamiliar update and poll tags for archival paths, and aligns Passport discriminators, payment amounts, media payloads and file metadata with their respective contracts. See the changelog for the fixes included in 0.21.0. |
| **Dates and durations** | Public Bot API timestamps and moderation expiries now use Jiff 1. Unix-second wire fields and their zero sentinels keep their format; applications that construct dates or store raw Chrono types should follow the migration guide. |
| **Packages and platforms** | The facade is now `telorite`; support crates are `telorite-*`. Rust 1.94 or newer. Linux is Tier 1; macOS, Windows, FreeBSD and WASM are Tier 2. Workerd covers selected scenarios, not full native runtime parity. Statistics is experimental. |

[Full changelog](https://github.com/Telorite/telorite/blob/next/CHANGELOG.md) · [Core changelog](https://github.com/Telorite/telorite/blob/next/crates/teloxide-core/CHANGELOG.md) · [Migration guide](https://github.com/Telorite/telorite/blob/next/MIGRATION_GUIDE.md)

## Quick start

Create a bot with [@BotFather](https://t.me/BotFather), then run `cargo new my_bot`.
Telorite requires Rust **1.94 or newer**. Add the dependencies below to your new project:

```toml
[dependencies]
telorite = { version = "0.21.0" }
tokio = { version = "1.39", features = ["macros", "rt-multi-thread"] }
```

Put this in `src/main.rs`. Send the bot a message and it will send an animated die to the same chat.

```rust,no_run
use telorite::prelude::*;

#[tokio::main]
async fn main() {
    telorite::repl(Bot::from_env(), |bot: Bot, msg: Message| async move {
        bot.send_dice(msg.chat.id).await?;
        Ok(())
    })
    .await;
}
```

Set `TELOXIDE_TOKEN` in your environment, then run `cargo run`. Keep your
token out of source control. The [bot guide](https://github.com/Telorite/telorite/blob/next/docs/BOT_GUIDE.md#getting-started)
has setup instructions for Linux, macOS and Windows.

This installs `telorite` from crates.io. The upstream `teloxide` package is a
different distribution. Keep `Cargo.lock` to reproduce your dependency set.

## What you can build with it

- **Telegram Bot API 10.5.** Typed requests and updates, with the [API audit](https://github.com/Telorite/telorite/blob/next/docs/bot-api-10.5/README.md) documenting coverage and differences.
- **Composable dispatch.** Use polling or webhooks, route updates through [dptree](https://github.com/Telorite/telorite/blob/next/DPTREE_GUIDE.md), and add [typed commands](https://github.com/Telorite/telorite/blob/next/docs/BOT_GUIDE.md#commands) with the `macros` feature.
- **Explicit outbound scheduling.** Use an [`OutboundQueue`](https://github.com/Telorite/telorite/blob/next/docs/OUTBOUND_SCHEDULER.md) to share rate-limit budgets across requesters. Ordinary `Bot` requests do not opt in automatically.
- **Rich text and draft replies.** Opt into the [HTML and Markdown rendering pipeline](https://github.com/Telorite/telorite/blob/next/docs/RICH_TEXT.md) or [asynchronous draft delivery](https://github.com/Telorite/telorite/blob/next/docs/BOT_GUIDE.md#optional-runtime-features) when you need them.

### Dialogues management

[Dialogue storage](https://github.com/Telorite/telorite/blob/next/docs/BOT_GUIDE.md#dialogues-management) keeps a conversation's state
between updates. [Storage V2](https://github.com/Telorite/telorite/tree/next/crates/teloxide-storage) is
a separate scoped KV API for application state, with conditional writes and
leases. The [statistics crate](https://github.com/Telorite/telorite/tree/next/crates/teloxide-statistics)
is experimental in 0.21.

## Platforms and releases

**Linux is Tier 1.** macOS, Windows, FreeBSD and WASM are Tier 2, with
[release-only platform checks](https://github.com/Telorite/telorite/blob/next/docs/development/release.md#required-release-platform-checks).
The [Workers experiment](https://github.com/Telorite/telorite/tree/next/experiments/cloudflare-tokio)
runs selected scenarios in Workerd. Plain WASM has separate runtime controls;
neither establishes full native Dispatcher parity.

[Releases](https://github.com/Telorite/telorite/releases) · [Migration guide](https://github.com/Telorite/telorite/blob/next/MIGRATION_GUIDE.md) · [Package names and aliases](https://github.com/Telorite/telorite/blob/next/docs/releases/telorite-packaging.md)

## Community

Telorite builds on the work of the [Teloxide project](https://github.com/teloxide/teloxide)
and its contributors. We welcome contributions in English and Russian.

[Contributing](https://github.com/Telorite/telorite/blob/next/CONTRIBUTING.md) · [Support](https://github.com/Telorite/telorite/blob/next/SUPPORT.md) · [Security](https://github.com/Telorite/telorite/security/policy) · [MIT license](https://github.com/Telorite/telorite/blob/next/LICENSE)
