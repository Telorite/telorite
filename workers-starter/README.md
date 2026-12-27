# Telorite Workers webhook starter (candidate)

Standalone Emscripten/Workerd example based on the source in #818. It is not
a published crate or a hosted deployment. The local runtime probe and final
release gates must pass on the reconciled source.

The starter serves only `POST /webhook`. Configure `TELEGRAM_BOT_TOKEN` and
`WEBHOOK_SECRET` as Worker secrets; the latter must match Telegram's registered
webhook secret. Missing or empty configuration rejects deliveries. The body
is bounded to 64 KiB, and only single-update deliveries are supported. Any
message receives `pong`; callbacks are acknowledged. The Durable Object uses
SQLite `insert_if_absent` to claim an update before dispatch.

**At-most-once, not exactly-once:** once claimed, failed dispatch is reported
as 502 but retries are considered duplicates. A real application must choose
its own durable admitted-work/recovery policy. This example does not resume
an interrupted handler. Receipts are kept indefinitely in one DO: a hosted
application needs a reviewed retention and sharding policy. No D1 or
caller-controlled DO transaction support is implied.

## Local-only verification

From the repository root, use the existing pinned experimental tooling:

```sh
(cd experiments/cloudflare-tokio && bash setup-workers.sh && npm ci --ignore-scripts --no-audit --no-fund)
bash workers-starter/build-starter.sh
MINIFLARE_ROOT="$PWD/experiments/cloudflare-tokio" node workers-starter/probe-starter.cjs workers-starter/build/index.js
```

Use a temporary directory on a volume with enough space if the default `/tmp`
is limited. The probe uses Miniflare and synthetic Bot API responses rather
than real Telegram credentials or hosted networking. It checks wrong/missing
secrets, one send per update, duplicate/concurrent delivery, persistence across
restart, invalid batch/path and failure-after-claim behavior.

Both starter and experiment use `telorite::dptree` through the same facade
package identity (the `teloxide` dependency alias preserves the Rust import).
Do not copy the experimental runtime patches into the normal workspace.
