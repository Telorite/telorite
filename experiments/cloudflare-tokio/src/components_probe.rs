//! Runtime component probes, ported from #818 without changing public Send
//! bounds. Only local controlled fixture transports are used by the caller.
use std::{fmt, num::NonZeroU32, time::Duration};
use teloxide::{
    adaptors::{throttle::Limits, throttle_compat::ThrottleCompat},
    outbound::{
        AgingPolicy, OutboundChatKey, OutboundClass, OutboundCompletion, OutboundLimits,
        OutboundMetadata, OutboundPriority, OutboundQueue, OutboundScope, OutboundSettings,
        WindowLimit,
    },
    prelude::*,
    requests::Request as _,
};
use worker::{Error, Response, Result};

fn rust_err(error: impl fmt::Display) -> Error {
    Error::RustError(error.to_string())
}
fn json_response(value: serde_json::Value, ok: bool) -> Result<Response> {
    Response::from_json(&value)
        .map(|response| if ok { response } else { response.with_status(500) })
}

/// Direct queue probe: `OutboundQueue::new` (the pollable actor, not
/// `new_spawn`), spawned with `spawn_local` inside a `LocalSet`. A
/// capacity-1 / 500 ms global window makes the second grant wait for the
/// window to free, which proves the actor's timer wakeup ran.
pub async fn outbound() -> Result<Response> {
    let settings = OutboundSettings {
        limits: OutboundLimits {
            global: vec![WindowLimit::new(1, Duration::from_millis(500))],
            chat: Vec::new(),
        },
        queue_capacity: 8,
        aging: AgingPolicy { quantum: Duration::from_secs(1), max_boost: u8::MAX },
    };
    let metadata = OutboundMetadata {
        scope: OutboundScope::Chat(OutboundChatKey::id(42)),
        class: OutboundClass::new(7),
        priority: OutboundPriority::NORMAL,
        weight: NonZeroU32::new(1).unwrap(),
    };
    let local_set = tokio::task::LocalSet::new();
    let run = local_set.run_until(async move {
        let (queue, actor) = OutboundQueue::new(settings).map_err(rust_err)?;
        let actor_handle = tokio::task::spawn_local(actor);
        let handle = queue.handle().clone();
        drop(queue);

        let first = tokio::time::timeout(Duration::from_secs(3), handle.acquire(metadata.clone()))
            .await
            .map_err(|_| Error::RustError("first outbound acquire timed out".into()))?
            .map_err(rust_err)?;
        let in_flight_after_grant = handle
            .snapshot()
            .await
            .ok_or_else(|| Error::RustError("outbound snapshot unavailable".into()))?
            .in_flight;
        first.complete(OutboundCompletion::Success);

        let second_started = tokio::time::Instant::now();
        let second_acquire = handle.acquire(metadata);
        tokio::pin!(second_acquire);
        if tokio::time::timeout(Duration::from_millis(50), &mut second_acquire).await.is_ok() {
            return Err(Error::RustError("second outbound acquire bypassed full window".into()));
        }
        let second = tokio::time::timeout(Duration::from_secs(3), &mut second_acquire)
            .await
            .map_err(|_| Error::RustError("second outbound acquire timed out".into()))?
            .map_err(rust_err)?;
        let second_wait_ms = second_started.elapsed().as_millis() as u64;
        second.complete(OutboundCompletion::Success);

        let snapshot_after_complete = handle
            .snapshot()
            .await
            .ok_or_else(|| Error::RustError("outbound snapshot unavailable".into()))?;
        handle.shutdown();
        let actor_exited =
            matches!(tokio::time::timeout(Duration::from_secs(2), actor_handle).await, Ok(Ok(())));
        Ok::<_, Error>((
            in_flight_after_grant,
            second_wait_ms,
            snapshot_after_complete.in_flight,
            actor_exited,
        ))
    });
    let (in_flight_after_grant, second_wait_ms, in_flight_after_complete, actor_exited) =
        tokio::time::timeout(Duration::from_secs(10), run)
            .await
            .map_err(|_| Error::RustError("outbound probe timed out".into()))??;
    let ok = in_flight_after_grant == 1
        && in_flight_after_complete == 0
        && second_wait_ms >= 50
        && actor_exited;
    json_response(
        serde_json::json!({
            "component": "outbound",
            "api": "OutboundQueue::new (pollable actor, spawn_local)",
            "granted": true,
            "in_flight_after_grant": in_flight_after_grant,
            "second_granted_after_window": second_wait_ms >= 50,
            "second_wait_ms": second_wait_ms,
            "in_flight_after_complete": in_flight_after_complete,
            "actor_exited": actor_exited,
            "window": { "capacity": 1, "window_ms": 500 },
        }),
        ok,
    )
}

// ---------------------------------------------------------------------------
// 3. Throttle runtime (ThrottleCompat over Bot against the fixture origin)
// ---------------------------------------------------------------------------

/// `ThrottleCompat::new` returns the wrapper plus the outbound actor
/// future; the actor is `spawn_local`-driven and the wrapped
/// `send_message` runs against `https://telorite-probe.invalid`, which the
/// probe script's outbound fixture answers like `bot_probe`.
pub async fn throttle() -> Result<Response> {
    let local_set = tokio::task::LocalSet::new();
    let run = local_set.run_until(async {
        let bot =
            Bot::new("component-fixture").set_api_url("https://telorite-probe.invalid".parse()?);
        let limits = Limits {
            messages_per_sec_chat: 30,
            messages_per_min_chat: 600,
            messages_per_min_channel_or_supergroup: 600,
            messages_per_sec_overall: 30,
        };
        let (wrapper, actor) = ThrottleCompat::new(bot, limits);
        let actor_handle = tokio::task::spawn_local(actor);
        let roundtrip = wrapper.limits().await;
        let sent = tokio::time::timeout(
            Duration::from_secs(5),
            wrapper.send_message("throttle-pong").chat_id(ChatId(42)).send(),
        )
        .await
        .map_err(|_| Error::RustError("throttled send timed out".into()))?
        .map_err(rust_err)?;
        let (message_id, chat_id) = (sent.id.0, sent.chat.id.0);
        drop(wrapper);
        let actor_exited =
            matches!(tokio::time::timeout(Duration::from_secs(2), actor_handle).await, Ok(Ok(())));
        Ok::<_, Error>((
            roundtrip.messages_per_sec_chat,
            roundtrip.messages_per_min_chat,
            roundtrip.messages_per_min_channel_or_supergroup,
            roundtrip.messages_per_sec_overall,
            message_id,
            chat_id,
            actor_exited,
        ))
    });
    let (
        per_sec_chat,
        per_min_chat,
        per_min_channel,
        per_sec_overall,
        message_id,
        chat_id,
        actor_exited,
    ) = tokio::time::timeout(Duration::from_secs(10), run)
        .await
        .map_err(|_| Error::RustError("throttle probe timed out".into()))??;
    let ok = message_id == 73 && chat_id == 42 && actor_exited;
    json_response(
        serde_json::json!({
            "component": "throttle",
            "api": "ThrottleCompat::new + spawn_local actor over Bot fixture origin",
            "sent": true,
            "message_id": message_id,
            "chat_id": chat_id,
            "limits_roundtrip": {
                "messages_per_sec_chat": per_sec_chat,
                "messages_per_min_chat": per_min_chat,
                "messages_per_min_channel_or_supergroup": per_min_channel,
                "messages_per_sec_overall": per_sec_overall,
            },
            "actor_exited": actor_exited,
            "also_covers_outbound": true,
        }),
        ok,
    )
}
