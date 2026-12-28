//! Asynchronous, latest-wins delivery of temporary previews and permanent
//! results.
//!
//! A [`DraftSink`] is intentionally synchronous: it only updates local state
//! and wakes a Tokio worker. Network requests, throttling and lifecycle
//! transitions belong to the owning [`Drafter`].
//!
//! Standard Telegram backends are available through [`TelegramDrafter`]. Pass
//! one [`InProcessRateLimiter`] instance to all drafters that share a bot
//! token, or create one [`DrafterOutboundLimiter`] per Drafter over a shared
//! [`teloxide_core::outbound::OutboundQueue`]. The `*_with_observer`
//! constructors expose lifecycle events without recording preview payloads or
//! user text; enabling the `tracing` feature installs the payload-free tracing
//! observer by default.
//!
//! Built-in accumulator and preview-clone unwinds close the source and stop
//! its worker; an already acknowledged commit remains acknowledged, but its
//! failed segment reset cannot reopen the producer. In-flight external effects
//! remain uncertain on cancellation, and no retry is implied. Source callbacks
//! must not re-enter the source or block indefinitely; aborting panics and
//! arbitrary panicking user destructors are outside this containment contract.
//!
//! For addressed edit-in-place messages, a lost edit response invalidates
//! the cached confirmation but retains the address. A later acknowledged
//! edit may restore the payload. Telegram's `MessageNotModified` confirms
//! the requested content without returning a new message object: when no
//! matching response is available, `AcknowledgedWithoutOutput` carries the
//! message ID. A committed segment still rotates and a finished draft still
//! closes; neither result invites another send. The old backend methods
//! requiring a full `Message` return the existing `MessageNotModified` error;
//! use `commit_segment_outcome` or `finish_outcome` for the precise outcome.
//!
//! Distributed rate limiting, persistence/recovery, automatic native-to-edit
//! fallback, rich pagination and automatic semantic segment splitting are
//! intentionally outside this local runtime's MVP boundary.

mod backend;
mod config;
mod confirmation_policy;
mod error;
mod limiter;
mod machine;
mod observer;
mod outbound;
mod preview_address_policy;
mod preview_failure_policy;
mod source;
mod telegram;

pub use backend::{
    CleanupFailure, DraftId, DrafterBackend, DrafterCapabilities, DrafterGeneration, DrafterMode,
    DrafterTerminalOutcome, PreviewAck, PreviewOutcome,
};
pub use config::{DraftConfig, DraftSchedule};
pub use error::{
    DeliveryCertainty, DraftAbortError, DraftCommitError, DraftConfigError, DraftFinishError,
    DraftFlushError, DraftPushError, DraftRevision, DraftStartError, DrafterErrorClass,
    DrafterErrorDisposition, DrafterOperation,
};
pub use limiter::{
    DrafterAcquireError, DrafterPermit, DrafterPermitCompletion, DrafterPriority,
    DrafterRateLimitKey, DrafterRateLimitScope, DrafterRateLimiter, DrafterRequestClass,
    InProcessRateLimiter,
};
pub use machine::{DraftSink, Drafter, DrafterHandle};
#[cfg(feature = "tracing")]
pub use observer::TracingDrafterObserver;
pub use observer::{
    DrafterErrorEvent, DrafterErrorMetricsSnapshot, DrafterEvent, DrafterEventKind,
    DrafterMetricsCollector, DrafterMetricsSnapshot, DrafterObserver, NoopDrafterObserver,
};
pub use outbound::{DrafterOutboundLimiter, DrafterRequestContext, DrafterRequestError};
pub use source::{
    AccumulatorSource, DraftAccumulator, PreviewSnapshot, PreviewSource, ReplacePreview,
};
pub use telegram::{
    EditAbortPolicy, EditInPlaceBackend, NativeRichBackend, NativeRichDrafterBackend,
    NativeTextBackend, NativeTextDrafterBackend, RichEditInPlaceBackend, SnapshotDrafter,
    StatusCleanup, StatusEditThenSendFinalBackend, StatusTextDrafterBackend, StatusThenRichBackend,
    StatusThenTextBackend, TelegramDraftOptions, TelegramDrafter, TelegramDrafterPolicy,
    TelegramEditOptions, TelegramSendOptions,
};
