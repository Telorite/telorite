use std::time::Duration;

use super::validation::RequestValidationError;

/// Payload of a request.
///
/// Simply speaking, structures implementing this trait represent arguments of
/// a Telegram bot API method.
///
/// Also, this trait provides some additional information needed to send a
/// request to Telegram.
#[cfg_attr(all(any(docsrs, dep_docsrs), feature = "nightly"), doc(notable_trait))]
pub trait Payload {
    /// The return type of a Telegram method.
    ///
    /// Note: it should not include `Result` wrappers (e.g. it should be simply
    /// [`Message`], [`True`] or something else).
    ///
    /// [`Message`]: crate::types::Message
    /// [`True`]: crate::types::True
    type Output;

    /// Name of a Telegram method.
    ///
    /// It is case insensitive, though must not include underscores. (e.g.
    /// `GetMe`, `GETME`, `getme`, `getMe` are ok, but `get_me` is not ok).
    const NAME: &'static str;

    /// Advisory hint for payloads that may take a long time to execute
    /// (e.g. [`GetUpdates`] with big `timeout`): the minimum timeout the
    /// payload would prefer its transport to respect.
    ///
    /// Precedence: the bundled native reqwest transport respects the
    /// HTTP client's configured timeout and does not act on this hint.
    /// The client timeout cannot be read back to compute a per-request
    /// maximum, and silently overriding it would change the caller's
    /// policy. Callers using native long polling must size their client
    /// timeout above the poll timeout; see
    /// [`crate::net::default_reqwest_settings`].
    ///
    /// The Emscripten Workers host-Fetch transport instead applies a
    /// fixed 17-second request deadline, including response reading.
    /// Long polling on that transport must fit within that deadline.
    /// Custom transports that support per-request deadlines may honor
    /// this hint as a floor.
    ///
    /// [`GetUpdates`]: crate::payloads::GetUpdates
    fn timeout_hint(&self) -> Option<Duration> {
        None
    }

    /// Validates this payload before it is serialized and dispatched.
    ///
    /// Generated payloads use this default unless their schema declares a
    /// handwritten validation hook.
    fn validate(&self) -> Result<(), RequestValidationError> {
        Ok(())
    }
}
