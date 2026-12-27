//! Distinguishes confirmed content from an available matching response.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Confirmation {
    Unknown,
    PayloadOnly,
    WithOutput,
}

pub(super) fn classify_confirmation(matching: bool, retained: bool) -> Confirmation {
    if !matching {
        Confirmation::Unknown
    } else if retained {
        Confirmation::WithOutput
    } else {
        Confirmation::PayloadOnly
    }
}

/// A retained response has already passed the exact-payload check before
/// the request. A definite rate-limit rejection is the only retry outcome
/// that can re-enable it; unknown delivery remains invalidated.
pub(super) fn restore_after_rejection(retry_after: bool, retained: bool) -> bool {
    retry_after && retained
}
