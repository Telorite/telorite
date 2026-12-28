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

/// Restore previous payload eligibility only after a definite rejection
/// (including local non-attempt). A payload-only confirmation is valid too;
/// unknown delivery or cancellation must never restore the previous state.
pub(super) fn restore_after_rejection(definite_rejection: bool, retained: bool) -> bool {
    definite_rejection && retained
}
