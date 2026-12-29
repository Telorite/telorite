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

/// Local receipt transition after a completed abort deletion.
/// The adapter must supply typed acknowledgement or a definite refusal
/// that does not contradict the prior target identity; unknown delivery
/// cannot restore a previous receipt.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AbortDeleteTransition {
    ClearAddressAndReceipt,
    RestorePrevious,
    InvalidateConfirmation,
}

pub(super) fn classify_abort_delete(
    acknowledged: bool,
    definite_refusal: bool,
    retained: bool,
) -> AbortDeleteTransition {
    if acknowledged {
        AbortDeleteTransition::ClearAddressAndReceipt
    } else if restore_after_rejection(definite_refusal, retained) {
        AbortDeleteTransition::RestorePrevious
    } else {
        AbortDeleteTransition::InvalidateConfirmation
    }
}

/// A confirmed identical payload can replace a changed-preview request,
/// never a mandatory refresh of an externally expiring preview.
pub(super) fn may_check_local_preview_noop(request_scheduling: bool, refresh_due: bool) -> bool {
    request_scheduling && !refresh_due
}
