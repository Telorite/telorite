//! Distinguishes confirmed content from an available matching response.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Confirmation {
    Unknown,
    PayloadOnly,
    WithOutput,
}

/// Numerical revisions only identify deliveries within the same segment.
/// Identity evidence is acquired under the source mutex by the adapter.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FlushScopeDecision {
    Retired,
    Waiting,
    Confirmed,
}

pub(super) fn classify_flush_scope(
    same_segment: bool,
    target_delivered: bool,
) -> FlushScopeDecision {
    if !same_segment {
        FlushScopeDecision::Retired
    } else if target_delivered {
        FlushScopeDecision::Confirmed
    } else {
        FlushScopeDecision::Waiting
    }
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

/// Rate-limit feedback is independent of permission to repeat the operation.
/// An ambiguous effect is terminal even with budget left; exhaustion is
/// reported only if the operation was known not to have taken effect.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RateLimitRetryDecision {
    Uncertain,
    Exhausted,
    Retry,
}

pub(super) fn classify_rate_limit_retry(
    definite_no_effect: bool,
    exhausted: bool,
) -> RateLimitRetryDecision {
    if !definite_no_effect {
        RateLimitRetryDecision::Uncertain
    } else if exhausted {
        RateLimitRetryDecision::Exhausted
    } else {
        RateLimitRetryDecision::Retry
    }
}

/// Evidence from the typed context only. An unresolved or acknowledged
/// earlier effect dominates evidence of any rejection.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TerminalCutoff {
    Unobserved,
    Unknown,
    Rejected,
    NotAttempted,
}

pub(super) fn classify_terminal_cutoff(
    cutoff_observed: bool,
    possible_effect: bool,
    rejected: bool,
) -> TerminalCutoff {
    if !cutoff_observed {
        TerminalCutoff::Unobserved
    } else if possible_effect {
        TerminalCutoff::Unknown
    } else if rejected {
        TerminalCutoff::Rejected
    } else {
        TerminalCutoff::NotAttempted
    }
}
