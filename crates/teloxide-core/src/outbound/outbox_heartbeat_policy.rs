/// Admit the original deadline only when the runtime's timer rounding fits.
/// The candidate and rounding flag come from checked operations on the same
/// opaque instant; this helper does not implement a platform clock.
pub(crate) fn admit_timer_deadline<T>(candidate: Option<T>, rounding_fits: bool) -> Option<T> {
    if rounding_fits {
        candidate
    } else {
        None
    }
}

/// Resolve a renewal failure racing a fenced terminal mutation. Only a
/// definite reply from that same mutation can replace the renewal error.
/// The runtime supplies the original error if the acknowledgement times out.
pub(crate) fn terminal_outcome<T>(reply: Option<T>, renewal_failure: T) -> T {
    match reply {
        Some(outcome) => outcome,
        None => renewal_failure,
    }
}

/// Local admission after a store acknowledgement. The caller supplies
/// freshly sampled expiry and fencing equality; the policy makes no
/// claim about later network effects or clock adjustments.
pub(crate) fn admit_executor_lease(
    same_fence: bool,
    wall_unexpired: bool,
    local_unexpired: bool,
) -> bool {
    same_fence && wall_unexpired && local_unexpired
}

/// Retain an executor polling interval only if it was open and both local
/// deadline observations still permit execution. Once an observation closes
/// the interval, only the runtime's successful same-fence renewal may start
/// a new interval. This pure transition does not model renewal or effects.
pub(crate) fn retain_executor_poll_permission(
    previously_open: bool,
    wall_unexpired: bool,
    local_unexpired: bool,
) -> bool {
    previously_open && wall_unexpired && local_unexpired
}
