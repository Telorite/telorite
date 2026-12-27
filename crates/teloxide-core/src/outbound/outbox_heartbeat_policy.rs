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
