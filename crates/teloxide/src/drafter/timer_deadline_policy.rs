/// Retain the exact instant only when the timer rounding can represent it.
/// The platform clock produces the candidate and the rounding evidence.
pub(crate) fn admit_deadline<T>(candidate: Option<T>, rounding_fits: bool) -> Option<T> {
    if rounding_fits {
        candidate
    } else {
        None
    }
}

/// Preserve any admissible request deadline, including an exact tie. Only
/// when no request deadline was admitted is the enclosing timer used.
pub(crate) fn enclosed_deadline<T>(request: Option<T>, enclosing: T) -> T {
    match request {
        Some(deadline) => deadline,
        None => enclosing,
    }
}

/// An absent enclosing deadline adds no restriction. Equality is expired:
/// external callbacks require an enclosing deadline strictly in the future.
pub(crate) fn allow_enclosing_start(elapsed: Option<bool>) -> bool {
    !matches!(elapsed, Some(true))
}
