//! Arithmetic of the consecutive preview failure budget.
//! Caller classification and async transitions are separate obligations.
pub(super) fn count_after_observation(previous: u32, confirmed: bool) -> u32 {
    if confirmed {
        0
    } else {
        match previous.checked_add(1) {
            Some(next) => next,
            None => u32::MAX,
        }
    }
}

pub(super) fn limit_reached(count: u32, limit: Option<u32>) -> bool {
    match limit {
        Some(limit) => count >= limit,
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::{count_after_observation, limit_reached};

    #[test]
    fn count_saturates_and_confirmation_resets_at_boundaries() {
        for (previous, next) in [(0, 1), (1, 2), (u32::MAX - 1, u32::MAX), (u32::MAX, u32::MAX)] {
            assert_eq!(count_after_observation(previous, false), next);
            assert_eq!(count_after_observation(previous, true), 0);
        }
    }

    #[test]
    fn cutoff_includes_equality_and_unbounded_never_exhausts() {
        for limit in [0, 1, 2, 3, u32::MAX] {
            assert!(limit_reached(limit, Some(limit)));
            assert!(!limit_reached(limit, None));
            if limit > 0 {
                assert!(!limit_reached(limit - 1, Some(limit)));
            }
            if limit < u32::MAX {
                assert!(limit_reached(limit + 1, Some(limit)));
            }
        }
    }
}
