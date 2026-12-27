//! Pure arithmetic and retirement policy used by the outbound scheduler.
//!
//! Heap lookups, window clocks and accounting, and lane ownership transitions
//! remain in their owning data structures.

pub(super) fn shifted_sequence(sequence: u64, minimum: u64) -> Option<u64> {
    sequence.checked_sub(minimum)
}

pub(super) fn retire_lane(pending_empty: bool, active_permits: usize) -> bool {
    pending_empty && active_permits == 0
}

pub(super) fn retire_window(remaining_debits: usize) -> bool {
    remaining_debits == 0
}

/// Only a ready replacement with unchanged priority can reuse a parked
/// ticket. The slot key and accounting weight have already been checked.
pub(super) fn reuse_ticket(delayed: bool, same_priority: bool) -> bool {
    !delayed && same_priority
}

/// The ingress semaphore must be constructible before the actor starts.
pub(crate) fn capacity_fits(capacity: usize, maximum: usize) -> bool {
    capacity <= maximum
}
