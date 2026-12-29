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

/// Eligibility of the exact promoted ticket from state-owner observations.
pub(super) fn live_promoted_weight(
    parked: bool,
    in_heap: bool,
    can_start: bool,
    exact_identity: bool,
    weight: u32,
) -> Option<u32> {
    if !parked && in_heap && can_start && exact_identity {
        Some(weight)
    } else {
        None
    }
}

/// A promoted ticket is not a waiting owner or a parked queue entry.
pub(super) fn retire_reservation(stale: usize, queued: usize, owner_missing: bool) -> bool {
    stale == queued && owner_missing
}

/// The live promoted ticket precedes the remaining parked queue.
pub(super) fn reservation_weight(promoted: Option<u32>, parked_head: Option<u32>) -> Option<u32> {
    match promoted {
        Some(weight) => Some(weight),
        None => parked_head,
    }
}

/// A lane lifetime identifies where to wake; only the exact waiting job
/// is exempt from its own reservation. Exemption cannot pass to successors.
pub(super) fn owns_reservation(same_identity: bool, same_ticket: bool) -> bool {
    same_identity && same_ticket
}
