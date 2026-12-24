//! Pure local durable-admission policy. The async adapter is responsible for
//! invoking each event at its actual effect boundary, for durable storage
//! confirmation, for preserving the typed update, and for single ownership.
//! No remote acknowledgement, hook execution, cancellation or clock here.

pub(crate) const ADMISSION_IDLE: u8 = 0;
pub(crate) const ADMISSION_INVALID_BATCH: u8 = 3;
pub(crate) const EVENT_BEGIN: u8 = 0;
pub(crate) const EVENT_POLL: u8 = 1;
pub(crate) const EVENT_WAIT: u8 = 2;
pub(crate) const EVENT_CONFIRMED: u8 = 3;
pub(crate) const EVENT_UNCONFIRMED: u8 = 4;
pub(crate) const EVENT_INVALID_BATCH: u8 = 5;

/// The numeric states and event constants above are the internal owner
/// encoding. A state/event combination not admitted by this table never
/// changes the owner. Failed and invalid-batch are absorbing. Pending without
/// an active generation, or an interrupted poll, cannot continue by itself.
#[inline]
pub(crate) const fn after_event(phase: u8, event: u8) -> u8 {
    // State encoding: 0 idle, 1 pending, 2 failed, 3 invalid batch,
    // 4 polling (armed before arbitrary future code).
    if phase == 0 && event == 0 {
        1 // begin ownership before user hook construction
    } else if phase == 1 && event == 1 {
        4 // enter hook poll
    } else if phase == 4 && event == 2 {
        1 // live future returned Pending
    } else if phase == 4 && event == 3 {
        0 // confirmed Ready and successful future destruction
    } else if (phase == 1 || phase == 4) && event == 4 {
        2 // stop or unconfirmed Ready
    } else if phase == 0 && event == 5 {
        3 // invalid batch before admitting any member
    } else {
        phase
    }
}

/// Only an owned live pending future may poll; without a future only an
/// idle owner may continue. A dropped generation does not re-arm admission.
#[inline]
pub(crate) const fn may_continue(phase: u8, has_future: bool) -> bool {
    if has_future {
        phase == 1
    } else {
        phase == 0
    }
}

/// Both the first offset relative to the prior admitted watermark and every
/// adjacent offset pair of a received batch must be strictly increasing.
#[inline]
pub(crate) const fn strictly_increasing(previous: i64, candidate: i64) -> bool {
    previous < candidate
}

/// An unconfirmed result cannot change the watermark. The candidate must
/// already satisfy the monotone-batch condition. The adapter supplies the
/// real result only after the admission future was successfully destroyed.
#[inline]
pub(crate) const fn offset_after(previous: i64, candidate: i64, confirmed: bool) -> i64 {
    if confirmed {
        candidate
    } else {
        previous
    }
}

/// Every request, including final shutdown ACK, uses the admitted watermark
/// of an idle owner. No pending or poisoned owner may issue such a request.
#[inline]
pub(crate) const fn ack_offset(phase: u8, admitted: i64) -> Option<i64> {
    if phase == 0 {
        Some(admitted)
    } else {
        None
    }
}
