//! Rolling-window accounting primitives for the deterministic scheduler.

use std::{
    collections::{BTreeMap, VecDeque},
    time::{Duration, Instant},
};

use super::{JobId, OutboundClassWindowLimit, WindowChatKind, WindowLimit};

pub(super) type WindowEvent = (Instant, u32, Option<JobId>);

/// Canonical chat-window applicability (#353): a chat window applies
/// to a chat when it is kind-agnostic or targets the chat's kind.
/// Used by window-set construction and by weight-fit validation so
/// the runtime debit selection and the preflight policy cannot drift.
pub(super) fn chat_window_applies(limit_kind: WindowChatKind, chat_kind: WindowChatKind) -> bool {
    limit_kind == WindowChatKind::Any || limit_kind == chat_kind
}

/// Sliding window with weighted entries. The budget is debited at grant time
/// and refunded only for an explicitly confirmed local no-op.
struct RollingWindow {
    capacity: u32,
    window: Duration,
    history: VecDeque<WindowEvent>,
    used: u64,
}

impl RollingWindow {
    fn new(limit: WindowLimit) -> Self {
        Self { capacity: limit.capacity, window: limit.window, history: VecDeque::new(), used: 0 }
    }

    fn prune(&mut self, now: Instant) {
        let Some(cutoff) = now.checked_sub(self.window) else { return };
        while let Some(&(at, weight, _job)) = self.history.front() {
            if at <= cutoff {
                self.used -= u64::from(weight);
                self.history.pop_front();
            } else {
                break;
            }
        }
    }

    fn is_idle(&mut self, now: Instant) -> bool {
        self.prune(now);
        super::policy::retire_window(self.history.len())
    }

    fn can_consume(&mut self, now: Instant, weight: u32) -> bool {
        self.prune(now);
        self.used + u64::from(weight) <= u64::from(self.capacity)
    }

    fn consume(&mut self, now: Instant, weight: u32, job: JobId) {
        debug_assert!(
            self.can_consume(now, weight),
            "window budget must be admitted before consumption"
        );
        self.history.push_back((now, weight, Some(job)));
        self.used += u64::from(weight);
    }

    fn refund(&mut self, now: Instant, job: JobId, weight: u32) -> bool {
        self.prune(now);
        let Some(index) = self
            .history
            .iter()
            .position(|&(_, debited, owner)| owner == Some(job) && debited == weight)
        else {
            // The event may already have expired or been removed while limits
            // were rebuilt; in either case there is nothing left to refund.
            return false;
        };
        let (_, debited, _) = self.history.remove(index).expect("history index exists");
        self.used -= u64::from(debited);
        true
    }

    /// Inserts a debited event without an admission check. Used when the
    /// windows are rebuilt with new limits: the carried history may
    /// legitimately exceed the new capacity (a grant is never refunded).
    fn insert(&mut self, at: Instant, weight: u32, job: Option<JobId>) {
        self.history.push_back((at, weight, job));
        self.used += u64::from(weight);
    }

    /// The earliest moment at which `weight` would fit again.
    ///
    /// The history is not pruned here: an already expired entry yields an
    /// instant in the past, which the caller caps with `now`.
    fn earliest_for(&self, now: Instant, weight: u32) -> Option<Instant> {
        if self.used + u64::from(weight) <= u64::from(self.capacity) {
            return Some(now);
        }
        let mut remaining = self.used;
        for &(at, w, _job) in &self.history {
            remaining -= u64::from(w);
            if remaining + u64::from(weight) <= u64::from(self.capacity) {
                return at.checked_add(self.window);
            }
        }
        None
    }
}

/// A set of windows a request must pass all at once.
pub(super) struct WindowSet {
    windows: Vec<RollingWindow>,
    // At most one canonical detached copy of a previously debited event,
    // regardless of configuration churn. These debits do not gate inactive windows;
    // they are eligible to be carried back into a new active window only
    // until the prior applicable longest window naturally expires.
    retained: BTreeMap<WindowEvent, Instant>,
}

impl WindowSet {
    pub(super) fn new(limits: &[WindowLimit], kind: WindowChatKind) -> Self {
        Self {
            windows: limits
                .iter()
                .filter(|limit| chat_window_applies(limit.kind, kind))
                .copied()
                .map(RollingWindow::new)
                .collect(),
            retained: BTreeMap::new(),
        }
    }

    pub(super) fn new_class(
        limits: &[OutboundClassWindowLimit],
        class: super::OutboundClass,
    ) -> Self {
        Self {
            windows: limits
                .iter()
                .filter(|limit| limit.class == class)
                .map(|limit| WindowLimit::new(limit.capacity, limit.window))
                .map(RollingWindow::new)
                .collect(),
            retained: BTreeMap::new(),
        }
    }

    pub(super) fn can_consume(&mut self, now: Instant, weight: u32) -> bool {
        self.windows.iter_mut().all(|window| window.can_consume(now, weight))
    }

    pub(super) fn consume(&mut self, now: Instant, weight: u32, job: JobId) {
        for window in &mut self.windows {
            window.consume(now, weight, job);
        }
    }

    pub(super) fn refund(&mut self, now: Instant, job: JobId, weight: u32) -> bool {
        let mut refunded = false;
        for window in &mut self.windows {
            refunded |= window.refund(now, job, weight);
        }
        // A no-request completion during a window's absence must remove
        // its exact former debit too. Only an ACTIVE refund changes
        // admission deadlines, so retained-only removal does not rearm.
        self.retained.retain(|&(_, debited, owner), until| {
            *until > now && !(owner == Some(job) && debited == weight)
        });
        refunded
    }

    pub(super) fn prune_retained(&mut self, now: Instant) {
        self.retained.retain(|_, until| *until > now);
    }

    pub(super) fn next_retained_expiry(&self) -> Option<Instant> {
        self.retained.values().copied().min()
    }

    pub(super) fn has_active_windows(&self) -> bool {
        !self.windows.is_empty()
    }

    pub(super) fn is_idle(&mut self, now: Instant) -> bool {
        self.prune_retained(now);
        self.windows.iter_mut().all(|window| window.is_idle(now)) && self.retained.is_empty()
    }

    /// Earliest time this entire set can be idle without a refund.
    /// A later debit can only postpone that point.
    pub(super) fn note_cleanup(&self, next: &mut Option<Instant>) {
        if let Some(at) = self.idle_at() {
            *next = Some(next.map_or(at, |old| old.min(at)));
        }
    }

    fn idle_at(&self) -> Option<Instant> {
        self.windows
            .iter()
            .filter_map(|window| {
                let (at, _, _) = window.history.back()?;
                Some(super::saturating_add_instant(*at, window.window))
            })
            .chain(self.retained.values().copied())
            .max()
    }

    pub(super) fn has_events(&self) -> bool {
        self.windows.iter().any(|window| !window.history.is_empty()) || !self.retained.is_empty()
    }

    fn longest_window(&self) -> Option<&RollingWindow> {
        self.windows.iter().max_by_key(|window| window.window)
    }

    /// Rebuild the active limits while retaining each earlier debit no
    /// longer than the old applicable horizon. Every active window used
    /// to carry the same stream, so the longest live ledger is sufficient.
    ///
    /// The event key includes the original JobId (all runtime debits carry
    /// one); a repeated rebuild cannot duplicate an event. Retained history
    /// has no admission effect while no matching window is configured.
    /// No grants made with an empty set are retroactively tracked.
    pub(super) fn reconfigure(&mut self, mut next: Self, now: Instant) {
        self.prune_retained(now);
        if let Some(window) = self.longest_window() {
            let duration = window.window;
            for &event in &window.history {
                let until = super::saturating_add_instant(event.0, duration);
                if until > now {
                    next.retained.insert(event, until);
                }
            }
        }
        // Merge retained and live-old active ledger exactly once. A
        // duration change stays prospective: a debit which expired under
        // every old applicable horizon can never be resurrected.
        for (event, until) in std::mem::take(&mut self.retained) {
            next.retained.entry(event).and_modify(|old| *old = (*old).max(until)).or_insert(until);
        }
        // BTreeMap sorts by original grant timestamp so each active
        // rolling ledger preserves its chronological pruning order.
        for &(at, weight, job) in next.retained.keys() {
            for window in &mut next.windows {
                if now.checked_sub(window.window).is_none_or(|cutoff| at > cutoff) {
                    window.insert(at, weight, job);
                }
            }
        }
        // A debit wholly covered by the new active longest window no
        // longer needs a detached copy or a separate cleanup wake.
        let longest = next.longest_window().map(|window| window.window);
        next.retained.retain(|(at, _, _), until| {
            longest.is_none_or(|duration| super::saturating_add_instant(*at, duration) < *until)
        });
        *self = next;
    }

    /// The earliest moment the whole set admits `weight`: every window must
    /// allow it, so the set is ready when the last blocking window is.
    pub(super) fn earliest_for(&self, now: Instant, weight: u32) -> Option<Instant> {
        self.windows
            .iter()
            .map(|window| window.earliest_for(now, weight))
            .try_fold(now, |acc, t| Some(acc.max(t?)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn earliest_for_overflow_is_none_never_not_a_panic_or_reset() {
        // Normal path: budget frees exactly one window after the grant.
        let mut window = RollingWindow::new(WindowLimit::new(1, Duration::from_secs(60)));
        let t0 = Instant::now();
        window.consume(t0, 1, JobId(0));
        assert_eq!(window.earliest_for(t0, 1), Some(t0 + Duration::from_secs(60)));

        // Overflow path: `at + window` is unrepresentable — previously
        // `at + window` panicked. It now reports "never" (callers map
        // to BlockedForever) instead of resetting the budget. (The
        // scheduler's config validation rejects such windows up front;
        // this pins the runtime path regardless.)
        let mut window = RollingWindow::new(WindowLimit::new(1, Duration::MAX));
        window.consume(t0, 1, JobId(1));
        assert_eq!(window.earliest_for(t0, 1), None);
    }
}
