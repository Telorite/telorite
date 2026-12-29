//! Deterministic completion observer drain for local outbound tests.
//! Tokio virtual time cannot bound a separate real observer thread.

use std::{
    sync::mpsc::{Receiver, RecvTimeoutError, Sender},
    time::{Duration, Instant},
};

use telorite::outbound::{
    OutboundCompletion, OutboundEvent, OutboundEventKind, OutboundObserver, OutboundQueue,
};

pub(super) struct CompletionObserver(pub Sender<OutboundEvent>);

impl OutboundObserver for CompletionObserver {
    fn observe(&self, event: OutboundEvent) {
        let _ = self.0.send(event);
    }
}

/// Clear the actor's sender, confirm the lifecycle command was processed,
/// and wait for actual observer consumer EOF. The observer is the only
/// owner of the sender: EOF proves all delivered callbacks were drained.
/// A wall timeout bounds thread failure but never advances virtual time.
/// Do not substitute snapshot readiness for observer receipt.
pub(super) async fn completions(
    queue: &OutboundQueue,
    events: Receiver<OutboundEvent>,
) -> Vec<OutboundCompletion> {
    queue.handle().clear_observer();
    assert!(queue.handle().snapshot().await.is_some());
    let deadline = Instant::now() + Duration::from_secs(3);
    let mut outcomes = Vec::new();
    loop {
        match events.recv_timeout(deadline.saturating_duration_since(Instant::now())) {
            Ok(event) => {
                if let OutboundEventKind::Completed { outcome } = event.kind {
                    outcomes.push(outcome);
                }
            }
            Err(RecvTimeoutError::Disconnected) => return outcomes,
            Err(RecvTimeoutError::Timeout) => {
                panic!("wall observer drain deadline: no consumer EOF")
            }
        }
    }
}
