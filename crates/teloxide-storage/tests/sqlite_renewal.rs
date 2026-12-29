#![cfg(all(
    not(target_arch = "wasm32"),
    any(feature = "sqlite-storage-nativetls", feature = "sqlite-storage-rustls")
))]

use std::time::Duration;

use teloxide_storage::{
    v2::{LeaseStorage, Scope, ScopedKey, Transaction, TransactionalStorage},
    SqliteKvStorage,
};

#[tokio::test]
async fn waiting_renewal_must_not_revive_a_lease_expired_by_the_writer() {
    let store = SqliteKvStorage::open(":memory:").await.unwrap();
    let key = ScopedKey::new(Scope::new("jobs").unwrap(), "one").unwrap();
    let ttl = Duration::from_secs(60);
    let lease = store.acquire(key.clone(), Duration::from_secs(1)).await.unwrap().unwrap();
    let writer = store.begin().await.unwrap();
    let mut pending = store.renew(&lease, ttl);
    assert!(futures::poll!(&mut pending).is_pending());

    // A zero renewal must preserve a live lease. Wait for its actual expiry
    // inside the transaction rather than shortening it to manufacture expiry.
    tokio::time::timeout(Duration::from_secs(5), async {
        while writer.renew(&lease, Duration::ZERO).await.unwrap() {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
    })
    .await
    .unwrap();
    assert!(!writer.renew(&lease, ttl).await.unwrap());
    writer.commit().await.unwrap();

    let renewed = tokio::time::timeout(Duration::from_secs(5), pending).await.unwrap().unwrap();
    let next = store.acquire(key, ttl).await.unwrap();
    assert!(!renewed, "a queued renewal reported success after expiry, next = {next:?}");
    assert!(next.unwrap().fencing_token() > lease.fencing_token());
}
