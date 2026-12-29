//! Synthetic local fixture for the actual Storage V2 adapter. Do not deploy.
use std::{
    sync::{Mutex, OnceLock},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

use teloxide_storage::{
    v2::{
        Capabilities, ConditionalOutcome, InMemKvStorage, InsertOutcome, KvStorage, Lease,
        LeaseStorage, Observed, Scope, ScopedKey, StorageError, Transaction, TransactionalStorage,
        Version, VersionedStorage,
    },
    DurableObjectSqliteStorage,
};
use worker::{
    durable_object, DurableObject, Env, Error, Method, Request, Response, Result, SqlStorageValue,
    State,
};

const PAYLOAD: &[u8] = &[0, 128, 255, 42];

#[durable_object(fetch)]
pub struct DurableStorageContract {
    state: State,
    storage: OnceLock<DurableObjectSqliteStorage>,
    race: Mutex<Option<Version>>,
}

impl DurableObject for DurableStorageContract {
    fn new(state: State, _env: Env) -> Self {
        Self { state, storage: OnceLock::new(), race: Mutex::new(None) }
    }

    async fn fetch(&self, req: Request) -> Result<Response> {
        if self.storage.get().is_none() {
            if req.path() == "/probe/durable-storage/contract" {
                // Simulate an existing 0.21.0 CAS-only object before opening
                // the new additive leases table. No table or row is replaced.
                let sql = self.state.storage().sql();
                sql.exec(
                    "CREATE TABLE IF NOT EXISTS teloxide_storage_v2 (scope TEXT NOT NULL, \
                     entry_key TEXT NOT NULL, value BLOB, revision INTEGER NOT NULL CHECK \
                     (revision > 0), PRIMARY KEY (scope, entry_key)) STRICT",
                    None,
                )?;
                sql.exec(
                    "INSERT OR IGNORE INTO teloxide_storage_v2 VALUES ('contract', 'legacy', \
                     X'2A', 7)",
                    None,
                )?;
            }
            let storage =
                DurableObjectSqliteStorage::open(self.state.storage().sql()).map_err(failure)?;
            let _ = self.storage.set(storage);
        }
        let storage = self.storage.get().expect("initialized");
        let race_key = key("race", "expected");
        match (req.method(), req.path().as_str()) {
            (Method::Post, "/probe/durable-storage/contract") => {
                let fencing = self.contract(storage).await.map_err(failure)?;
                Response::from_json(
                    &serde_json::json!({"versioned_cas": true, "leases": true, "transactions": false, "fencing": fencing.to_string()}),
                )
            }
            (Method::Post, "/probe/durable-storage/prepare") => {
                storage.put(race_key.clone(), PAYLOAD.to_vec()).await.map_err(failure)?;
                let (_, token) = present(storage, &race_key).await.map_err(failure)?;
                *self.race.lock().expect("race lock") = Some(token);
                Response::from_json(&true)
            }
            (Method::Post, "/probe/durable-storage/first" | "/probe/durable-storage/second") => {
                let token = self.race.lock().expect("race lock").clone().expect("race prepared");
                let payload = if req.path().ends_with("/first") { vec![1] } else { vec![2] };
                let result =
                    storage.replace_if_version(&race_key, token, payload).await.map_err(failure)?;
                Response::from_json(&matches!(result, ConditionalOutcome::Applied))
            }
            (Method::Get, "/probe/durable-storage/race") => {
                Response::from_json(&storage.get(&race_key).await.map_err(failure)?)
            }
            (Method::Get, "/probe/durable-storage/lease-after-restart") => {
                let lease = storage
                    .acquire(key("contract", "lease"), Duration::from_secs(60))
                    .await
                    .map_err(failure)?
                    .expect("released lease available after restart");
                Response::from_json(
                    &serde_json::json!({"fencing": lease.fencing_token().to_string()}),
                )
            }
            (Method::Get, "/probe/durable-storage/persisted") => {
                let key = key("contract", "restart");
                Response::from_json(&storage.get(&key).await.map_err(failure)?)
            }
            _ => Response::error("unknown storage fixture path", 404),
        }
    }
}

impl DurableStorageContract {
    async fn contract(
        &self,
        storage: &DurableObjectSqliteStorage,
    ) -> std::result::Result<u64, StorageError> {
        let caps = Capabilities { versioned_cas: true, leases: true, transactions: false };
        assert_eq!(KvStorage::capabilities(storage), caps);
        assert_eq!(VersionedStorage::capabilities(storage), caps);
        assert_eq!(LeaseStorage::capabilities(storage), caps);
        assert_eq!(storage.get(&key("contract", "legacy")).await?, Some(vec![42]));
        let a = key("scope:a", "ключ:'?{}");
        let b = key("scope:b", "ключ:'?{}");
        let memory = InMemKvStorage::new();
        let caps = Capabilities { versioned_cas: true, leases: true, transactions: true };
        assert_eq!(KvStorage::capabilities(&*memory), caps);
        assert_eq!(VersionedStorage::capabilities(&*memory), caps);
        assert_eq!(LeaseStorage::capabilities(&*memory), caps);
        assert_eq!(TransactionalStorage::capabilities(&*memory), caps);
        let tx = memory.begin().await?;
        let caps = Capabilities { transactions: false, ..caps };
        assert_eq!(KvStorage::capabilities(&tx), caps);
        assert_eq!(VersionedStorage::capabilities(&tx), caps);
        assert_eq!(LeaseStorage::capabilities(&tx), caps);
        tx.rollback().await?;
        assert_eq!(storage.get(&a).await?, None);
        let Observed::Absent { version: absent } = storage.observe(&a).await? else {
            panic!("new key is not absent")
        };
        storage.remove(&a).await?;
        // Creating a future must not write before it is polled.
        drop(storage.put(a.clone(), vec![3]));
        assert_eq!(storage.get(&a).await?, None);
        assert!(matches!(
            storage.insert_if_absent(a.clone(), PAYLOAD.to_vec()).await?,
            InsertOutcome::Inserted
        ));
        let (_, before) = present(storage, &a).await?;
        let InsertOutcome::Existing { value, version: losing_insert } =
            storage.insert_if_absent(a.clone(), vec![9]).await?
        else {
            panic!("second insert overwrote existing entry")
        };
        assert_eq!(value, PAYLOAD);
        storage.put(b.clone(), Vec::new()).await?;
        assert_eq!(storage.get(&b).await?, Some(Vec::new())); // distinct from tombstone
        assert_changed(
            storage.replace_if_version(&b, before.clone(), vec![9]).await?,
            Some(Vec::new()),
        );
        assert_changed(
            storage.replace_if_version(&a, absent, vec![9]).await?,
            Some(PAYLOAD.to_vec()),
        );

        memory.put(a.clone(), PAYLOAD.to_vec()).await?;
        let Observed::Present { version: foreign, .. } = memory.observe(&a).await? else {
            panic!("in-memory negative control must have a token")
        };
        assert_changed(
            storage.replace_if_version(&a, foreign, vec![9]).await?,
            Some(PAYLOAD.to_vec()),
        );
        assert_changed(
            memory.replace_if_version(&a, before.clone(), vec![9]).await?,
            Some(PAYLOAD.to_vec()),
        );
        let reopened = DurableObjectSqliteStorage::open(self.state.storage().sql())?;
        assert_changed(
            reopened.replace_if_version(&a, before.clone(), vec![9]).await?,
            Some(PAYLOAD.to_vec()),
        );

        let clone = storage.clone();
        assert!(matches!(
            clone.remove_if_version(&a, losing_insert).await?,
            ConditionalOutcome::Applied
        ));
        assert_changed(storage.remove_if_version(&a, before.clone()).await?, None);
        storage.remove(&a).await?;
        storage.put(a.clone(), PAYLOAD.to_vec()).await?;
        assert_changed(
            storage.replace_if_version(&a, before, vec![9]).await?,
            Some(PAYLOAD.to_vec()),
        );
        let (_, fresh) = present(storage, &a).await?;
        assert!(matches!(
            storage.replace_if_version(&a, fresh, vec![5]).await?,
            ConditionalOutcome::Applied
        ));
        assert_eq!(storage.get(&a).await?, Some(vec![5]));
        assert_eq!(storage.get(&b).await?, Some(Vec::new()));
        storage.remove(&a).await?;
        assert_eq!(reopened.get(&a).await?, None, "V02 remove post-state");
        assert_eq!(reopened.get(&b).await?, Some(Vec::new()));
        storage.put(a.clone(), vec![5]).await?;
        assert_eq!(reopened.get(&a).await?, Some(vec![5]), "V02 put post-state");

        // Fixture setup only: the production backend always moves the
        // counter via supported V2 operations. Exercise exact i64 FFI with
        // values that cannot round-trip through JavaScript Number.
        let wide = key("contract", "wide");
        let sql = self.state.storage().sql();
        sql.exec(
            "INSERT INTO teloxide_storage_v2 VALUES ('contract', 'wide', X'2A', 9007199254740993)",
            None,
        )
        .expect("seed wide integer");
        let (_, version) = present(storage, &wide).await?;
        assert!(matches!(
            storage.replace_if_version(&wide, version.clone(), vec![6]).await?,
            ConditionalOutcome::Applied
        ));
        assert_changed(storage.replace_if_version(&wide, version, vec![9]).await?, Some(vec![6]));

        let max = key("contract", "max");
        sql.exec(
            "INSERT INTO teloxide_storage_v2 VALUES ('contract', 'max', X'2A', \
             9223372036854775807)",
            None,
        )
        .expect("seed exhausted counter");
        assert!(storage.put(max.clone(), vec![9]).await.is_err());
        assert_eq!(storage.get(&max).await?, Some(vec![42]));

        // Autocommit-only persisted lease boundary; zero TTL is immediate,
        // a renewal cannot resurrect it, and takeover invalidates old fencing.
        let lease_key = key("contract", "lease");
        let overflow_key = key("contract", "overflow-lease");
        assert!(matches!(
            storage.acquire(overflow_key.clone(), Duration::MAX).await,
            Err(StorageError::Unsupported(_))
        ));
        let sql = self.state.storage().sql();
        // A failed overflow acquisition consumes no fence: first valid fence is 1.
        let first = storage.acquire(overflow_key, Duration::ZERO).await?.expect("new lease");
        assert_eq!(first.fencing_token(), 1);
        let unix_ms = || {
            i64::try_from(SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_millis())
                .unwrap()
        };
        let before = unix_ms();
        let fractional = storage
            .acquire(key("contract", "fractional-lease"), Duration::from_nanos(1))
            .await?
            .expect("positive fractional TTL");
        let after = unix_ms();
        let deadline = sql
            .exec(
                "SELECT CAST(deadline_unix_ms AS TEXT) FROM teloxide_storage_v2_leases WHERE \
                 scope='contract' AND entry_key='fractional-lease'",
                None,
            )
            .expect("read persisted fractional deadline");
        let row = deadline.raw().next().expect("deadline row").expect("deadline result");
        let [SqlStorageValue::String(deadline)] = row.as_slice() else {
            panic!("expected exact deadline text")
        };
        let deadline = deadline.parse::<i64>().expect("valid deadline");
        assert!(deadline > before && deadline <= after + 1);
        assert!(storage.release(&fractional).await?);
        drop(storage.acquire(lease_key.clone(), Duration::from_secs(60)));
        let zero = storage.acquire(lease_key.clone(), Duration::ZERO).await?.expect("zero TTL");
        assert_eq!(zero.fencing_token(), 1);
        assert!(!storage.renew(&zero, Duration::from_secs(10)).await?);
        let held = storage
            .acquire(lease_key.clone(), Duration::from_secs(60))
            .await?
            .expect("expired takeover");
        assert!(held.fencing_token() > zero.fencing_token());
        assert!(storage.acquire(lease_key.clone(), Duration::from_secs(60)).await?.is_none());
        assert!(!storage.renew(&zero, Duration::from_secs(10)).await?);
        assert!(!storage.release(&zero).await?);
        assert!(
            reopened.acquire(lease_key.clone(), Duration::from_secs(60)).await?.is_none(),
            "V06 stale release post-state"
        );
        assert!(matches!(
            storage.renew(&held, Duration::MAX).await,
            Err(StorageError::Unsupported(_))
        ));
        assert!(storage.renew(&held, Duration::ZERO).await?);
        assert!(storage.acquire(lease_key.clone(), Duration::from_secs(60)).await?.is_none());
        assert!(storage.renew(&held, Duration::from_secs(60)).await?);
        let out_of_range = Lease::from_parts(lease_key.clone(), u64::MAX, Instant::now());
        assert!(!storage.renew(&out_of_range, Duration::from_secs(60)).await?);
        assert!(!storage.release(&out_of_range).await?);
        assert!(storage.release(&held).await?);
        let wide = key("contract", "wide-lease");
        sql.exec(
            "INSERT INTO teloxide_storage_v2_leases VALUES ('contract', 'wide-lease', \
             9007199254740993, 0)",
            None,
        )
        .expect("seed wide lease");
        let wide_lease = storage.acquire(wide, Duration::from_secs(60)).await?.expect("wide lease");
        assert_eq!(wide_lease.fencing_token(), 9_007_199_254_740_994);
        assert!(storage.release(&wide_lease).await?);
        // Fence overflow must leave the existing row intact, not wrap/reuse.
        let max_lease = key("contract", "max-lease");
        sql.exec(
            "INSERT INTO teloxide_storage_v2_leases VALUES ('contract', 'max-lease', \
             9223372036854775807, 0)",
            None,
        )
        .expect("seed exhausted fence");
        assert!(storage.acquire(max_lease.clone(), Duration::from_secs(60)).await.is_err());
        let max_token = Lease::from_parts(max_lease, i64::MAX as u64, Instant::now());
        assert!(storage.release(&max_token).await?);
        storage.put(key("contract", "restart"), PAYLOAD.to_vec()).await?;
        Ok(held.fencing_token())
    }
}

fn key(scope: &str, key: &str) -> ScopedKey {
    ScopedKey::new(Scope::new(scope).expect("fixture scope"), key).expect("fixture key")
}

async fn present(
    storage: &DurableObjectSqliteStorage,
    key: &ScopedKey,
) -> std::result::Result<(Vec<u8>, Version), StorageError> {
    let Observed::Present { value, version } = storage.observe(key).await? else {
        panic!("fixture expected a present row")
    };
    Ok((value, version))
}

fn assert_changed(result: ConditionalOutcome, expected: Option<Vec<u8>>) {
    let ConditionalOutcome::Changed { current } = result else {
        panic!("wrong version was accepted")
    };
    assert_eq!(current.map(|(value, _)| value), expected);
}

fn failure(error: StorageError) -> Error {
    Error::RustError(error.to_string())
}

pub async fn exercise(req: Request, env: &Env) -> Result<Response> {
    env.durable_object("PROBE_STORAGE")?.get_by_name("v2-contract")?.fetch_with_request(req).await
}
