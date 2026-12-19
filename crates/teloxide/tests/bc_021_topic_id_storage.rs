#![cfg(all(
    not(target_arch = "wasm32"),
    feature = "bincode-serializer",
    any(feature = "sqlite-storage-nativetls", feature = "sqlite-storage-rustls")
))]

use std::{
    fs,
    path::{Path, PathBuf},
};

use sqlx::sqlite::{SqliteConnectOptions, SqlitePoolOptions};
use telorite::{
    dispatching::dialogue::{
        serializer::{Bincode, Json},
        Serializer, SqliteStorage, Storage,
    },
    types::{ChatId, TopicId},
};

// A synthetic application state with the v0.20.0 transparent i32
// representation.
type Legacy = (i32, Vec<u32>);
type Current = (TopicId, Vec<u32>);

const COLLISION: [u8; 16] = [7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "telorite-topic-storage-{}-{:016x}",
            std::process::id(),
            rand::random::<u64>()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

async fn rows_read_only(path: &Path) -> Vec<(i64, Vec<u8>)> {
    let pool = SqlitePoolOptions::new()
        .max_connections(1)
        .connect_with(SqliteConnectOptions::new().filename(path).read_only(true))
        .await
        .unwrap();
    let rows = sqlx::query_as("SELECT chat_id, dialogue FROM teloxide_dialogues ORDER BY chat_id")
        .fetch_all(&pool)
        .await
        .unwrap();
    pool.close().await;
    rows
}

// This is an application-specific example, not a generic store migrator.
async fn migrate_known_legacy_rows(
    source: &[(i64, Vec<u8>)],
    new_path: &Path,
) -> Result<(), Box<dyn std::error::Error>> {
    assert!(!new_path.exists());
    let converted = source
        .iter()
        .map(|(chat, bytes)| {
            let (id, values): Legacy = Bincode.deserialize(bytes)?;
            Ok::<_, <Bincode as Serializer<Legacy>>::Error>((
                ChatId(*chat),
                (TopicId(i64::from(id)), values),
            ))
        })
        .collect::<Result<Vec<(ChatId, Current)>, _>>()?;

    let destination = SqliteStorage::open(new_path.to_str().unwrap(), Json).await?;
    for (chat, current) in converted {
        destination.clone().update_dialogue(chat, current).await?;
    }
    Ok(())
}

#[test]
fn same_bincode_bytes_have_two_valid_topic_state_meanings() {
    // The audited v0.20.0 SQLite BLOB for (TopicId(7), vec![0_u32]).
    // Both meanings use every byte; a strict end-of-input check cannot choose.
    let old: Legacy = Bincode.deserialize(&COLLISION).unwrap();
    let current: Current = Bincode.deserialize(&COLLISION).unwrap();
    assert_eq!(old, (7, vec![0]));
    assert_eq!(current, (TopicId(4_294_967_303), vec![]));
    assert_eq!(Bincode.serialize(&old).unwrap(), COLLISION);
    assert_eq!(Bincode.serialize(&current).unwrap(), COLLISION);
}

#[tokio::test]
async fn known_legacy_topic_dialogues_migrate_to_a_distinct_sqlite_file() {
    let dir = TempDir::new();
    let old_path = dir.0.join("schema-v0.20.sqlite");
    let new_path = dir.0.join("schema-v0.21.sqlite");
    let legacy_rows: [(i64, Legacy); 5] = [
        (-100, (i32::MIN, vec![1, 2])),
        (1, (7, vec![0])),
        (2, (7, vec![])),
        (3, (7, vec![1])),
        (4, (i32::MAX, vec![3])),
    ];

    let legacy = SqliteStorage::open(old_path.to_str().unwrap(), Bincode).await.unwrap();
    for (chat, state) in &legacy_rows {
        legacy.clone().update_dialogue(ChatId(*chat), state.clone()).await.unwrap();
    }
    drop(legacy);

    // In production the provenance must be established before decoding.
    // Here the fixture above exclusively wrote the old schema; never try a
    // Current decode of these rows, and do not open them with dialogue entry.
    assert!(!new_path.exists());
    let source = rows_read_only(&old_path).await;
    assert_eq!(source.len(), legacy_rows.len());
    assert_eq!(source[1], (1, COLLISION.to_vec()));

    migrate_known_legacy_rows(&source, &new_path).await.unwrap();

    let reopened = SqliteStorage::open(new_path.to_str().unwrap(), Json).await.unwrap();
    let stored_rows = rows_read_only(&new_path).await;
    assert_eq!(stored_rows.len(), legacy_rows.len());
    for ((actual_chat, _), (expected_chat, (id, values))) in stored_rows.iter().zip(&legacy_rows) {
        assert_eq!(actual_chat, expected_chat);
        let current: Option<Current> =
            reopened.clone().get_dialogue(ChatId(*actual_chat)).await.unwrap();
        assert_eq!(current, Some((TopicId(i64::from(*id)), values.clone())));
    }
    assert_eq!(rows_read_only(&old_path).await, source);
}

#[tokio::test]
async fn malformed_legacy_row_keeps_source_and_never_opens_destination() {
    let dir = TempDir::new();
    let old_path = dir.0.join("schema-v0.20.sqlite");
    let new_path = dir.0.join("schema-v0.21.sqlite");

    let legacy = SqliteStorage::open(old_path.to_str().unwrap(), Bincode).await.unwrap();
    legacy.clone().update_dialogue(ChatId(1), (7_i32, vec![0_u32])).await.unwrap();
    // Insert another row with a BLOB too short to hold the old TopicId alone.
    legacy.update_dialogue(ChatId(2), 7_u8).await.unwrap();

    let source = rows_read_only(&old_path).await;
    assert_eq!(source, [(1, COLLISION.to_vec()), (2, vec![7])]);
    assert!(migrate_known_legacy_rows(&source, &new_path).await.is_err());
    assert!(!new_path.exists());
    assert_eq!(rows_read_only(&old_path).await, source);
}
