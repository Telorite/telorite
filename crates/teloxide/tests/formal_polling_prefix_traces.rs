//! Independent trace matrix from the frozen PollingProtocol contract.
//! An ACK can confirm only the admitted prefix, not merely fetched updates.
mod support;
use futures::StreamExt;
use serde_json::{json, Value};
use std::{
    collections::BTreeSet,
    io::Write,
    sync::{Arc, Mutex},
    time::Duration,
};
use support::read_http_request;
use telorite::{
    prelude::*,
    update_listeners::{
        AdmissionUnconfirmed, AsUpdateStream, DurablePollingError, Polling, UpdateListener,
    },
};
use tokio::{
    net::TcpListener,
    sync::{oneshot, Notify},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Stop,
    Resume,
    Reject,
    PendingStop,
    PendingDrop,
}
struct Exchange {
    offset: u32,
    final_ack: bool,
    result: Vec<u32>,
    confirmed_at_wire: Vec<u32>,
}

async fn serve(
    listener: TcpListener,
    exchanges: Vec<Exchange>,
    done: oneshot::Receiver<()>,
    confirmed: Arc<Mutex<Vec<u32>>>,
) {
    // Independent wire journal: only IDs actually returned by an earlier
    // mock response can be acknowledged by a later request. The synthetic
    // admission receipt log is separate from the fetched set.
    let mut previously_fetched = BTreeSet::new();
    for x in exchanges {
        let fetched = previously_fetched.clone();
        let response_ids = x.result.clone();
        let (socket, _) = listener.accept().await.unwrap();
        let mut socket = socket.into_std().unwrap();
        socket.set_nonblocking(false).unwrap();
        let confirmed = confirmed.clone();
        tokio::task::spawn_blocking(move || {
            socket.set_write_timeout(Some(Duration::from_secs(2))).unwrap();
            let raw = read_http_request(&mut socket);
            let (_, body) = std::str::from_utf8(&raw).unwrap().split_once("\r\n\r\n").unwrap();
            let req: Value = serde_json::from_str(body).unwrap();
            let offset = req["offset"].as_i64().expect("numeric polling offset on wire");
            let receipts = confirmed.lock().unwrap();
            assert!(
                fetched.iter().all(|id| { i64::from(*id) >= offset || receipts.contains(id) }),
                "wire ACK included a fetched update without a confirmed receipt"
            );
            assert_eq!(
                req["offset"],
                json!(x.offset),
                "wire ACK is bounded by the independent durable prefix"
            );
            assert_eq!(
                &*receipts, &x.confirmed_at_wire,
                "wire request preceded completion of the independent admission prefix"
            );
            drop(receipts);
            if x.final_ack {
                assert_eq!(req["limit"], json!(1));
                assert_eq!(req["timeout"], json!(0));
            }
            let updates: Vec<_> =
                x.result.iter().map(|id| json!({"update_id": id, "future_update": {}})).collect();
            let body = json!({"ok": true, "result": updates}).to_string();
            write!(
                socket,
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: \
                 {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            )
            .unwrap();
        })
        .await
        .unwrap();
        previously_fetched.extend(response_ids);
    }
    tokio::pin!(done);
    tokio::select! {
        r = &mut done => r.unwrap(),
        r = listener.accept() => panic!("unexpected extra request after independent wire trace: {r:?}"),
    }
    assert!(
        tokio::time::timeout(Duration::from_millis(40), listener.accept()).await.is_err(),
        "late unexpected request"
    );
}

async fn trace(ids: &[u32], prefix: usize, end: End, expected_acks: &[u32]) {
    assert!(prefix > 0 && prefix <= ids.len());
    if end != End::Stop {
        assert!(prefix < ids.len());
    }
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap()).parse().unwrap();
    let admitted = Arc::new(Mutex::new(Vec::new()));
    let entered = Arc::new(Notify::new());
    let last = ids[prefix - 1] + 1;
    let fault = ids.get(prefix).copied();
    let mut exchanges = vec![Exchange {
        offset: 0,
        final_ack: false,
        result: ids.to_vec(),
        confirmed_at_wire: vec![],
    }];
    match end {
        End::Stop => exchanges.push(Exchange {
            offset: last,
            final_ack: true,
            result: ids.get(prefix).copied().into_iter().collect(),
            confirmed_at_wire: ids[..prefix].to_vec(),
        }),
        End::Resume => {
            exchanges.push(Exchange {
                offset: last,
                final_ack: false,
                result: ids[prefix..].to_vec(),
                confirmed_at_wire: ids[..prefix].to_vec(),
            });
            exchanges.push(Exchange {
                offset: ids[ids.len() - 1] + 1,
                final_ack: true,
                result: vec![],
                confirmed_at_wire: ids.to_vec(),
            });
        }
        _ => {}
    }
    assert_eq!(exchanges.iter().skip(1).map(|x| x.offset).collect::<Vec<_>>(), expected_acks);
    let (done_tx, done_rx) = oneshot::channel();
    let server = tokio::spawn(serve(listener, exchanges, done_rx, admitted.clone()));
    let client = reqwest::Client::builder()
        .no_proxy()
        .redirect(reqwest::redirect::Policy::none())
        .build()
        .unwrap();
    let mut polling = Polling::builder(Bot::with_client("123:offline", client).set_api_url(url))
        .backoff_strategy(|_| Duration::ZERO)
        .try_build_durable({
            let admitted = admitted.clone();
            let entered = entered.clone();
            move |upd| {
                let admitted = admitted.clone();
                let entered = entered.clone();
                async move {
                    if Some(upd.id.0) == fault {
                        match end {
                            End::Reject => return Err(AdmissionUnconfirmed),
                            End::PendingStop | End::PendingDrop => {
                                entered.notify_one();
                                return std::future::pending().await;
                            }
                            _ => {}
                        }
                    }
                    admitted.lock().unwrap().push(upd.id.0);
                    Ok(())
                }
            }
        })
        .unwrap();
    tokio::time::timeout(Duration::from_secs(6), async {
        let stop = polling.stop_token();
        let mut stream = Box::pin(polling.as_stream());
        for &id in &ids[..prefix] {
            assert_eq!(stream.next().await.unwrap().unwrap().id.0, id);
        }
        assert_eq!(&*admitted.lock().unwrap(), &ids[..prefix]);
        match end {
            End::Stop => {
                stop.stop();
                assert!(stream.next().await.is_none());
                assert!(stream.next().await.is_none());
            }
            End::Resume => {
                drop(stream);
                let stop = polling.stop_token();
                let mut stream = Box::pin(polling.as_stream());
                for &id in &ids[prefix..] {
                    assert_eq!(stream.next().await.unwrap().unwrap().id.0, id);
                }
                stop.stop();
                assert!(stream.next().await.is_none());
            }
            failure => {
                if failure == End::Reject {
                    assert!(matches!(
                        stream.next().await,
                        Some(Err(DurablePollingError::Admission(_)))
                    ));
                    assert!(stream.next().await.is_none());
                } else {
                    tokio::select! {
                        x = stream.next() => panic!("pending admission completed: {x:?}"),
                        _ = entered.notified() => {}
                    }
                    if failure == End::PendingStop {
                        stop.stop();
                        assert!(matches!(
                            stream.next().await,
                            Some(Err(DurablePollingError::Admission(_)))
                        ));
                        assert!(stream.next().await.is_none());
                    }
                }
                drop(stream);
                let mut next = Box::pin(polling.as_stream());
                assert!(matches!(next.next().await, Some(Err(DurablePollingError::Admission(_)))));
                assert!(next.next().await.is_none());
            }
        }
        let expected = if end == End::Resume { ids } else { &ids[..prefix] };
        assert_eq!(&*admitted.lock().unwrap(), expected);
        done_tx.send(()).unwrap();
        server.await.unwrap();
    })
    .await
    .unwrap_or_else(|_| panic!("trace timeout: ids={ids:?} prefix={prefix} end={end:?}"));
}

#[tokio::test]
async fn independent_prefix_interleavings() {
    let mut traces = 0;
    for row in include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/async-protocol-traces.tsv"
    ))
    .lines()
    .filter(|x| x.starts_with("polling\t"))
    {
        let cols: Vec<_> = row.split('\t').collect();
        assert_eq!(cols.len(), 5);
        let ids: Vec<u32> = cols[1].split(',').map(|x| x.parse().unwrap()).collect();
        let prefix: usize = cols[2].parse().unwrap();
        let end = match cols[3] {
            "stop" => End::Stop,
            "resume" => End::Resume,
            "reject" => End::Reject,
            "pending_stop" => End::PendingStop,
            "pending_drop" => End::PendingDrop,
            _ => panic!("invalid model row"),
        };
        let acks: Vec<u32> =
            cols[4].split(',').filter(|x| *x != "-").map(|x| x.parse().unwrap()).collect();
        trace(&ids, prefix, end, &acks).await;
        println!("TRACE {row}");
        traces += 1;
    }
    assert_eq!(traces, 32);
    println!("independent polling durable prefix traces: {traces}");
}

// Both ordinary re-poll and final shutdown acknowledge only a confirmed
// prefix. Adjacent IDs make even a one-step over-advance observable; a
// gapped-only corpus would miss this precise safety boundary.
#[tokio::test]
async fn independent_wire_repoll_ack_excludes_unconfirmed_prefix() {
    // At the second ordinary request, 10 is confirmed, 11 and 12 fetched.
    trace(&[10, 11, 12], 1, End::Resume, &[11, 13]).await;
}

#[tokio::test]
async fn independent_wire_final_ack_excludes_unconfirmed_prefix() {
    // At the final request, 10 and 11 are confirmed, 12 only fetched.
    trace(&[10, 11, 12], 2, End::Stop, &[12]).await;
}

// A failed receipt is indistinguishable to the owner whether the store
// committed before losing its reply or did not commit at all. The new
// owner receives explicit replay; the fixture ledger, not the listener,
// provides idempotence. IDs deliberately have gaps.
#[tokio::test]
async fn independent_unknown_receipt_requires_fresh_owner_and_replay() {
    for committed_without_receipt in [false, true] {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let url: reqwest::Url =
            format!("http://{}", listener.local_addr().unwrap()).parse().unwrap();
        let ledger = Arc::new(Mutex::new(BTreeSet::new()));
        let confirmed = Arc::new(Mutex::new(Vec::new()));
        let attempts = Arc::new(Mutex::new(Vec::new()));
        let (done_tx, done_rx) = oneshot::channel();
        let server = tokio::spawn(serve(
            listener,
            vec![
                Exchange {
                    offset: 0,
                    final_ack: false,
                    result: vec![10, 30, 50],
                    confirmed_at_wire: vec![],
                },
                Exchange {
                    offset: 0,
                    final_ack: false,
                    result: vec![10, 30, 50],
                    confirmed_at_wire: vec![10],
                },
                Exchange {
                    offset: 51,
                    final_ack: true,
                    result: vec![70],
                    confirmed_at_wire: vec![10, 10, 30, 50],
                },
            ],
            done_rx,
            confirmed.clone(),
        ));
        let client = reqwest::Client::builder()
            .no_proxy()
            .redirect(reqwest::redirect::Policy::none())
            .build()
            .unwrap();
        tokio::time::timeout(Duration::from_secs(8), async {
            for owner in [1, 2] {
                let mut polling = Polling::builder(
                    Bot::with_client("123:offline", client.clone()).set_api_url(url.clone()),
                )
                .backoff_strategy(|_| Duration::ZERO)
                .try_build_durable({
                    let ledger = ledger.clone();
                    let confirmed = confirmed.clone();
                    let attempts = attempts.clone();
                    move |upd| {
                        let id = upd.id.0;
                        let unknown = owner == 1 && id == 30;
                        let fresh = if !unknown || committed_without_receipt {
                            ledger.lock().unwrap().insert(id)
                        } else {
                            false
                        };
                        attempts.lock().unwrap().push((owner, id, fresh));
                        let result = if unknown {
                            Err(AdmissionUnconfirmed)
                        } else {
                            confirmed.lock().unwrap().push(id);
                            Ok(())
                        };
                        std::future::ready(result)
                    }
                })
                .unwrap();
                let stop = polling.stop_token();
                let mut stream = Box::pin(polling.as_stream());
                assert_eq!(stream.next().await.unwrap().unwrap().id.0, 10);
                if owner == 1 {
                    assert!(
                        matches!(stream.next().await, Some(Err(DurablePollingError::Admission(_)))),
                        "unknown receipt must poison its owner regardless of store contents"
                    );
                    stop.stop();
                    assert!(stream.next().await.is_none());
                    drop(stream);
                    let mut recreated = Box::pin(polling.as_stream());
                    assert!(
                        matches!(
                            recreated.next().await,
                            Some(Err(DurablePollingError::Admission(_)))
                        ),
                        "stream recreation must not clear an unconfirmed admission"
                    );
                    assert!(recreated.next().await.is_none());
                    assert_eq!(&*confirmed.lock().unwrap(), &[10]);
                    assert_eq!(ledger.lock().unwrap().contains(&30), committed_without_receipt);
                } else {
                    for id in [30, 50] {
                        assert_eq!(stream.next().await.unwrap().unwrap().id.0, id);
                    }
                    stop.stop();
                    assert!(stream.next().await.is_none());
                    assert!(stream.next().await.is_none());
                }
            }
            assert_eq!(*ledger.lock().unwrap(), BTreeSet::from([10, 30, 50]));
            assert_eq!(
                &*attempts.lock().unwrap(),
                &[
                    (1, 10, true),
                    (1, 30, committed_without_receipt),
                    (2, 10, false),
                    (2, 30, !committed_without_receipt),
                    (2, 50, true),
                ]
            );
            assert_eq!(&*confirmed.lock().unwrap(), &[10, 10, 30, 50]);
            done_tx.send(()).unwrap();
            server.await.unwrap();
        })
        .await
        .expect("fresh-owner replay and wire trace complete");
    }
}
