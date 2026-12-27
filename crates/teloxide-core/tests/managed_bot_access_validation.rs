#![cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]

mod support;

use std::{io::Write, time::Duration};

use serde_json::{json, Value};
use teloxide_core::{
    payloads::SetManagedBotAccessSettingsSetters,
    requests::{InvalidValueReason, Request, RequestValidationError, Requester},
    types::{True, UserId},
    Bot, RequestError,
};

const TIMEOUT: Duration = Duration::from_secs(5);

async fn bind() -> (Bot, tokio::net::TcpListener) {
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let client = reqwest::Client::builder().no_proxy().timeout(TIMEOUT).build().unwrap();
    let bot = Bot::with_client("123:test", client)
        .set_api_url(format!("http://{}/", listener.local_addr().unwrap()).parse().unwrap());
    (bot, listener)
}

#[tokio::test]
async fn managed_access_rejects_an_oversize_active_list_before_dispatch() {
    let (bot, listener) = bind().await;
    let request =
        bot.set_managed_bot_access_settings(UserId(1), true).added_user_ids((2..=12).map(UserId));
    for result in [request.send_ref().await, request.send().await] {
        let Err(RequestError::Validation(RequestValidationError::InvalidValue {
            path,
            reason: InvalidValueReason::MustBeInRange { min: 0, max: 10 },
        })) = result
        else {
            panic!("expected local range validation, got {result:?}");
        };
        assert_eq!(path.to_string(), "added_user_ids");
    }
    assert!(tokio::time::timeout(Duration::from_millis(10), listener.accept()).await.is_err());
}

async fn assert_wire(
    listener: &tokio::net::TcpListener,
    request: impl std::future::Future<Output = Result<True, RequestError>>,
    expected: Value,
) {
    let capture = async {
        let (stream, _) = tokio::time::timeout(TIMEOUT, listener.accept()).await.unwrap().unwrap();
        let mut stream = stream.into_std().unwrap();
        stream.set_nonblocking(false).unwrap();
        stream.set_write_timeout(Some(TIMEOUT)).unwrap();
        tokio::task::spawn_blocking(move || {
            let bytes = support::read_http_request(&mut stream);
            let request = std::str::from_utf8(&bytes).unwrap();
            let (headers, body) = request.split_once("\r\n\r\n").unwrap();
            assert_eq!(
                headers.lines().next().unwrap(),
                "POST /bot123:test/SetManagedBotAccessSettings HTTP/1.1"
            );
            let body = serde_json::from_str::<Value>(body).unwrap();
            let response = r#"{"ok":true,"result":true}"#;
            write!(
                stream,
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: \
                 {}\r\nConnection: close\r\n\r\n{response}",
                response.len()
            )
            .unwrap();
            body
        })
        .await
        .unwrap()
    };
    let (result, body) = tokio::join!(request, capture);
    assert!(result.is_ok(), "{result:?}");
    assert_eq!(body, expected);
}

#[tokio::test]
async fn managed_access_keeps_valid_or_ignored_lists_unchanged() {
    let (bot, listener) = bind().await;
    let settings = |restricted| bot.set_managed_bot_access_settings(UserId(1), restricted);
    for (req, expected) in [
        (settings(true), json!({"user_id":1, "is_access_restricted":true})),
        (
            settings(true).added_user_ids([]),
            json!({"user_id":1, "is_access_restricted":true, "added_user_ids":[]}),
        ),
        (
            settings(true).added_user_ids((2..=11).map(UserId)),
            json!({"user_id":1, "is_access_restricted":true, "added_user_ids":(2..=11).collect::<Vec<_>>()}),
        ),
        (
            settings(false).added_user_ids((2..=12).map(UserId)),
            json!({"user_id":1, "is_access_restricted":false, "added_user_ids":(2..=12).collect::<Vec<_>>()}),
        ),
    ] {
        assert_wire(&listener, req.send_ref(), expected).await;
    }
}
