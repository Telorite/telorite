#![cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]

mod support;

use std::{io::Write, time::Duration};

use serde_json::{json, Value};
use teloxide_core::{
    payloads::{AnswerPreCheckoutQuerySetters, AnswerShippingQuerySetters},
    requests::{Request, RequestValidationError, Requester},
    types::{LabeledPrice, PreCheckoutQueryId, ShippingOption, ShippingQueryId, True},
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

fn assert_rejected(res: Result<True, RequestError>, field: &str) {
    let Err(RequestError::Validation(RequestValidationError::InvalidValue { path, .. })) = res
    else {
        panic!("expected local validation of {field}, got {res:?}");
    };
    assert_eq!(path.to_string(), field);
}

#[tokio::test]
async fn conditional_invalid_payment_fields_never_dispatch() {
    let (bot, listener) = bind().await;
    let shipping = |ok| bot.answer_shipping_query(ShippingQueryId("42".into()), ok);
    let checkout = |ok| bot.answer_pre_checkout_query(PreCheckoutQueryId("43".into()), ok);

    assert_rejected(shipping(true).error_message("irrelevant").send().await, "shipping_options");
    assert_rejected(shipping(false).shipping_options([]).send_ref().await, "error_message");
    assert_rejected(shipping(false).error_message("").send().await, "error_message");
    assert_rejected(checkout(false).send().await, "error_message");
    assert_rejected(checkout(false).error_message("").send_ref().await, "error_message");
    // All rejected futures have returned, so no first connection should be queued.
    assert!(tokio::time::timeout(Duration::from_millis(10), listener.accept()).await.is_err());
}

async fn assert_wire(
    listener: &tokio::net::TcpListener,
    request: impl std::future::Future<Output = Result<True, RequestError>>,
    method: &str,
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
            let body = serde_json::from_str::<Value>(body).unwrap();
            let response = r#"{"ok":true,"result":true}"#;
            write!(
                stream,
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: \
                 {}\r\nConnection: close\r\n\r\n{response}",
                response.len()
            )
            .unwrap();
            (headers.lines().next().unwrap().to_owned(), body)
        })
        .await
        .unwrap()
    };
    let (result, (line, body)) = tokio::join!(request, capture);
    assert!(result.is_ok(), "{result:?}");
    assert_eq!(line, format!("POST /bot123:test/{method} HTTP/1.1"));
    assert_eq!(body, expected);
}

#[tokio::test]
async fn conditional_valid_payment_fields_reach_http_unchanged() {
    let (bot, listener) = bind().await;
    let shipping = |ok| bot.answer_shipping_query(ShippingQueryId("42".into()), ok);
    let checkout = |ok| bot.answer_pre_checkout_query(PreCheckoutQueryId("43".into()), ok);
    for (req, expected) in [
        (
            shipping(true).shipping_options([]).error_message(""),
            json!({"shipping_query_id":"42", "ok":true, "shipping_options":[], "error_message":""}),
        ),
        (
            shipping(true).shipping_options([ShippingOption::new(
                "pickup",
                "Pickup",
                [LabeledPrice { label: "Pickup".into(), amount: 100 }],
            )]),
            json!({"shipping_query_id":"42", "ok":true, "shipping_options":[{"id":"pickup","title":"Pickup","prices":[{"label":"Pickup","amount":100}]}]}),
        ),
        (
            shipping(false).error_message(" "),
            json!({"shipping_query_id":"42", "ok":false, "error_message":" "}),
        ),
    ] {
        assert_wire(&listener, req.send_ref(), "AnswerShippingQuery", expected).await;
    }
    for (req, expected) in [
        (checkout(true), json!({"pre_checkout_query_id":"43", "ok":true})),
        (
            checkout(true).error_message(""),
            json!({"pre_checkout_query_id":"43", "ok":true, "error_message":""}),
        ),
        (
            checkout(false).error_message(" "),
            json!({"pre_checkout_query_id":"43", "ok":false, "error_message":" "}),
        ),
    ] {
        assert_wire(&listener, req.send(), "AnswerPreCheckoutQuery", expected).await;
    }
}
