use serde_json::{json, Value};
use teloxide_core::types::{MaybeInaccessibleMessage, Message, Timestamp, UntilDate, WebhookInfo};

fn wire_message(date: i64) -> Value {
    json!({"message_id": 1, "date": date, "chat":{"type":"private","id":9,"first_name":"T"}})
}

#[test]
fn integer_wire_matrix_is_unchanged_in_json_and_cbor() {
    for seconds in [
        Timestamp::MIN.as_second(),
        -62_167_219_200,
        -2,
        -1,
        0,
        1,
        1_767_225_600,
        Timestamp::MAX.as_second(),
    ] {
        let wire = wire_message(seconds);
        let decoded: Message = serde_json::from_value(wire.clone()).unwrap();
        assert_eq!(decoded.date, Timestamp::from_second(seconds).unwrap());
        assert_eq!(serde_json::to_value(&decoded).unwrap()["date"], seconds);
        let mut bytes = vec![];
        ciborium::into_writer(&wire, &mut bytes).unwrap();
        let cbor: Message = ciborium::from_reader(bytes.as_slice()).unwrap();
        assert_eq!(decoded.date, cbor.date);
        let wrapped: MaybeInaccessibleMessage = serde_json::from_value(wire).unwrap();
        assert_eq!(wrapped.regular_message().is_none(), seconds == 0);
    }
}

#[test]
fn signed_fractional_values_keep_floor_not_truncation() {
    for (sec, nanos, expected) in
        [(0, -1, -1), (-1, -1, -2), (-1, 999_999_999, -1), (0, 1, 0), (1, 1, 1)]
    {
        let stamp = Timestamp::new(sec, nanos).unwrap();
        let mut message: Message = serde_json::from_value(wire_message(2)).unwrap();
        message.date = stamp;
        assert_eq!(serde_json::to_value(&message).unwrap()["date"], expected);
        assert_eq!(serde_json::to_value(UntilDate::Date(stamp)).unwrap(), expected);
    }
}

#[test]
fn out_of_range_dates_are_not_clamped_or_reinterpreted_as_zero() {
    for seconds in
        [Timestamp::MIN.as_second() - 1, Timestamp::MAX.as_second() + 1, i64::MIN, i64::MAX]
    {
        assert!(serde_json::from_value::<Message>(wire_message(seconds)).is_err());
        assert!(serde_json::from_value::<UntilDate>(json!(seconds)).is_err());
    }
}

#[test]
fn absent_and_explicit_optional_dates_have_their_original_wire_shape() {
    let source = json!({"url":"","has_custom_certificate":false,"pending_update_count":0});
    for date in [None, Some(-1), Some(0), Some(1_767_225_600)] {
        let mut wire = source.clone();
        if let Some(value) = date {
            wire["last_error_date"] = json!(value);
        }
        let decoded: WebhookInfo = serde_json::from_value(wire).unwrap();
        assert_eq!(
            decoded.last_error_date,
            date.map(|value| Timestamp::from_second(value).unwrap())
        );
        assert_eq!(
            serde_json::to_value(decoded).unwrap().get("last_error_date").cloned(),
            date.map(|v| json!(v))
        );
    }
}
