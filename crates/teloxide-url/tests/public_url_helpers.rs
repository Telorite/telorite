//! Public URL helper contracts with fixed wire fixtures.
use teloxide_url::{
    escape_query_value, normalize_telegram_url, parse_telegram_link, time_url, user_mention_url,
    TelegramLink,
};
use url::Url;

#[test]
fn query_values_use_form_encoding_and_round_trip_as_one_value() {
    for (value, encoded) in [
        ("", ""),
        ("AZaz09-._*", "AZaz09-._*"),
        ("one two", "one+two"),
        ("+%?=&/#~", "%2B%25%3F%3D%26%2F%23%7E"),
        ("é 🦀", "%C3%A9+%F0%9F%A6%80"),
    ] {
        let actual = escape_query_value(value);
        assert_eq!(actual, encoded, "{value:?}");

        let url = Url::parse(&format!("https://example.test/?q={actual}")).unwrap();
        let pairs = url.query_pairs().collect::<Vec<_>>();
        assert_eq!(pairs.len(), 1);
        assert_eq!((pairs[0].0.as_ref(), pairs[0].1.as_ref()), ("q", value));
    }
}

#[test]
fn renderer_mentions_use_slashless_user_links_for_positive_ids() {
    assert!(user_mention_url(0).is_none());
    for id in [1, 42, u64::MAX] {
        let url = user_mention_url(id).unwrap();
        assert_eq!(url.as_str(), format!("tg://user?id={id}"));
        assert_eq!(parse_telegram_link(url.as_str()), Some(TelegramLink::UserId(id)));
    }
}

#[test]
fn time_builder_format_limit_is_inclusive_and_measured_in_bytes() {
    for format in ["x".repeat(127), "x".repeat(128), "é".repeat(64)] {
        let url = time_url(1, &format).unwrap();
        assert_eq!((url.scheme(), url.host_str()), ("tg", Some("time")));
        assert_eq!(
            url.query_pairs().collect::<Vec<_>>(),
            [("unix".into(), "1".into()), ("format".into(), format.into())]
        );
    }

    for format in [String::new(), "x".repeat(129), "é".repeat(65)] {
        assert!(time_url(1, &format).is_none());
    }
}

#[test]
fn alternate_channel_message_links_rebuild_to_canonical_path() {
    let canonical = "https://t.me/c/123/11";
    for raw in [
        canonical,
        "tg://privatepost?channel=123&post=11",
        "tg://privatepost?channel=-1000000000123&post=11",
        "tg://openmessage?chat_id=-1000000000123&message_id=11",
    ] {
        assert_eq!(normalize_telegram_url(raw).as_deref(), Some(canonical), "{raw}");
    }

    let direct = "tg://openmessage?user_id=123&message_id=11";
    assert_eq!(normalize_telegram_url(direct).as_deref(), Some(direct));
}
