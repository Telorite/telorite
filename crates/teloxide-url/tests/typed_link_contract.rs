//! Typed link contracts, independent of plain-text extraction and byte
//! normalization. Route spellings: https://core.telegram.org/api/links ; local DTO policy: ../SPEC.md.

use teloxide_url::{
    message_url_username, parse_telegram_link, parse_telegram_link_with_config,
    private_message_url, privatepost_url, resolve_post_url, story_url, TelegramLink,
    TelegramLinkConfig, TelegramPeer,
};

fn profile() -> TelegramLink {
    TelegramLink::Profile { username: "alice".into() }
}

fn message(
    peer: TelegramPeer,
    message_id: i32,
    topic_id: Option<i32>,
    comment_id: Option<i32>,
    thread_id: Option<i32>,
) -> TelegramLink {
    TelegramLink::Message { peer, message_id, topic_id, comment_id, thread_id }
}

fn other(route: &str) -> TelegramLink {
    TelegramLink::Other { route: route.into() }
}

#[test]
fn positive_message_ids_and_topic_fields_are_distinct_from_absent_or_zero() {
    let username = || TelegramPeer::Username("alice".into());
    let channel = || TelegramPeer::ChatId(-1_000_000_000_123);
    for id in [1, i32::MAX] {
        let cases = [
            (format!("https://t.me/alice/{id}"), message(username(), id, None, None, None)),
            (format!("https://t.me/alice/7/{id}"), message(username(), id, Some(7), None, None)),
            (format!("https://t.me/c/123/{id}"), message(channel(), id, None, None, None)),
            (format!("https://t.me/c/123/7/{id}"), message(channel(), id, Some(7), None, None)),
            (
                format!("tg://resolve?domain=alice&post={id}"),
                message(username(), id, None, None, None),
            ),
            (
                format!("tg://privatepost?channel=123&post={id}"),
                message(channel(), id, None, None, None),
            ),
            (
                format!("tg://openmessage?chat_id=-1000000000123&message_id={id}"),
                message(channel(), id, None, None, None),
            ),
        ];
        for (raw, expected) in cases {
            assert_eq!(parse_telegram_link(&raw), Some(expected), "{raw}");
        }
    }

    for id in ["0", "-1", "2147483648"] {
        let cases = [
            (format!("https://t.me/alice/{id}"), other(&format!("alice/{id}"))),
            (format!("https://t.me/alice/{id}/7"), other(&format!("alice/{id}/7"))),
            (format!("https://t.me/c/123/{id}"), other(&format!("c/123/{id}"))),
            (format!("https://t.me/c/123/{id}/7"), other(&format!("c/123/{id}/7"))),
            (format!("tg://resolve?domain=alice&post={id}"), profile()),
            (format!("tg://privatepost?channel=123&post={id}"), other("privatepost")),
            (
                format!("tg://openmessage?chat_id=-1000000000123&message_id={id}"),
                other("openmessage"),
            ),
        ];
        for (raw, expected) in cases {
            assert_eq!(parse_telegram_link(&raw), Some(expected), "{raw}");
        }
    }

    for id in [1, i32::MAX] {
        let expected = Some(TelegramLink::Story { username: "alice".into(), story_id: id });
        assert_eq!(parse_telegram_link(&format!("https://t.me/alice/s/{id}")), expected);
        assert_eq!(parse_telegram_link(story_url("alice", id).unwrap().as_str()), expected);
    }
    assert_eq!(parse_telegram_link("https://t.me/alice/s/0"), Some(other("alice/s/0")));
    assert_eq!(parse_telegram_link("tg://resolve?domain=alice&story=0"), Some(profile()));
}

#[test]
fn optional_numeric_context_is_independently_parsed_and_validated() {
    let routes = [
        ("https://t.me/alice/11", TelegramPeer::Username("alice".into()), None),
        ("https://t.me/alice/7/11", TelegramPeer::Username("alice".into()), Some(7)),
        ("https://t.me/c/123/7/11", TelegramPeer::ChatId(-1_000_000_000_123), Some(7)),
        ("tg://resolve?domain=alice&post=11", TelegramPeer::Username("alice".into()), None),
        ("tg://privatepost?channel=123&post=11", TelegramPeer::ChatId(-1_000_000_000_123), None),
        ("tg://openmessage?user_id=123&message_id=11", TelegramPeer::ChatId(123), None),
    ];
    let values = [
        None,
        Some(("0", None)),
        Some(("-1", None)),
        Some(("2147483648", None)),
        Some(("text", None)),
        Some(("1", Some(1))),
        Some(("2147483647", Some(i32::MAX))),
    ];
    for (base, peer, topic) in routes {
        for comment in values {
            for thread in values {
                let mut raw = base.to_owned();
                for (key, value) in [("comment", comment), ("thread", thread)] {
                    if let Some((value, _)) = value {
                        raw.push(if raw.contains('?') { '&' } else { '?' });
                        raw.push_str(&format!("{key}={value}"));
                    }
                }
                let expected = message(
                    peer.clone(),
                    11,
                    topic,
                    comment.and_then(|(_, n)| n),
                    thread.and_then(|(_, n)| n),
                );
                assert_eq!(parse_telegram_link(&raw), Some(expected), "{raw}");
            }
        }
    }

    for option in [Some(0), Some(-1)] {
        assert!(message_url_username("alice", 11, option, None, None).is_none());
        assert!(private_message_url(123, 11, option, None, None).is_none());
        for (comment, thread) in [(option, None), (None, option), (option, option)] {
            assert!(message_url_username("alice", 11, None, comment, thread).is_none());
            assert!(private_message_url(123, 11, None, comment, thread).is_none());
            assert!(resolve_post_url("alice", 11, thread, comment).is_none());
            assert!(privatepost_url(123, 11, thread, comment).is_none());
        }
    }
}

#[test]
fn join_spellings_agree_without_resolving_hashes() {
    for hash in ["Synthetic_A9", "Fixture-42", "123_456"] {
        let expected = Some(TelegramLink::Invite { hash: hash.into() });
        for raw in [
            format!("tg://join?invite={hash}"),
            format!("https://t.me/joinchat/{hash}"),
            format!("https://t.me/+{hash}"),
        ] {
            assert_eq!(parse_telegram_link(&raw), expected, "{raw}");
        }
    }
    for raw in ["tg://join", "tg://join?invite="] {
        assert_eq!(parse_telegram_link(raw), Some(other("join")), "{raw}");
    }
    assert_eq!(parse_telegram_link("https://t.me/joinchat"), Some(other("joinchat")));
    assert_eq!(
        parse_telegram_link("https://t.me/joinchat/Synthetic_A9/extra"),
        Some(other("joinchat/Synthetic_A9/extra"))
    );
    assert_eq!(parse_telegram_link("https://t.me/+"), Some(other("+")));
    assert_eq!(
        parse_telegram_link("https://t.me/+123"),
        Some(TelegramLink::AmbiguousPlus { value: "123".into() })
    );
}

#[test]
fn private_post_bare_and_signed_ids_have_the_same_peer() {
    for (bare, signed) in [
        (1_i64, -1_000_000_000_001_i64),
        (123, -1_000_000_000_123),
        (999_999_999_999, -1_999_999_999_999),
    ] {
        let expected = Some(message(TelegramPeer::ChatId(signed), 11, None, None, None));
        for raw in [
            format!("https://t.me/c/{bare}/11"),
            format!("tg://privatepost?channel={bare}&post=11"),
            format!("tg://privatepost?channel={signed}&post=11"),
            format!("tg://openmessage?chat_id={signed}&message_id=11"),
        ] {
            assert_eq!(parse_telegram_link(&raw), expected, "{raw}");
        }
    }
    for channel in [0_i64, -1, 1_000_000_000_000, -1_000_000_000_000, -2_000_000_000_000] {
        let raw = format!("tg://privatepost?channel={channel}&post=11");
        assert_eq!(parse_telegram_link(&raw), Some(other("privatepost")), "{raw}");
    }
    assert_eq!(
        parse_telegram_link("tg://openmessage?chat_id=0&message_id=11"),
        Some(other("openmessage"))
    );
    assert_eq!(
        parse_telegram_link("tg://openmessage?chat_id=0&user_id=29&message_id=11"),
        Some(message(TelegramPeer::ChatId(29), 11, None, None, None))
    );
    assert_eq!(parse_telegram_link("tg://user?id=0"), Some(other("user")));
    assert_eq!(parse_telegram_link("tg://user?id=1"), Some(TelegramLink::UserId(1)));
}

#[test]
fn configured_hosts_are_normalized_deduplicated_and_explicit() {
    let cfg = TelegramLinkConfig::new([
        " HTTPS://WWW.Alpha.Example./prefix ",
        "alpha.example",
        "",
        "localhost",
        "beta.example:9443",
        "https://Gamma.Example/prefix",
    ])
    .with_extra_host("www.gamma.example.");
    assert_eq!(cfg.extra_hosts(), &["alpha.example", "gamma.example"]);
    for raw in ["https://alpha.example/alice", "https://WWW.GAMMA.EXAMPLE./alice"] {
        assert_eq!(parse_telegram_link(raw), None, "{raw}");
        assert_eq!(parse_telegram_link_with_config(raw, &cfg), Some(profile()), "{raw}");
    }
    for raw in ["https://beta.example/alice", "https://sub.alpha.example/alice"] {
        assert_eq!(parse_telegram_link_with_config(raw, &cfg), None, "{raw}");
    }
    assert_eq!(parse_telegram_link_with_config("https://t.me/alice", &cfg), Some(profile()));
}
