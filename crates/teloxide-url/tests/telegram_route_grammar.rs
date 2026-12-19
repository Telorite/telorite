//! Public parser contracts for independent route segments and optional values.
use teloxide_url::{parse_telegram_link, BotStartKind, TelegramLink, TelegramLinkConfig};

#[test]
fn legacy_share_matches_both_path_segments_without_stealing_mini_apps() {
    let target = "https://fixture.example/page";
    for alias in ["msg/url", "MSG/URL", "share/url", "share"] {
        let raw = format!("https://t.me/{alias}?url={target}");
        assert_eq!(
            parse_telegram_link(&raw),
            Some(TelegramLink::Share { url: Some(target.into()) }),
            "{raw}"
        );
    }

    for (username, app) in [("msg", "tools"), ("alice", "url"), ("alice", "tools")] {
        let raw = format!("https://t.me/{username}/{app}?url={target}");
        assert_eq!(
            parse_telegram_link(&raw),
            Some(TelegramLink::BotStart {
                username: username.into(),
                kind: BotStartKind::StartApp,
                payload: String::new(),
                app: Some(app.into()),
            }),
            "{raw}"
        );
    }
}

#[test]
fn configured_hostname_requires_hostname_input_not_contact_or_authority() {
    for invalid in ["", "support@example.test", "example.test:443", "[::1]", "localhost"] {
        let config = TelegramLinkConfig::new([invalid]);
        assert!(config.extra_hosts().is_empty(), "{invalid:?}");
    }
    let config = TelegramLinkConfig::new([" HTTPS://WWW.Example.Test./prefix "]);
    assert_eq!(config.extra_hosts(), &["example.test"]);
}
