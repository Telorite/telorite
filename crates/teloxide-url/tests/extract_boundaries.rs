//! Fixed public extraction/parser boundaries. All inputs are inert strings;
//! these tests perform no network access.

use teloxide_url::{MAX_TEXT_BYTES, find_urls, is_email_address, parse_url, parse_whatwg_url};

#[test]
fn extraction_text_byte_limit_is_independently_pinned() {
    const LIMIT: usize = 32_768;
    const URL: &str = "https://example.org/path";
    assert_eq!(MAX_TEXT_BYTES, LIMIT);
    let inside = format!("{}{}", " ".repeat(LIMIT - URL.len()), URL);
    let found = find_urls(&inside);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].value, URL);
    assert_eq!(found[0].span, Some(LIMIT - URL.len()..LIMIT));

    let outside = format!("{}{URL}", " ".repeat(LIMIT));
    assert!(find_urls(&outside).is_empty());
    let split_char = format!("{}é{URL}", " ".repeat(LIMIT - 1));
    assert!(find_urls(&split_char).is_empty());
}

#[test]
fn scheme_requires_both_initial_ascii_letter_and_scheme_characters() {
    // These are already supported scheme-less generic syntax with synthetic
    // userinfo, not unknown URI schemes. No target is fetched.
    for (raw, expected) in [
        (
            "123:label@example.invalid",
            "https://123:label@example.invalid/",
        ),
        (
            "sample_label:plain@example.invalid",
            "https://sample_label:plain@example.invalid/",
        ),
    ] {
        assert_eq!(parse_url(raw).as_ref().map(|u| u.as_str()), Some(expected));
    }
    assert!(parse_url("sample-label:plain@example.invalid").is_none());
}

#[test]
fn telegram_url_requires_a_nonempty_path_or_host() {
    for raw in ["tg:", "TG:", "tg:?sample"] {
        // The generic parser permits an empty opaque path; Telegram policy
        // deliberately does not. Keep these two parser layers distinct.
        assert!(parse_whatwg_url(raw).is_ok(), "{raw}");
        assert!(parse_url(raw).is_none(), "{raw}");
    }
    for raw in ["tg:resolve", "tg://resolve"] {
        assert!(parse_url(raw).is_some(), "{raw}");
    }
    for raw in ["http://", "https://", "https:///"] {
        // WHATWG special HTTP schemes cannot represent a hostless URL.
        assert!(parse_whatwg_url(raw).is_err(), "{raw}");
        assert!(parse_url(raw).is_none(), "{raw}");
    }
}

#[test]
fn email_segments_measure_relative_length_and_count_each_separator() {
    let max_segment = "a".repeat(26);
    let max_final = "b".repeat(35);
    let local = format!("{max_segment}.{max_segment}+{max_final}");
    assert!(is_email_address(&format!("{local}@example.org")));
    for sep in ['.', '+'] {
        let too_long = "a".repeat(27);
        assert!(!is_email_address(&format!(
            "{max_segment}{sep}{too_long}{sep}b@example.org"
        )));
    }

    // Eleven parts (10 intermediate segments of length 26, plus the
    // final 35-byte segment) are valid: a maximum of 305 local bytes.
    let longest = format!("{}{max_final}", format!("{max_segment}.").repeat(10));
    assert_eq!(longest.len(), 305);
    assert!(is_email_address(&format!("{longest}@example.org")));
    for sep in ['.', '+'] {
        let prefix = format!("a{sep}");
        let eleven = format!("{}b@example.org", prefix.repeat(10));
        let twelve = format!("{}b@example.org", prefix.repeat(11));
        assert!(is_email_address(&eleven));
        assert!(!is_email_address(&twelve));
    }
    assert!(!is_email_address(&format!(
        "{}@example.org",
        "b".repeat(36)
    )));
}

#[test]
fn email_rejects_empty_or_repeated_delimiters_and_oversized_local_parts() {
    for raw in ["@example.org", "a@", "a@b@example.org", "a@example.org@"] {
        assert!(!is_email_address(raw), "{raw}");
    }
    for len in [511, 512, 513] {
        assert!(!is_email_address(&format!(
            "{}@example.org",
            "a".repeat(len)
        )));
    }
}
