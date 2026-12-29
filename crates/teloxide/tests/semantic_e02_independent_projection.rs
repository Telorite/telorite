#![cfg(feature = "event-ops")]
use telorite::dispatching::event_ops::{
    fold_needle, fold_text, text_fold_contains, NormalizedEvent, OpError,
};

fn class_projection(s: &str) -> String {
    // "_" represents the empty independent class sequence in this TSV projection.
    if s == "_" {
        return String::new();
    }
    // Independent representative alphabet: UCD letters/marks, ASCII
    // punctuation, formally unassigned U+0378. No runtime classifications used.
    s.chars()
        .map(|class| match class {
            'L' => 'q',
            'M' => '\u{05b0}',
            'S' => '-',
            'U' => '\u{0378}',
            _ => panic!("unknown class"),
        })
        .collect()
}
fn event(s: &str) -> NormalizedEvent {
    NormalizedEvent {
        event_kind: "message.created",
        bot_id: "synthetic".into(),
        chat_id: "1".into(),
        topic_id: None,
        event_id: "1".into(),
        message_id: Some(1),
        reply_message_id: None,
        occurred_at: 0,
        received_at: 0,
        revision: None,
        actor: None,
        actor_via_sender_chat: false,
        target: None,
        text: Some(s.into()),
        caption: None,
        reaction_actors: vec![],
    }
}
#[test]
fn independent_unicode_class_projection_and_pairs() {
    let rows: Vec<_> = include_str!("fixtures/cleanroom/semantic-e02-class-traces.tsv")
        .lines()
        .skip(1)
        .map(|row| row.split_once('\t').unwrap())
        .map(|(input, expected)| (class_projection(input), class_projection(expected)))
        .collect();
    assert_eq!(rows.len(), 341, "frozen independent class corpus");
    let mut pairs = 0;
    for (raw, expected) in &rows {
        assert_eq!(fold_text(raw), *expected, "independent class projection");
        assert_eq!(fold_text(expected), *expected, "prepared fixed point");
        if expected.is_empty() {
            assert_eq!(fold_needle(raw), Err(OpError::EmptyNeedle), "empty independent needle");
        } else {
            assert_eq!(fold_needle(raw), Ok(expected.clone()), "prepared independent needle");
        }
        for (haystack, normalized_haystack) in &rows {
            let expectation = !expected.is_empty() && normalized_haystack.contains(expected);
            let e = event(haystack);
            assert_eq!(text_fold_contains(&e, raw), expectation, "raw independent matching");
            assert_eq!(
                text_fold_contains(&e, expected),
                expectation,
                "prepared independent matching"
            );
            pairs += 1;
        }
    }
    assert_eq!(pairs, 116281);
}
#[test]
fn independent_hangul_recomposition_witness() {
    let raw = "\u{1100}-\u{1161}";
    let expected = "\u{ac00}";
    assert_eq!(fold_text(raw), expected, "NFKC after removing barrier");
    assert_eq!(fold_text(expected), expected, "fixed point");
    assert_eq!(fold_needle(raw), Ok(expected.into()));
    assert!(text_fold_contains(&event(expected), raw));
    assert!(text_fold_contains(&event(expected), expected));
}
