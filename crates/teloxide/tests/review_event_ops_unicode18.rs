#![cfg(feature = "event-ops")]

use telorite::dispatching::event_ops::{fold_needle, fold_text, OpError};

/// Independent Unicode 18 oracle: all Mn, Mc and Me scalars, including every
/// Alphabetic mark. Expected attached output comes from UAX #15 rather than
/// Telorite or the normalization dependency under test.
#[test]
fn cleanroom_unicode18_all_marks() {
    assert_eq!(
        unicode_normalization::UNICODE_VERSION,
        (18, 0, 0),
        "refresh the independent mark oracle before advancing the Unicode data version"
    );
    let mut count = 0;
    let mut alphabetic = 0;
    let mut last = None;
    for line in include_str!("fixtures/cleanroom/unicode18-marks.tsv").lines().skip(1) {
        let mut fields = line.split('\t');
        let cp = u32::from_str_radix(fields.next().unwrap(), 16).unwrap();
        assert!(last.is_none_or(|previous| previous < cp));
        last = Some(cp);
        let mark = char::from_u32(cp).unwrap();
        assert!(matches!(fields.next().unwrap(), "Mn" | "Mc" | "Me"));
        alphabetic += match fields.next().unwrap() {
            "0" => 0,
            "1" => 1,
            value => panic!("invalid Alphabetic value: {value}"),
        };
        let attached = fields
            .next()
            .unwrap()
            .split_whitespace()
            .map(|s| char::from_u32(u32::from_str_radix(s, 16).unwrap()).unwrap());
        let expected = std::iter::once('q').chain(attached).collect::<String>();
        assert!(fields.next().is_none());

        assert_eq!(fold_needle(&mark.to_string()), Err(OpError::EmptyNeedle), "U+{cp:04X}");
        assert_eq!(fold_text(&format!("q-{mark}")), "q", "U+{cp:04X}");
        assert_eq!(fold_text(&format!("q{mark}")), expected, "U+{cp:04X}");
        count += 1;
    }
    assert_eq!(count, 2580);
    assert_eq!(alphabetic, 1390);
}

/// Independently frozen unassigned ranges prevent a newer Rust Alphabetic
/// table from turning a scalar outside the normalization profile into a base.
#[test]
fn cleanroom_unicode18_forward_assignment_boundary() {
    assert_eq!(unicode_normalization::UNICODE_VERSION, (18, 0, 0));
    let mut count = 0;
    for line in include_str!("fixtures/cleanroom/unicode18-unassigned.tsv").lines().skip(1) {
        let (first, last) = line.split_once('\t').unwrap();
        let first = u32::from_str_radix(first, 16).unwrap();
        let last = u32::from_str_radix(last, 16).unwrap();
        for cp in first..=last {
            count += 1;
            let unknown = char::from_u32(cp).unwrap();
            // The currently pinned compiler may have no such characters. On
            // future toolchains, exercise every newly Alphabetic scalar from
            // the independent unassigned set. Expectation never depends on it.
            if unknown.is_alphabetic() {
                assert_eq!(
                    fold_needle(&unknown.to_string()),
                    Err(OpError::EmptyNeedle),
                    "U+{cp:04X}"
                );
                assert_eq!(fold_text(&format!("q{unknown}\u{05b0}")), "q", "U+{cp:04X}");
            }
        }
    }
    assert_eq!(count, 801723);
    // Exercise the nonempty unassigned-input path on current toolchains, too.
    assert_eq!(fold_text("q\u{378}\u{05b0}"), "q");
    assert_eq!(fold_needle("\u{378}"), Err(OpError::EmptyNeedle));
}
