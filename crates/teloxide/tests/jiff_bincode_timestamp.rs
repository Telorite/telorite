#![cfg(feature = "bincode-serializer")]

use telorite::{
    dispatching::dialogue::serializer::{Bincode, Serializer},
    types::{Timestamp, UntilDate},
};

#[test]
fn existing_fixed_width_dialogue_expiry_bytes_round_trip() {
    // UntilDate has always persisted as a signed i64 with zero as a sentinel.
    // Use fixed fixture bytes, not a second invocation of the serializer.
    for (wire, value) in [
        ([0; 8], UntilDate::Forever),
        ([0xff; 8], UntilDate::Date(Timestamp::from_second(-1).unwrap())),
        (
            [0x00, 0xf1, 0x53, 0x65, 0, 0, 0, 0],
            UntilDate::Date(Timestamp::from_second(1_700_000_000).unwrap()),
        ),
    ] {
        assert_eq!(Bincode.serialize(&value).unwrap(), wire);
        let decoded: UntilDate = Bincode.deserialize(&wire).unwrap();
        assert_eq!(decoded, value);
    }
}
