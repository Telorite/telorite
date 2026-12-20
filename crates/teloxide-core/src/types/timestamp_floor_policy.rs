/// Jiff supplies signed, normalized split components with seconds above
/// i64::MIN.
pub(crate) fn floor_seconds(seconds: i64, nanos: i32) -> i64 {
    if nanos < 0 {
        seconds - 1
    } else {
        seconds
    }
}
