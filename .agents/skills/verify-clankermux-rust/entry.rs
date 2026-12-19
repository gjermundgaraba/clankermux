pub mod stream;

use stream::{MarkerKind, Stream};

pub fn roots(s: &mut Stream, kind: MarkerKind, bytes: &[u8], after: u64) -> (Stream, bool, u64) {
    s.append(bytes);
    let _ = s.latest_seq();
    let _ = s.seq_at(after);
    let _ = s.markers_after(after);
    let _ = s.read_slices(after, after);
    s.add_marker(kind);
    (
        Stream::new(0, 0),
        s.markers_retained_after(after),
        s.retained_start(),
    )
}
