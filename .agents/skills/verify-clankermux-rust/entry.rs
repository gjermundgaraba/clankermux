pub mod stream;

use stream::{MarkerKind, Stream};

pub fn roots(s: &mut Stream, kind: MarkerKind, bytes: &[u8], after: u64) -> (Stream, bool) {
    s.append(bytes);
    s.add_marker(kind);
    (Stream::new(0, 0), s.markers_retained_after(after))
}
