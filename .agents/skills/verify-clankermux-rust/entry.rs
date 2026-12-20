mod accept;
mod history;
mod journal;
mod last;
mod pages;
mod plain;
mod read;
mod reconnect;
mod resize;
mod size;
mod source;
mod snapshot_capture;
mod opening;
mod activation;
pub mod stream;
mod vt;

use proto::{Exited, FrameType, OUTPUT_OFFSET_LEN, Resized, StreamCursor};
use stream::{MarkerKind, Stream};

pub fn roots(
    t: &mut Task,
    s: &mut Stream,
    kind: MarkerKind,
    bytes: &[u8],
    after: u64,
) -> (Stream, bool, u64) {
    s.append(bytes);
    let _ = s.latest_seq();
    let _ = s.read(after, after);
    let _ = s.byte_before(after);
    let _ = t.pull(
        s,
        Vec::new(),
        s.markers_after(t.cursor.marker).peekable(),
        PULL_BUDGET,
    );
    let _ = s.seq_at(after);
    let _ = s.read_slices(after, after);
    s.add_marker(kind);
    (
        Stream::new(0, 0),
        s.markers_retained_after(after),
        s.retained_start(),
    )
}

pub struct Task {
    pub cursor: StreamCursor,
    pub max_frame: usize,
    pub channel: u32,
}
include!("budget.rs");
include!("lifted.rs");
impl Task {
    pub fn pull<'a, I: Iterator<Item = &'a stream::Marker>>(
        &mut self,
        source: &Stream,
        mut frames: Vec<Trace>,
        mut markers: std::iter::Peekable<I>,
        mut budget: usize,
    ) -> (bool, Vec<Trace>, usize, std::iter::Peekable<I>) {
        let stream = source;
        include!("turn.rs")
    }
}

pub enum Body {
    Resized(Resized),
    Exited(Exited),
}
pub enum Trace {
    Json(FrameType, u32, Body),
    Output(u32, u64, Vec<u8>, Vec<u8>),
}
trait Report {
    fn observe(&self) -> Body;
}
impl Report for Resized {
    fn observe(&self) -> Body {
        Body::Resized(*self)
    }
}
impl Report for Exited {
    fn observe(&self) -> Body {
        Body::Exited(self.clone())
    }
}
fn encode_json_frame<T: Report>(ty: FrameType, ch: u32, body: &T) -> Trace {
    Trace::Json(ty, ch, body.observe())
}
fn encode_output_frame(ch: u32, offset: u64, first: &[u8], second: &[u8]) -> Trace {
    Trace::Output(ch, offset, first.to_vec(), second.to_vec())
}

use ioctl as pty;

mod ioctl {
    pub fn set_size(fail: &bool, _: u16, _: u16) -> Result<(), ()> {
        if *fail { Err(()) } else { Ok(()) }
    }
}

fn size_default() -> proto::SizeInfo {
    proto::SizeInfo::default()
}
