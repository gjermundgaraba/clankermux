use crate::stream::{MarkerKind, Stream};
#[derive(Clone, Copy)]
struct NonZeroU32(u32);
impl NonZeroU32 {
    fn new(n: u32) -> Option<Self> {
        if n == 0 { None } else { Some(Self(n)) }
    }
    fn get(self) -> u32 {
        self.0
    }
}
#[derive(Clone, Copy)]
struct SizeReport {
    cols: u16,
    rows: u16,
    cell_width: Option<NonZeroU32>,
    cell_height: Option<NonZeroU32>,
}
struct Terminal {
    size: SizeReport,
    cols: u16,
    rows: u16,
    fail: bool,
    requested: Option<(u16, u16, u32, u32)>,
}
impl Terminal {
    fn handler(&self) -> &Self {
        self
    }
    fn handler_mut(&mut self) -> &mut Self {
        self
    }
    fn cols(&self) -> u16 {
        self.cols
    }
    fn rows(&self) -> u16 {
        self.rows
    }
    fn resize(&mut self, c: u16, r: u16, w: u32, h: u32) -> Result<(), ()> {
        self.requested = Some((c, r, w, h));
        if self.fail { Err(()) } else { Ok(()) }
    }
}
struct PtyIo {
    master: bool,
}
struct Live {
    term: Terminal,
    stream: Stream,
    pty: Option<PtyIo>,
}
enum Body {
    Live(Box<Live>),
    Parked,
}
struct Wake;
impl Wake {
    fn notify_waiters(&self) {}
}
pub struct Session {
    body: Body,
    wake: Wake,
    revision: u64,
}
impl Session {
    fn touch(&mut self) {}
    fn flush_effects(&mut self) {}
}
include!("resize_to.rs");
