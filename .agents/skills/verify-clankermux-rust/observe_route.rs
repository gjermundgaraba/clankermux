pub struct Window {
    free: usize,
}
pub struct Oracle;
impl Window {
    fn new(buf: &mut [u8]) -> Self {
        Self { free: buf.len() }
    }
    fn len(&self) -> usize {
        self.free
    }
}
pub struct Decode;
pub struct Loss;
fn decode_object(_: &[u8], _: &Decode) -> Result<Ending, ()> {
    unreachable!()
}

pub mod serde_json {
    pub fn to_vec(_: &proto::ErrorMessage, _: &super::Loss) -> Result<Vec<u8>, ()> {
        unreachable!()
    }
    pub fn to_writer(
        _remaining: &mut super::Window,
        _closed: &proto::Closed,
        _payload: &mut Vec<u8>,
        _oracle: &mut super::Oracle,
    ) -> Result<(), ()> {
        unreachable!()
    }
}
pub enum Error {
    Desync(String),
}
pub enum SendError<T> {
    Full(T),
    Closed,
}
pub struct Sender {
    identity: usize,
    reply: Reply,
}
pub enum Reply {
    Ready,
    Full,
    Closed,
}
pub struct Trace {
    offer: Option<(usize, usize)>,
    accepted: Option<Frame>,
    tail: Option<(usize, Frame)>,
}
impl Sender {
    fn send(&self, f: Frame, n: usize, trace: &mut Trace) -> Result<(), SendError<Frame>> {
        trace.offer = Some((self.identity, n));
        match self.reply {
            Reply::Ready => {
                trace.accepted = Some(f);
                Ok(())
            }
            Reply::Closed => Err(SendError::Closed),
            Reply::Full => Err(SendError::Full(f)),
        }
    }
    fn end(self, trace: &mut Trace, tail: Frame) {
        trace.tail = Some((self.identity, tail))
    }
}
fn encode_frame(kind: FrameType, channel: u32, payload: &[u8]) -> (FrameType, u32, usize) {
    (kind, channel, payload.len())
}
pub struct Outgoing {
    attempted: Option<((FrameType, u32, usize), usize)>,
    accepted: bool,
}
impl Outgoing {
    fn send(&mut self, frame: (FrameType, u32, usize), bytes: usize) -> Result<(), ()> {
        assert!(matches!(self.attempted, None));
        self.attempted = Some((frame, bytes));
        if self.accepted { Ok(()) } else { Err(()) }
    }
}
pub enum Channel {
    Open(Sender),
    Closing,
}
pub struct Routes {
    channels: Slots,
}
pub struct Slots {
    key: u32,
    state: Option<Channel>,
}
impl Slots {
    fn get(&self, k: &u32) -> Option<&Channel> {
        if self.key == *k {
            self.state.as_ref()
        } else {
            None
        }
    }
    fn insert(&mut self, k: u32, ch: Channel) -> Option<Channel> {
        if self.key == k {
            self.state.replace(ch)
        } else {
            None
        }
    }
    fn remove(&mut self, k: &u32) -> Option<Channel> {
        if self.key == *k {
            self.state.take()
        } else {
            None
        }
    }
}
