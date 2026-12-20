from hashlib import sha256
from pathlib import Path
import re

src = Path("attachment.rs").read_bytes().decode()
conn = Path("connection.rs").read_bytes().decode()


def get(source, pattern):
    match, = re.findall(pattern, source, re.M | re.S)
    return match


marker = get(src, r"^    fn check_marker\(.*?^    }\n")
stream = get(src, r"^    fn stream\(.*?^    }\n")
frame = get(conn, r"^pub struct Frame \{.*?^}\n")
error = get(conn, r"^    Desync\(String\),\n")
cursor = get(src, r"^    cursor: Resume,\n")
start = get(stream, r"^        match frame.header.frame_type \{\n            FrameType::Output => \{\n")
guard = get(stream, r"^                if offset .*?^                }\n")
advance = get(stream, r"^                self.cursor.offset [^;]+;\n")
tail = get(stream, r'^            }\n            _ => unreachable!.*')


def case(name):
    head = get(stream, rf"^            }}\n            FrameType::{name} => \{{\n")
    call = get(stream, rf"^                self.check_marker\({name.lower()}[^;]+;\n")
    return head, call


pieces = [start, guard, advance, *case("Resized"), *case("Exited"), tail, marker]
rest = src
context = []
for piece in pieces:
    before, rest = rest.split(piece, 1)
    context.append(before)
digest = sha256("\0".join([*context, rest, conn]).encode()).hexdigest()
if digest != "63af3713a3d574c1409a8da6dd33ccde13bd21108f0acbde083623acd75bc345":
    raise SystemExit("Review native cursor writers, parsed inputs and excluded operations " + digest)

Path("accept.rs").write_text(
    "use proto::{Exited, FrameType, Header, Resized, Resume};\n\n"
    + frame + "enum Error {\n" + error + "}\nstruct Attachment {\n" + cursor + "}\n"
    + """
impl Attachment {
    fn parsed(&mut self, frame: &Frame, offset: u64, bytes: &[u8], resized: Resized, exited: Exited) -> Result<(), Error> {
"""
    + "".join(pieces) + "}\n"
)

limit = get(src, r"^const MAX_HELD_BYTES:.*?;\n")
state = get(src, r"^enum State<.*?^}\n")
attachment = get(src, r"^pub struct Attachment<.*?^}\n")
end = get(src, r"^    fn end\(.*?^    }\n")
snapshot_end = get(src, r"^    fn snapshot_end\(.*?^    }\n")
handle = get(src, r"^    pub fn handle\(.*?^    }\n")
kind = get(handle, r"^        let kind = frame\.header\.frame_type;\n        match kind \{\n")
replay = get(handle, r"^            FrameType::SnapshotEnd => \{.*?(?=^            FrameType::Gap =>)")
final = get(handle, r"^        }\n        Ok\(\(\)\)\n    }\n$")
protocol = get(conn, r"^    Protocol\(String\),\n")
Path("client.rs").write_text(
    "use proto::{FrameType, Header, Resume, Session};\n"
    + """
pub trait Handler {}
impl Handler for () {}
pub struct Terminal<H>(H);
struct Decoder<H> {
    terminal: Option<Terminal<H>>,
    drain: Result<(), ()>,
    finished: bool,
    into: Result<Terminal<H>, ()>,
}
impl<H: Handler> Decoder<H> {
    fn terminal(&mut self) -> Option<&mut Terminal<H>> { self.terminal.as_mut() }
    fn drain_pages(&mut self) -> Result<(), ()> { self.drain }
    fn finished(&self) -> bool { self.finished }
    fn into_terminal(self) -> Result<Terminal<H>, ()> { self.into }
}
fn engine(_: ()) -> Error { Error::Protocol("engine".into()) }
"""
    + frame + "pub enum Error {\n" + protocol + error + "}\n"
    + limit + state + attachment
    + """
struct Record {
    attempted: Vec<Frame>,
    error_at: Option<usize>,
}
impl<H: Handler + Default> Attachment<H> {
"""
    + end + snapshot_end
    + """    fn handle(&mut self, frame: Frame, emit: &mut Record) -> Result<(), Error> {
"""
    + kind + replay + "            _ => unreachable!(),\n" + final
    + """    fn stream(&mut self, frame: &Frame, emit: &mut Record) -> Result<(), Error> {
        emit.attempted.push(Frame { header: frame.header, payload: frame.payload.clone() });
        if let Some(i) = emit.error_at && emit.attempted.len() == i {
            return Err(Error::Desync("observer failure".into()));
        }
        Ok(())
    }
}
pub fn width() -> usize {
    const { size_of::<Frame>() }
}
"""
)
