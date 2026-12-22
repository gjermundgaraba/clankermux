from hashlib import sha256
from pathlib import Path


def part(source, start, stop):
    i = source.index("\n" + start) + 1
    j = source.index("\n" + stop, i) + 1
    return source[i:j]


def line(source, prefix):
    result, = (s for s in source.splitlines(keepends=True) if s.startswith(prefix))
    return result


session = Path("session.rs").read_text()
live = line(part(session, "pub struct Live {", "impl Live {"), "    pub stream: Stream,")
declaration = part(session, "pub struct Session {", "impl Session {")
fields = line(declaration, "    pub commands: Commands,") + line(declaration, "    pub body: Body,")
body = part(session, "pub enum Body {", "#[must_use]\npub(crate) struct Drain<'a> {")
read = Path("server-read.rs").read_text()
unavailable = part(read, "fn unavailable(", "struct Text {")
last = part(read, "fn last_command_bytes(", "fn replay(")
registry = Path("registry.rs").read_text()
fail = line(registry, "pub type Fail =")

replay = part(read, "fn replay(", "#[derive(PartialEq, Eq)]\npub(crate) struct ReadKey")
text = part(read, "struct Text {", "#[derive(Clone, Copy, PartialEq, Eq)]\nenum Rows")
internal = part(registry, "pub fn internal(", "#[cfg(test)]")
terminal = Path("terminal.rs").read_text()
context = (
    part(session, "use crate::attach::Ending;", "pub type Shared = Arc<Mutex<Session>>;")
    + part(session, "pub struct Live {", "impl Live {")
    + part(session, "pub struct Parked {", "impl Session {")
    + read[:read.index("pub const REPLY_MARGIN:")]
    + line(read, "fn from_terminal(")
    + line(terminal, "    pub fn new(cols: ")
    + line(terminal, "    pub fn set_scrollback_max_bytes(")
    + line(terminal, "    pub fn vt_write(")
    + fail + internal
)
digest = sha256(context.encode()).hexdigest()
if digest != "adfae59084a7812d54c118d6e2c9212a252cedb7020cc8039534f26b300ee29f":
    raise SystemExit("Review command source projection, error conversion and terminal observer")

Path("last.rs").write_text(
    "use crate::{stream::Stream, history::Commands};\nuse proto::ErrorCode;\n"
    + fail + "pub struct Live {\n" + live + "}\npub struct Parked;\n" + body
    + "pub struct Session {\n" + fields + "}\n" + unavailable + last)

internal = internal.replace("impl std::fmt::Display", "String").replace("err.to_string()", "err")
Path("last-replay.rs").write_text("""
mod last_replay {
use super::{Rows, ReadFormat, ErrorCode, Fail};
""" + internal + text + """
trait Observer: Sized {
    fn new(cols: u16, rows: u16) -> Result<Self, String>;
    fn set_scrollback_max_bytes(&mut self, bytes: usize) -> Result<(), String>;
    fn vt_write(&mut self, bytes: &[u8]);
    fn format(&self, rows: Rows, format: ReadFormat, budget: usize) -> Result<Text, Fail>;
}
fn from_terminal<T: Observer>(term: &T, rows: Rows, format: ReadFormat, budget: usize) -> Result<Text, Fail> {
    term.format(rows, format, budget)
}

""" + replay.replace("fn replay(", "fn replay<Terminal: Observer>(") + "}\n")
