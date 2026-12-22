from hashlib import sha256
from pathlib import Path

source = Path("wait.rs").read_bytes()


def at(prefix: bytes) -> int:
    key = b"\n" + prefix
    if source.count(key) != 1:
        raise SystemExit(f"Expected one wait.rs line starting with {prefix!r}")
    return source.index(key) + 1


limit = at(b"const MAX_PLAIN:")
facts = at(b"pub struct Facts {")
output = at(b"    output: Option<Needle>,")
status = at(b"    status: Option<")
fields = at(b"#[derive(Default)]\nstruct Plain {")
waiter = at(b"pub struct Waiter {")
scanned = at(b"    scanned: u64,")
started = at(b"    started: Instant,")
unscanned = at(b"    fn unscanned(")
reset = at(b"        if at ")
search = at(b"        let found = self.plain.find(")
resolve = at(b"    fn resolve(")
positions = at(b"        let offset = ")
cursor = at(b"        let cursor = at(&s, after);")
points = [limit, facts, output, status, fields, waiter, scanned, started, unscanned,
          reset, search, resolve, positions, cursor]
if points != sorted(set(points)):
    raise SystemExit("Review the order of wait.rs fields, methods and match handling")
context = (source[:limit] + source[facts:output] + source[status:fields]
           + source[waiter:scanned] + source[started:unscanned]
           + source[resolve:positions] + source[cursor:])

if sha256(context).hexdigest() != "a9dc8f19a844d05956ecf88c524cb6007a98f1ae726f7f476e52180bcbd868eb":
    raise SystemExit("Review wait.rs around Plain, scan and resolve before updating the digest")

session = Path("session.rs").read_bytes()
live = session.index(b"    pub fn live(&self)")
live_mut = session.index(b"    pub fn live_mut(", live)
Path("plain.rs").write_bytes(
    b"""use crate::vt::{Feed, Vt, prefix_len};
use crate::stream::Stream;
use regex::bytes::Regex;

struct Live { stream: Stream }
struct Parked;
enum Body { Live(Box<Live>), Parked(Parked) }
struct Session { body: Body }
impl Session {
"""
    + session[live:live_mut]
    + b"}\n"
    + source[limit:facts]
    + b"struct Facts {\n" + source[output:status] + b"}\n"
    + source[fields:waiter]
    + b"struct Search {\n    facts: Facts,\n" + source[scanned:started]
    + b"}\nimpl Search {\n"
    + source[unscanned:resolve]
    + b"}\nstruct Waiter {\n" + source[scanned:started]
    + b"""}\nimpl Waiter {
    fn scan(&mut self, at: u64, chunk: Vec<u8>) -> usize {
"""
    + source[reset:search]
    + b"""        before
    }

    fn resolve(&self, start: usize, end: usize) -> (u64, u64) {
"""
    + source[positions:cursor]
    + b"""        (offset, after)
    }
}
"""
)
