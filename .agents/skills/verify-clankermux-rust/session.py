from hashlib import sha256
from pathlib import Path
import re

source = Path("session.rs").read_bytes()


def at(prefix: bytes) -> int:
    key = b"\n" + prefix
    if source.count(key) != 1:
        raise SystemExit(f"Expected one session.rs line starting with {prefix!r}")
    return source.index(key) + 1


attachment = at(b"pub struct Attachment {")
client = at(b"    pub client: Peer,")
viewport = at(b"    pub viewport: Option<Cells>,")
since = at(b"    pub since: String,")
origin = at(b"#[derive(Clone, Copy, PartialEq, Eq)]\npub enum Source {")
pending = at(b"pub struct Pending {")
session = at(b"pub struct Session {")
managed = at(b"    pub(crate) managed:")
attached = at(b"    pub attached: Vec<Attachment>,")
records = at(b"    pub records: Records,")
cursor, = re.findall(rb"^            Body::Live\(live\) => (StreamCursor \{\n.*?^            }),$", source, re.M | re.S)
smallest = at(b"    fn smallest(")
apply = at(b"    pub fn apply_report(")
choice = at(b"        let (cols, rows) = match (from,")
resize = at(b"        let resized = self.resize_to(")
points = [attachment, client, viewport, since, origin, pending, session, managed,
          attached, records, smallest, apply, choice, resize]
if points != sorted(set(points)):
    raise SystemExit("Review the order of session.rs fields and size decisions")
context = (source[:attachment] + source[client:viewport] + source[since:origin]
           + source[pending:session] + source[managed:attached] + source[records:smallest].replace(cursor, b"", 1)
           + source[apply:choice] + source[resize:])
if sha256(context).hexdigest() != "435d616dbaca626655667edebff8c34304a5d0d2327fd0745c4e7cfec7582f12":
    raise SystemExit("Review the live cursor, size policy and recorded viewports before updating the digest")

Path("cursor.rs").write_bytes(cursor)
Path("size.rs").write_bytes(
    b"use proto::{Cells, SizePolicy, Size};\n"
    + source[attachment:client]
    + source[viewport:since]
    + b"}\n"
    + source[origin:pending]
    + source[session:managed]
    + source[attached:records]
    + b"}\n\nimpl Session {\n"
    + source[smallest:apply]
    + b"""    fn decide(&mut self, current: Size, cols: u16, rows: u16, from: Source) -> (u16, u16) {
"""
    + source[choice:resize]
    + b"""        (cols, rows)
    }
}
"""
)
