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
if digest != "e107428da0a8b56b03cb198e65dd4514d663a84f7e4f1dcd7b614d3535ba56e9":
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
