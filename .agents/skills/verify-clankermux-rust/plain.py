from hashlib import sha256
from pathlib import Path

source = Path("wait.rs").read_bytes()


def at(prefix: bytes) -> int:
    key = b"\n" + prefix
    if source.count(key) != 1:
        raise SystemExit(f"Expected one wait.rs line starting with {prefix!r}")
    return source.index(key) + 1


limit = at(b"const MAX_PLAIN:")
reach = at(b"const REGEX_REACH:")
fields = at(b"#[derive(Default)]\nstruct Plain {")
find = at(b"    fn find(")
reset = at(b"        if at ")
search = at(b"        let found = self.plain.find(")
positions = at(b"        let offset = ")
cursor = at(b"        let cursor = at(&s, after);")
if not limit < reach < fields < find < reset < search < positions < cursor:
    raise SystemExit("Review the order of wait.rs fields, methods and match handling")
context = source[:limit] + source[reach:fields] + source[find:reset] + source[search:positions] + source[cursor:]

if sha256(context).hexdigest() != "844d033b780d1f49da3633adcb1e411c261a755148415fd116fc340a7dac7621":
    raise SystemExit("Review wait.rs around Plain, scan and resolve before updating the digest")

Path("plain.rs").write_bytes(
    b"use crate::vt::{Feed, Vt, prefix_len};\n"
    + source[limit:reach]
    + source[fields:find]
    + b"""}

struct Waiter {
    scanned: u64,
    plain: Plain,
}

impl Waiter {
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
