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
needle = at(b"enum Needle {")
variant = at(b"    Regex(Regex),")
fields = at(b"#[derive(Default)]\nstruct Plain {")
find = at(b"    fn find(")
regex = at(b"            Needle::Regex(regex) => regex")
reset = at(b"        if at ")
search = at(b"        let found = self.plain.find(")
resolve = at(b"    fn resolve(")
positions = at(b"        let offset = ")
cursor = at(b"        let cursor = at(&s, after);")
if not limit < reach < needle < variant < fields < find < regex < reset < search < resolve < positions < cursor:
    raise SystemExit("Review the order of wait.rs fields, methods and match handling")
context = (
    source[:limit] + source[reach:needle] + source[variant:fields]
    + source[regex:reset] + source[resolve:positions] + source[cursor:]
)

if sha256(context).hexdigest() != "fe9b368f6311d3f55315527fbd29b89d0abe1760bbffb956bab5a38c17f44881":
    raise SystemExit("Review wait.rs around Plain, scan and resolve before updating the digest")

Path("plain.rs").write_bytes(
    b"use crate::vt::{Feed, Vt, prefix_len};\n"
    + source[limit:reach]
    + source[needle:variant]
    + b"}\n"
    + source[fields:regex]
    + b"        }\n    }\n"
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

    fn literal(&mut self, at: u64, chunk: Vec<u8>, needle: &Needle) -> Option<(usize, usize)> {
"""
    + source[reset:resolve]
    + b"""    fn resolve(&self, start: usize, end: usize) -> (u64, u64) {
"""
    + source[positions:cursor]
    + b"""        (offset, after)
    }
}
"""
)
