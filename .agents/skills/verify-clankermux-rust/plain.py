from hashlib import sha256
from pathlib import Path

source = Path("wait.rs").read_bytes()


def at(prefix: bytes) -> int:
    key = b"\n" + prefix
    if source.count(key) != 1:
        raise SystemExit(f"Expected one wait.rs line starting with {prefix!r}")
    return source.index(key) + 1


fields = at(b"#[derive(Default)]\nstruct Plain {")
trim = at(b"    fn trim(")
lookup = at(b"    fn offset_of(")
find = at(b"    fn find(")
positions = at(b"        let offset = ")
cursor = at(b"        let cursor = at(&s, after);")
if not fields < trim < lookup < find < positions < cursor:
    raise SystemExit("Review the order of wait.rs fields, methods and match handling")
context = source[:fields] + source[trim:lookup] + source[find:positions] + source[cursor:]
if sha256(context).hexdigest() != "623875e97ec195a97baf44427892d4191c16c0eed30288f652b5df2a9b42a87e":
    raise SystemExit("Review Plain writers and Waiter::resolve before updating the wait.rs digest")

Path("plain.rs").write_bytes(
    b"use crate::vt::{Feed, Vt, prefix_len};\n"
    + source[fields:trim]
    + source[lookup:find]
    + b"""}
fn empty() -> Plain {
    Plain::default()
}

struct Waiter {
    scanned: u64,
    plain: Plain,
}

impl Waiter {
    fn resolve(&self, start: usize, end: usize) -> (u64, u64) {
"""
    + source[positions:cursor]
    + b"""        (offset, after)
    }
}
"""
)
