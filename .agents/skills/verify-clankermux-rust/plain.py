from hashlib import sha256
from pathlib import Path

source = Path("wait.rs").read_bytes()


def at(prefix: bytes) -> int:
    key = b"\n" + prefix
    if source.count(key) != 1:
        raise SystemExit(f"Expected one wait.rs line starting with {prefix!r}")
    return source.index(key) + 1


fields = at(b"#[derive(Default)]\nstruct Plain {")
push = at(b"    fn push(")
lookup = at(b"    fn offset_of(")
find = at(b"    fn find(")
positions = at(b"        let offset = ")
cursor = at(b"        let cursor = at(&s, after);")
if not fields < push < lookup < find < positions < cursor:
    raise SystemExit("Review the order of wait.rs fields, methods and match handling")
context = source[:fields] + source[push:lookup] + source[find:positions] + source[cursor:]
if sha256(context).hexdigest() != "15961ea3202ddf0824b0eef3caa5938ed500c51f178315208b4f9c63c8bdcd61":
    raise SystemExit("Review Plain writers and Waiter::resolve before updating the wait.rs digest")

Path("plain.rs").write_bytes(
    b"use crate::vt::Vt;\n"
    + source[fields:push]
    + source[lookup:find]
    + b"""}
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
