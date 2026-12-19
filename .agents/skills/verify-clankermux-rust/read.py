from hashlib import sha256
from pathlib import Path

source = Path("server-read.rs").read_bytes()


def boundary(line: bytes) -> int:
    marker = b"\n" + line
    if source.count(marker) != 1:
        raise SystemExit(f"Review read.rs: expected one line starting with {line!r}")
    return source.index(marker) + 1


imports, ran, fields, run, limit, advance, plain, emit, tests = map(
    boundary,
    (
        b"use crate::vt::",
        b"#[derive(Debug, PartialEq, Eq)]\nstruct Ran {",
        b"struct Filter {",
        b"    fn run",
        b"                        let limit = ",
        b"                        if n > 0 {",
        b"    fn plain(",
        b"    fn emit(",
        b"#[cfg(test)]",
    ),
)
if not imports < ran < fields < run < limit < advance < plain < emit < tests:
    raise SystemExit("Review the order of read.rs imports, Filter methods and plain call")
context = source[:fields] + source[run:limit] + source[advance:plain] + source[emit:]
if sha256(context).hexdigest() != "afc499057f6ad88b9ac7c67db5b6ecaf06fe0a6224641bc5d02d203b11ee540a":
    raise SystemExit("Review read.rs imports, callers and Filter::run before updating the digest")

Path("read.rs").write_bytes(
    source[imports:source.index(b"\n", imports) + 1]
    + source[ran:tests]
    + b"""impl Filter {
    fn plain_window(&mut self, bytes: &[u8], consumed: usize, max: usize, budget: usize) -> usize {
"""
    + source[limit:advance]
    + b"""        n
    }
}
"""
)
