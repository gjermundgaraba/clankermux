from hashlib import sha256
from pathlib import Path

source = Path("server-read.rs").read_bytes()


def boundary(line: bytes) -> int:
    marker = b"\n" + line
    if source.count(marker) != 1:
        raise SystemExit(f"Review read.rs: expected one line starting with {line!r}")
    return source.index(marker) + 1


imports, rows, newest, format_at, select, ran, fields, run, limit, advance, plain, emit, tests = map(
    boundary,
    (
        b"use crate::vt::",
        b"#[derive(Clone, Copy, PartialEq, Eq)]\nenum Rows {",
        b"fn newest_lines(",
        b"    let format = p.format.",
        b"    let rows = Rows::of(&p)?;",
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
if not imports < rows < newest < format_at < select < ran < fields < run < limit < advance < plain < emit < tests:
    raise SystemExit("Review the order of read.rs imports, Filter methods and plain call")
context = (
    source[:rows] + source[newest:format_at] + source[select:fields]
    + source[run:limit] + source[advance:plain] + source[emit:]
)
if sha256(context).hexdigest() != "4f4b3327835eca6c748a3876903bfaee9fc34f5c61a897ea7f02621bb2a5d448":
    raise SystemExit("Review read.rs imports, callers and Filter::run before updating the digest")

fail = b"pub type Fail = (ErrorCode, String);\n"
if Path("registry.rs").read_bytes().count(b"\n" + fail) != 1:
    raise SystemExit("Review the error type for Rows::of")

window = (
    b"""impl Filter {
    fn plain_window(&mut self, bytes: &[u8], consumed: usize, max: usize, budget: usize) -> usize {
"""
    + source[limit:advance]
    + b"""        n
    }
}
"""
)
Path("plain_window.rs").write_bytes(window)

Path("read.rs").write_bytes(
    b"use proto::{ErrorCode, ReadFormat, ReadParams, ReadScope};\n"
    + fail
    + source[rows:newest]
    + b"fn format_of(p: &ReadParams) -> ReadFormat {\n"
    + source[format_at:select]
    + b"    format\n}\n"
    + source[imports:source.index(b"\n", imports) + 1]
    + source[ran:tests]
    + window
)
