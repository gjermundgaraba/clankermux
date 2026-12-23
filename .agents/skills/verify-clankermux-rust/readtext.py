from hashlib import sha256
from pathlib import Path


def cut(data, start, stop=b"}\n"):
    marker = b"\n" + start
    if data.count(marker) != 1:
        raise SystemExit(f"Review unique start {start!r}")
    first = data.index(marker) + 1
    last = data.index(b"\n" + stop, first) + 1 + len(stop)
    return data[first:last]


source = Path("server-read.rs").read_bytes()
formatter = Path("formatter.rs").read_bytes()
terminal = Path("terminal.rs").read_bytes()
registry = Path("registry.rs").read_bytes()
fail = cut(registry, b"pub type Fail =", b"\n")[:-1]
internal = cut(registry, b"pub fn internal(")
position = cut(terminal, b"#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]\npub struct ScrollbackRow", b"\n")[:-1]
formats = cut(formatter, b"#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]\npub enum Format",
              b"        rows: u16,\n    },\n}\n")

charge = cut(source, b"fn json_len(") + b"\n" + cut(source, b"fn fits_json(")
line = cut(source, b"        let len = json_len(line);", b"        if kept + len > budget {\n")
scalar = cut(source, b"                    let len = proto::json_char_len(ch);",
             b"                }\n").removesuffix(b"                }\n")
advance = cut(source, b"            break;\n        }\n        kept += len;",
              b"    }\n").removesuffix(b"    }\n")
unavailable = cut(source, b"fn unavailable(")
rows = cut(source, b"#[derive(Clone, Copy, PartialEq, Eq)]\nenum Rows {")
newest = cut(source, b"fn newest_lines(")
select = cut(source, b"    let from = match rows {", b"    };\n")
options = cut(source, b"            Options {", b"            },\n")
probe = cut(source, b"        let span = high - low;", b"        let mid = low + skip;\n")

context = source
for copied in (charge, line, scalar, advance, unavailable, rows, newest, select, options, probe):
    if context.count(copied) != 1:
        raise SystemExit("Review read.rs extraction boundaries")
    context = context.replace(copied, b"")
history_start = cut(terminal, b"    pub fn history_start(", b"    }\n")
boundary = b"        let mut counted = 0;\n"
if history_start.count(boundary) != 1:
    raise SystemExit("Review history_start loop boundary")
selected = history_start.replace(boundary, b"""        self.earlier(row, lines)
    }
    fn earlier(&self, mut row: u32, lines: usize) -> Result<ScrollbackRow> {
""" + boundary)
context += formatter + terminal.replace(history_start, b"") + fail + internal
if sha256(context).hexdigest() != "7e9cb81c7d8a2ad9bd3077dd5e786ff26142315533621018bc7022d8dbcbfa68":
    raise SystemExit("Review read.rs loops, terminal observations and formatter types")

Path("row-check.rs").write_bytes(
    position + b"impl Term {\n" + history_start
    + selected.replace(b"pub fn history_start(", b"pub fn projected(", 1) + b"}\n"
)

Path("readtext.rs").write_bytes(
    charge + b"\n" + cut(source, b"fn fit_json(") + b"\n" + newest + b"\n"
    + b"""fn fragment(text: &str, line: &str, at: usize, ch: char,
    mut kept: usize, mut start: usize, budget: usize) -> (bool, usize, usize) {
    loop {
"""
    + scalar
    + b"""        return (true, kept, start);
    }
    (false, kept, start)
}

fn whole(line: &str, mut kept: usize, mut start: usize, budget: usize) -> Option<(usize, usize)> {
    loop {
"""
    + line + advance
    + b"""        return Some((kept, start));
    }
    None
}
"""
)

Path("regions.rs").write_bytes(
    b"use proto::{ReadFormat, ErrorCode};\n"
    + fail
    + position
    + b"""type Result<T, E = Error> = std::result::Result<T, E>;
struct Term;
mod ghostty_vt { pub enum Error { LimitExceeded } }
use ghostty_vt::Error;
impl Term {
    fn screen_top(&self) -> Result<ScrollbackRow, Error> { unreachable!() }
    fn row_continues(&self, _: ScrollbackRow) -> Result<bool, Error> { unreachable!() }
    fn alternate_screen(&self) -> bool { unreachable!() }
""" + selected + b"""
}
fn internal(_: Error) -> Fail { unreachable!() }
"""
    + b"mod formatter {\n    use super::ScrollbackRow;\n" + formats
    + b"}\nuse formatter::{Format, Options, Region, VtExtras};\n"
    + unavailable + b"\n" + rows + b"\n"
    + b"""fn select(term: &Term, rows: Rows) -> Result<ScrollbackRow, Fail> {
"""
    + select
    + b"""    Ok(from)
}

fn options(format: ReadFormat, row: ScrollbackRow) -> Options {
    let (opts,) = (
"""
    + options
    + b"""    );
    opts
}

fn probe(low: u32, high: u32, probe: i32, oversized: usize, fitting: usize, budget: usize) -> Option<u32> {
    loop {
"""
    + probe
    + b"""        return Some(mid);
    }
    None
}
"""
)
