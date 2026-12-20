from hashlib import sha256
from pathlib import Path


def lines(path):
    return Path(path).read_bytes().splitlines(keepends=True)


source = lines("server-read.rs")
formatter = lines("formatter.rs")
terminal = lines("terminal.rs")
registry = lines("registry.rs")


def span(first, last):
    return b"".join(source[first - 1:last])


covered = [(14, 30), (39, 40), (43, 48), (51, 54), (60, 62), (69, 75), (94, 100),
           (103, 111), (115, 127), (168, 181)]
context = b"".join(line for i, line in enumerate(source, 1)
                   if not any(lo <= i <= hi for lo, hi in covered))
context += b"".join(formatter + terminal + registry[34:35] + registry[1023:1026])
if sha256(context).hexdigest() != "821a8c5efad37e08a7769bda01ee6b7cc80186da9fc7d1e5ebb4d6544df68399":
    raise SystemExit("Review read.rs ranges, omitted loops, terminal observations and formatter types")

Path("readtext.rs").write_bytes(
    span(14, 59) + span(94, 101)
    + b"""fn fragment(text: &str, line: &str, at: usize, ch: char,
    mut kept: usize, mut start: usize, budget: usize) -> (bool, usize, usize) {
    loop {
"""
    + span(43, 48)
    + b"""        return (true, kept, start);
    }
    (false, kept, start)
}

fn whole(line: &str, mut kept: usize, mut start: usize, budget: usize) -> Option<(usize, usize)> {
    loop {
"""
    + span(39, 40) + span(51, 54)
    + b"""        return Some((kept, start));
    }
    None
}
"""
)

Path("regions.rs").write_bytes(
    b"use proto::{ReadFormat, ErrorCode};\n"
    + registry[34]
    + b"".join(terminal[39:41])
    + b"""struct Term;
mod ghostty_vt { pub enum Error { LimitExceeded } }
use ghostty_vt::Error;
impl Term {
    fn screen_top(&self) -> Result<ScrollbackRow, Error> { unreachable!() }
    fn history_start(&self, _: usize) -> Result<ScrollbackRow, Error> { unreachable!() }
    fn alternate_screen(&self) -> bool { unreachable!() }
}
fn internal(_: Error) -> Fail { unreachable!() }
"""
    + b"mod formatter {\n    use super::ScrollbackRow;\n" + b"".join(formatter[8:48])
    + b"}\nuse formatter::{Format, Options, Region, VtExtras};\n"
    + span(60, 63) + span(69, 76)
    + b"""fn select(term: &Term, rows: Rows) -> Result<ScrollbackRow, Fail> {
"""
    + span(103, 111)
    + b"""    Ok(from)
}

fn options(format: ReadFormat, row: ScrollbackRow) -> Options {
    let (opts,) = (
"""
    + span(115, 127)
    + b"""    );
    opts
}

fn probe(low: u32, high: u32, probe: i32, oversized: usize, fitting: usize, budget: usize) -> Option<u32> {
    loop {
"""
    + span(168, 181)
    + b"""        return Some(mid);
    }
    None
}
"""
)
