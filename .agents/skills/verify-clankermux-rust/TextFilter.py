from hashlib import sha256
from pathlib import Path

source = Path("server-read.rs").read_bytes().decode()
fail = "pub type Fail = (ErrorCode, String);\n"
if Path("registry.rs").read_text().count("\n" + fail) != 1:
    raise SystemExit("Review the error type for tail")


def span(first, last):
    start = source.index("\n" + first) + 1
    return source[start:source.index("\n" + last, start) + 1]


imports = span("use crate::vt::", "fn json_len")
past = span("fn past_end()", "pub fn record")
caller = span("pub fn tail(", "#[derive(Debug, PartialEq, Eq)]")
reader = span("#[derive(Debug, PartialEq, Eq)]\nstruct Ran", "#[cfg(test)]")
require = sha256(source.encode()).hexdigest()
if require != "b5daff981429b83e9127be647eee167af7cfc2c2c7ef7cd3baff24284666cd88":
    raise SystemExit(f"Review tail slices, filter and callers in read.rs: {require}")


def replace(text, before, after):
    if text.count(before) != 1:
        raise SystemExit(f"Expected one {before!r}")
    return text.replace(before, after)


head = "use proto::{ErrorCode, TailParams, TAIL_MAX_BYTES};\nmod vt;\n" + fail + imports + past
limit = caller[caller.index("    let max ="):caller.index("    let session =")]
parked = caller[caller.index("        if p.after"):caller.index("    };\n    let stream")]
live = caller[caller.index("    if p.after", caller.index("    let end = stream")):]
chunks = live[live.index("    let (first,"):live.index("    let Ran")]
ran = live[live.index("blocking(||"):live.index("    if consumed")]
slices = (
    head
    + "fn limit(p: &TailParams, frame: u64) -> Result<(u64, usize), Fail> {\n"
    + replace(limit, "registry.config.limits.max_frame", "frame")
    + "    Ok((max, budget))\n}\n"
    + "fn parked(p: &TailParams, end: u64) -> Result<proto::Tail, Fail> {\n"
    + parked + "}\n"
    + "fn live(p: &TailParams, end: u64, retained: u64, filter: Filter, ran: Ran) -> Result<proto::Tail, Fail> {\n"
    + replace(replace(replace(live, "stream.retained_start()", "retained"), chunks, ""), ran, "ran;\n")
)


def lift(body):
    return replace(
        replace(body, "fn interrupt(&mut self)", "fn interrupt(&mut self, replacement: char)"),
        r"            self.emit('\u{fffd}');" + "\n        }\n        self.skip_cut",
        "            self.emit(replacement);\n        }\n        self.skip_cut",
    )


def ground(body):
    lifted = replace(lift(body), "self.interrupt()", r"self.interrupt('\u{fffd}')")
    call = r"self.ground(byte, '\u{fffd}', '\u{80}', '\u{9f}')"
    lifted = replace(lifted, "self.ground(byte)", call)
    method = "fn ground(&mut self, byte: u8)"
    front, rest = lifted.split(method)
    decode = """std::str::from_utf8(&self.utf8)
                        .ok()
                        .and_then(|s| s.chars().next())"""
    cast = "byte as char"
    helpers = (
        "\nfn ascii(byte: u8) -> char { " + cast + " }\n"
        "fn decode(bytes: &[u8]) -> Option<char> {\n    "
        + replace(decode, "&self.utf8", "bytes") + "\n}\n"
    )
    rest = replace(rest, cast, "ascii(byte)")
    rest = replace(rest, decode, "decode(&self.utf8)")
    rest = replace(rest, r"'\u{80}'..='\u{9f}'", "first..=last")
    if rest.count(r"'\u{fffd}'") != 3:
        raise SystemExit("Review text replacements in Filter::ground")
    return (
        front + method[:-1] + ", replacement: char, first: char, last: char)"
        + rest.replace(r"'\u{fffd}'", "replacement") + helpers
    )


def loop_parts(body):
    _, run = body.split("    fn run<'a>(")
    run, _ = run.split("\n    fn plain(")
    done = run[run.index("        let done"):run.index("        let mut boundary")]
    head = "                if self.vt == Vt::Ground"
    before = run[run.index(head):run.index("                        let limit")]
    after = run[run.index("                match self.vt.feed"):run.index("                bytes = rest;")]
    step = before + "                    }\n                }\n" + after
    step = replace(step, r"self.interrupt('\u{fffd}')", "self.interrupt(replacement)")
    step = replace(step, r"self.ground(byte, '\u{fffd}', '\u{80}', '\u{9f}')",
                   "self.ground(byte, replacement, first, last)")
    for result in ("consumed", "cut", "boundary.0"):
        step = replace(step, f"return done({result});", f"return Err(done({result}));")
    end = run[run.index("\n        if self.vt", run.index("bytes = rest;")):run.index("\n    }\n")]
    end = replace(end, r"self.emit('\u{fffd}');", "self.emit(replacement);")
    parts = """
type Resume = (usize, (usize, usize), Option<usize>);
impl Filter {
    fn settle(
        &mut self, consumed: usize, boundary: (usize, usize), pending_cr: Option<usize>,
        max: usize, budget: usize, ended: bool, replacement: char,
    ) -> Ran {
""" + done + end + """
    }

    fn slow(
        &mut self, state: Resume, byte: u8, max: usize, budget: usize,
        replacement: char, first: char, last: char,
    ) -> Result<Resume, Ran> {
        let (mut consumed, mut boundary, mut pending_cr) = state;
""" + done + step + """
        Ok((consumed, boundary, pending_cr))
    }
}
"""
    if parts.count("self.vt == Vt::Ground") != 3:
        raise SystemExit("Review ground checks in Filter::run")
    return parts.replace("self.vt == Vt::Ground", "is_ground(&self.vt)") + """
fn is_ground(v: &Vt) -> bool { *v == Vt::Ground }
"""


adapted = slices + ground(reader)
Path("text_filter.rs").write_text(adapted + loop_parts(adapted))
Path("tail_native.rs").write_text(slices + reader)
