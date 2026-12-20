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


Path("text_filter.rs").write_text(
    slices + replace(lift(reader), "self.interrupt()", r"self.interrupt('\u{fffd}')")
)
Path("tail_native.rs").write_text(slices + reader)
