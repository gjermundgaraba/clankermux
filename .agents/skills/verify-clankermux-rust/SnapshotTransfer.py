from hashlib import sha256
from pathlib import Path

source = Path("attach.rs").read_text()
context = source


def take(start, stop):
    global context
    if source.count(start) != 1:
        raise SystemExit(f"Review attach.rs: expected unique {start!r}")
    i = source.index(start)
    j = source.find(stop, i)
    if j < 0:
        raise SystemExit(f"Review attach.rs: expected {stop!r} after {start!r}")
    body = source[i:j]
    context = context.replace(body, "", 1)
    return body


budget = take("const PULL_BUDGET:", "\n")
if Path("budget.rs").read_text() != budget + "\n":
    raise SystemExit("Review shared pull budget")
coalesce = take("const OUTPUT_COALESCE:", "pub enum Ending")
pending = take("struct PendingSnapshot", "enum End")
ending = take("pub enum Ending", "pub struct Gone")
end = take("enum End {", "impl End {")
internal = take("        let internal = |message: String|", "\n")
gate = take("        let Some(ready) = snapshot::ready_end(&bytes)", "        if let Some(from)")
send = take("    fn send(&self,", "    fn send_json")
priority = take("            if self\n                .snapshot", "\n            {\n                self.send_snapshot_chunk")
advertise = take("        self.send_attached(cursor, session, Some(", ";")
loop = take("        for chunk in bytes", "            if self.writer.over_high_water()")
publish = take("            self.send(FrameType::Snapshot, chunk);", "        Ok(())")
chunk = take("    fn send_snapshot_chunk", "    fn note_finished")
note = source[source.index("    fn note_finished"):source.index("    fn pull")]
delay = take("coalesce_until(\n                self.last_output", " {\n                return Pull::Wait")
charge = take("            if budget ", "            self.done = s.status()")
if sha256(context.encode()).hexdigest() != "6803a0a4aac92865c99232952eca757edc268de2182437f10ba8594c4237fb43":
    raise SystemExit("Review attach.rs: task fields, bootstrap, high water, serve priority, pull and send boundaries")

Path("transfer.rs").write_text("""
use std::sync::{Arc, atomic::{AtomicBool, Ordering}};
use std::time::{Duration, Instant};
use proto::{Closed, ErrorCode, FrameType, StreamCursor};
mod snapshot;
include!("budget.rs");
""" + coalesce + pending + ending + end + """
fn boundary(bytes: Arc<Vec<u8>>) -> Result<usize, End> {
""" + internal + "\n" + gate + """
        Ok(ready)
}

struct Session {
    input_offset: Option<u64>,
}

struct Task {
    channel: u32,
    cursor: StreamCursor,
    max_frame: usize,
    snapshot: Option<PendingSnapshot>,
    writer: Writer,
    completed: bool,
    finished: Arc<AtomicBool>,
    last_output: Option<Instant>,
}

struct Frame(FrameType, u32, Vec<u8>);

fn encode_frame(ty: FrameType, channel: u32, payload: &[u8]) -> Frame {
    Frame(ty, channel, payload.to_vec())
}

struct Writer(Vec<Frame>);

impl Writer {
    fn send(&mut self, frame: Frame) {
        self.0.push(frame);
    }
}

fn advertise<T>(bytes: &Arc<Vec<u8>>, cursor: StreamCursor, session: T)
    -> (StreamCursor, T, Option<u64>) {
""" + advertise.replace("self.send_attached", "") + """
}

impl Task {
""" + send.replace("fn send(&self,", "fn send(&mut self,") + chunk + note.replace("self.done", "self.completed") + """
    fn charge(&mut self, budget: usize, now: Instant) {
""" + charge.replace("Instant::now()", "now") + """
    }

    fn priority(&self) -> bool {
""" + priority.replace("if self", "self") + """
    }

    fn begin(&mut self, bytes: Arc<Vec<u8>>, ready: usize, gap_from: Option<u64>) {
""" + loop + publish + """
    }

    fn delay(&self, now: Instant, end: u64, marker: Option<u64>, s: &Session) -> Option<Instant> {
        """ + delay.replace("Instant::now()", "now").replace("markers.peek()", "marker") + """
    }
}
""")
