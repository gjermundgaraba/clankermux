from pathlib import Path
import re

session = Path("session.rs").read_bytes().decode()
registry = Path("registry.rs").read_bytes().decode()


def one(source, pattern):
    match, = re.findall(pattern, source, re.S | re.M)
    return match


def replace(source, item, replacement):
    before, after = source.split(item)
    return before + replacement + after


queue = one(session, r"^pub struct InputUnit \{.*?^fn closed_pty\(\) -> Fail \{.*?^}\n")
running = one(session, r"^    pub fn running\(.*?^    }\n")
push = one(session, r"^    fn push_input\(.*?^    }\n")
enqueue = one(session, r"^    pub fn queue_input\(.*?^    }\n")
if queue.count(".send(") != 1 or queue.count(".try_acquire_many_owned(") != 1:
    raise SystemExit("Review the single acquisition and send in InputQueue::push")
if push.count(".push(") != 1 or enqueue.count(".push_input(") != 1:
    raise SystemExit("Review forwarding the complete input unit")
push = replace(push, ".ok_or_else(closed_pty)?", ".ok_or_else(|| closed_pty())?")

Path("input.rs").write_text(
    """use proto::ErrorCode;
use std::sync::Arc;
use tokio::sync::{mpsc, oneshot, OwnedSemaphorePermit, Semaphore};
type Fail = (ErrorCode, String);
"""
    + queue
    + """pub struct PtyIo { input: InputQueue }
pub struct Stream { offset: u64 }
impl Stream {
    fn offset(&self) -> u64 { self.offset }
}
pub struct Live {
    stream: Stream,
    pty: Option<PtyIo>,
}
impl Live {
"""
    + push
    + """}
pub enum Body { Live(Box<Live>), Parked(()) }
pub struct Session {
    body: Body,
    exited_at: Option<String>,
    input_offset: Option<u64>,
    touched: bool,
}
impl Session {
    fn touch(&mut self) { self.touched = true; }
"""
    + running + enqueue + "}\n"
)

writer = one(registry, r"^async fn write_input\(.*?^}\n")
turn = one(writer, r"^        let mut written = 0;\n.*?^        if let Some\(done\) = done \{.*?^        }\n")
turn = replace(turn, "master.writable().await", "master.writable()")
turn = replace(turn, ".map_err(std::io::Error::from)", "")
Path("write_turn.rs").write_text("{\n" + turn + "}\n")
