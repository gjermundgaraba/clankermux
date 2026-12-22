from hashlib import sha256
from pathlib import Path
import re

source = Path("session.rs").read_bytes()
(control,) = re.findall(rb"^fn resize\(registry:.*?^}\n", Path("control.rs").read_bytes(), re.M | re.S)


def at(prefix: bytes, src=source) -> int:
    key = b"\n" + prefix
    if src.count(key) != 1:
        raise SystemExit(f"Expected one line starting with {prefix!r}")
    return src.index(key) + 1


def after(prefix: bytes, src=source) -> int:
    return src.index(b"\n", at(prefix, src)) + 1


def guard(src, ranges, digest, label):
    context = bytearray()
    offset = 0
    for start, end in ranges:
        if not offset <= start < end:
            raise SystemExit(f"Review the order of {label}")
        context.extend(src[offset:start])
        offset = end
    context.extend(src[offset:])
    if sha256(context).hexdigest() != digest:
        raise SystemExit(f"Review {label} before updating the digest")


check = at(b"pub fn check_size(")
unparked = at(b"#[derive(Clone, Copy)]\npub struct Unparked")
attachment = at(b"pub struct Attachment {")
client = at(b"    pub client: Peer,")
viewport = at(b"    pub viewport: Option<Cells>,")
since = at(b"    pub since: String,")
origin = at(b"#[derive(Clone, Copy, PartialEq, Eq)]\npub enum Source {")
pty = at(b"pub struct PtyIo {")
pending = at(b"    pub pending: Option<Pending>,")
prompts = at(b"    pub prompts: VecDeque<u64>,")
body = at(b"pub enum Body {")
drain = at(b"#[must_use]\npub(crate) struct Drain<'a> {")
declared = at(b"pub struct Session {")
managed = at(b"    pub(crate) managed:")
exited = at(b"    pub exited_at: Option<String>,")
attached = at(b"    pub attached: Vec<Attachment>,")
records = at(b"    pub records: Records,")
field = at(b"    pub body: Body,")
running = at(b"    pub fn running(")
gone = at(b"    pub fn gone(")
(cursor,) = re.finditer(rb"^            Body::Live\(live\) => (StreamCursor \{\n.*?^            }),$", source, re.M | re.S)
cells = at(b"        let cells = Some(Cells {")
find = at(b"        match self.attached.iter_mut().find(")
found = after(b"        match self.attached.iter_mut().find(")
smallest = at(b"    fn smallest(")
apply = at(b"    pub fn apply_report(")
choice = at(b"        let (cols, rows) = match (from,")
target = at(b"        let resized = self.resize_to(")
resize = at(b"    fn resize_to(")
policy = at(b"    pub fn set_policy(")
profile = at(b"    pub fn set_profile(")
constant = at(b"pub const COALESCE:")
arm = at(b"    if live.timer_running {")
queue = at(b"    live.pending = Some(match live.pending.take()")
queued = after(b"    live.timer_running = true;")
wake = at(b"                live.timer_running = false;")
take = after(b"                live.pending.take()")
(delay,) = re.findall(rb"^        tokio::time::sleep\((.+)\)\.await;$", source[queued:wake], re.M)
decision = at(b"            let changed = pending")
notify = at(b"                .then(|| s.to_proto(false));")
if not source[queued:wake].endswith(b"""        let events = {
            let mut s = session.lock().unwrap();
            let pending = s.live_mut().and_then(|live| {
""") or source[take:decision] != b"            });\n" or not source[notify:].startswith(b"""                .then(|| s.to_proto(false));
            s.changes(&session, changed)
        };
        events.publish(&registry);
    });
}
"""):
    raise SystemExit("Review the viewport timer lock, reservation and publication")
guard(source, [
    (check, unparked), (attachment, client), (viewport, since), (origin, pty),
    (pending, prompts), (body, drain), (declared, managed), (exited, after(b"    pub exited_at: Option<String>,")),
    (attached, records), (field, after(b"    pub body: Body,")), (running, gone), cursor.span(1),
    (cells, find), (found, smallest), (smallest, apply), (apply, resize), (resize, policy),
    (policy, profile), (queue, queued), (wake, take), (decision, notify),
], "b303a50b9095d9f4a52bb6af47fe317d23792dfa90715fe296b86eb367c83508", "the live cursor, size policy and recorded viewports in session.rs")

validation = control.index(b"\n") + 1
lookup = at(b"    let session = registry.get(", control)
route = at(b"    let mut changed = p.policy.", control)
events = at(b"    let changed = changed.then(", control)
axes = at(b"    if p.cols.is_some()", control)
current = at(b"        let current = s.size();", control)
report = at(b"        let report = Viewport {", control)
set_size = at(b"        changed |= s.apply_report(", control)
if control[lookup:route] != b"""    let session = registry.get(&p.session)?;
    let mut s = session.lock().unwrap();
    s.running()?;
""" or control[events:] != b"""    let changed = changed.then(|| s.to_proto(false));
    let events = s.changes(&session, changed);
    drop(s);
    events.publish(registry);
    Ok(proto::Empty {})
}
""":
    raise SystemExit("Review the resize lock, reservation and publication")
guard(control, [(validation, lookup), (axes, current), (report, set_size)],
      "ee8f5275b19273f81da72cf7fac62964a56a1b53be3d447018dfc7c79a8f0279", "control.rs resize ordering")

Path("cursor.rs").write_bytes(cursor.group(1))
Path("resize_to.rs").write_bytes(b"impl Session {\n" + source[resize:policy] + b"}\n")
Path("size.rs").write_bytes(
    b"""use proto::{Cells, ErrorCode, Profile, Size, SizePolicy, Viewport};
pub type Fail = (ErrorCode, String);
"""
    + source[check:unparked]
    + source[attachment:client]
    + source[viewport:since]
    + source[at(b"    pub read_only: bool,"):viewport]
    + b"}\n"
    + source[origin:pty]
    + b"pub struct Live {\n"
    + source[pending:prompts]
    + b"}\npub struct Parked;\n"
    + source[body:drain]
    + source[declared:managed]
    + b"    trace: Trace,\n"
    + source[exited:after(b"    pub exited_at: Option<String>,")]
    + source[field:after(b"    pub body: Body,")]
    + source[attached:records]
    + b"""}
struct Trace {
    current: Size,
    target: Option<Size>,
    profile: Option<Profile>,
    resized: bool,
    touched: bool,
}
impl Session {
    fn size(&self) -> Size { self.trace.current }
    fn set_profile(&mut self, p: &Profile) { self.trace.profile = Some(p.clone()); }
    fn touch(&mut self) { self.trace.touched = true; }
    fn resize_to(&mut self, cols: u16, rows: u16, cell_width: Option<u32>, cell_height: Option<u32>) -> bool {
        assert!(self.trace.target.is_none());
        self.trace.target = Some(Size { cols, rows, cell_width, cell_height });
        self.trace.resized
    }
"""
    + source[running:gone]
    + source[smallest:resize]
    + source[policy:profile]
    + b"""    fn decide(&mut self, current: Size, cols: u16, rows: u16, from: Source) -> (u16, u16) {
"""
    + source[choice:target]
    + b"""        (cols, rows)
    }
}
fn queue(live: &mut Live, from: u64, report: Viewport, recorded: bool, schedule: &mut bool) {
"""
    + source[queue:queued]
    + b"""    *schedule = true;
}
fn wake(live: &mut Live) -> Option<Pending> {
"""
    + source[wake:take]
    + b"""}
fn record(found: Option<&mut Attachment>, size: &Size) -> bool {
"""
    + source[cells:find]
    + b"        match found {\n"
    + source[found:smallest]
    + b"fn validate(p: &proto::ResizeParams) -> Result<(), Fail> {\n"
    + control[validation:lookup]
    + b"""    Ok(())
}
fn explicit(p: &proto::ResizeParams, current: Size) -> Option<Viewport> {
"""
    + control[axes:current]
    + control[report:set_size]
    + b"""        Some(report)
    } else { None }
}
"""
)

Path("resize_order.rs").write_bytes(
    b"use proto::{ResizeParams, SizePolicy, Size, Viewport};\n"
    + source[origin:pty]
    + b"""struct Calls {
    policy: Option<SizePolicy>,
    read: bool,
    report: Option<(Viewport, Source)>,
    current: Size,
    policy_change: bool,
    report_change: bool,
}
impl Calls {
    fn set_policy(&mut self, p: SizePolicy) -> bool {
        assert!(self.policy.is_none());
        assert!(!self.read);
        self.policy = Some(p);
        self.policy_change
    }
    fn size(&mut self) -> Size {
        assert!(!self.read);
        self.read = true;
        self.current
    }
    fn apply_report(&mut self, v: Viewport, from: Source) -> bool {
        assert!(self.report.is_none());
        assert!(self.read);
        self.report = Some((v, from));
        self.report_change
    }
}
fn route(s: &mut Calls, p: &ResizeParams) -> bool {
"""
    + control[route:events]
    + b"""    changed
}
struct Notification {
    call: Option<(Viewport, Source)>,
    changed: bool,
}
impl Notification {
    fn apply_report(&mut self, v: Viewport, from: Source) -> bool {
        assert!(self.call.is_none());
        self.call = Some((v, from));
        self.changed
    }
}
fn tick(s: &mut Notification, pending: Option<Pending>) -> bool {
"""
    + source[decision:notify].rstrip()
    + b";\n    changed\n}\nuse std::time::Duration;\n"
    + source[constant:after(b"pub const COALESCE:")]
    + b"""struct Timer { timer_running: bool }
fn arm(live: &mut Timer, sleep: &mut Option<Duration>) {
"""
    + source[arm:queued]
    + b"    *sleep = Some(" + delay + b");\n}\n"
)
