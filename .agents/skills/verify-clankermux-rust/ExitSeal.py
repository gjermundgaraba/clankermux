from pathlib import Path
import re


def between(text, start, end):
    if text.count(start) != 1:
        raise SystemExit(f"Review sealed fields at {start!r}")
    begin = text.index(start)
    if end not in text[begin:]:
        raise SystemExit(f"Review sealed fields: {end!r} no longer follows {start!r}")
    return text[begin:text.index(end, begin)]


def replace(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"Review sealed fields: expected one {old!r}")
    return text.replace(old, new)


def method(name):
    return between(session, f"    pub fn {name}(", "\n    }\n") + "\n    }\n"


session = Path("session.rs").read_text()
control = Path("control.rs").read_text()
attach = Path("attach.rs").read_text()
registry = Path("registry.rs").read_text().split("\n#[cfg(test)]\nmod tests {", 1)[0]
sources = {
    "session.rs": session,
    "control.rs": control,
    "attach.rs": attach,
    "registry.rs": registry,
    "runner.rs": Path("runner.rs").read_text(),
    "server-connection.rs": Path("server-connection.rs").read_text().split("\n#[cfg(test)]\nmod tests {", 1)[0],
}

mutable = re.compile(r"""
    \bfn\s+(?P<owner>\w+)
  | \.\s*live_mut\(\)
  | &mut\s+\w+\.body\b
  | \*\s*(?:s|self|session)\s*=(?!=)
  | \.\s*stream\s*\.\s*(?:append|add_marker)\b
  | \.\s*(?:id|on_exit|exited_at|exit|body|stream)\s*=(?!=)
  | \.\s*(?:on_exit|exited_at|exit|body|stream)\s*\.\s*(?:take|replace|insert|get_or_insert\w*|as_mut)\b
  | &mut\s+\w+\.(?:id|on_exit|exited_at|exit|stream)\b
  | \bmem::(?:take|replace|swap)\(\s*&mut\s+(?:\*|\w+\.(?:id|on_exit|exited_at|exit|body|stream)\b)
""", re.X)
reviewed = {
    ("session.rs", "live_mut"): "&mutself.body",
    ("session.rs", "output"): "&mutself.body .stream.append",
    ("session.rs", "flush_effects"): "&mutself.body",
    ("session.rs", "prompt_started"): "&mutself.body",
    ("session.rs", "apply_report"): "&mutself.body",
    ("session.rs", "resize_to"): "&mutself.body .stream.add_marker",
    ("session.rs", "set_profile"): "&mutself.body",
    ("session.rs", "end"): ".exited_at= .exit= .live_mut() .live_mut() .stream.add_marker",
    ("session.rs", "report_viewport"): ".live_mut() .live_mut()",
    ("runner.rs", "wait"): ".live_mut()",
}
found = {}
for name, text in sources.items():
    owner = "<module>"
    for site in mutable.finditer(text):
        if site["owner"]:
            owner = site["owner"]
        else:
            found.setdefault((name, owner), []).append("".join(site.group().split()))
found = {key: " ".join(sites) for key, sites in found.items()}
if found != reviewed:
    changed = sorted(key for key in found.keys() | reviewed.keys() if found.get(key) != reviewed.get(key))
    raise SystemExit(f"Review the writers of a sealed session: {changed}")

record = method("record_viewport")
if set(re.findall(r"\bself\.(\w+)", record)) != {"attached"}:
    raise SystemExit("Review the fields written by record_viewport")
between(session, "    fn smallest(&self) -> Option<(u16, u16)> {", "    pub fn apply_report(")
announce = method("announce")
if set(re.findall(r"\bself\.(\w+)", announce)) != {"to_proto", "announced", "events"}:
    raise SystemExit("Review the fields written by announce")

push = "        s.events.push(opened);\n"
opened = between(attach, push, "        let changed = s.to_proto(false);").removeprefix(push)
guard = "    let mut s = session.lock().unwrap();\n"
resize = between(between(control, "fn resize(", "\n}\n"), guard, "    let changed = changed.then(").removeprefix(guard)
edit = "    let ((), reply) = registry.edit_metadata(&p.session, |s| {\n"
label = between(control, edit, "        ((), true, Some(s.to_proto(false)))").removeprefix(edit)
claim = between(session, "    let recorded = s.record_viewport(from, &report.size);", "            let changed = s.to_proto(false);")
claim = replace(claim, "    if let ReportAction::Apply = action {\n        if ", "    ").removesuffix(" {\n")
queue = between(session, "    live.pending = Some(match", "    if live.timer_running {")
wake = between(session, "                live.timer_running = false;", "            });")
tick = between(session, "            let changed = pending", "                .then(")

resize = replace(resize, "p.policy.is_some_and(|policy| s.set_policy(policy))",
                 "match p.policy { Some(policy) => s.set_policy(policy), None => false }")
tick = replace(tick, """pending
                .is_some_and(|p| s.apply_report(p.report, Source::Attachment(p.from)) || p.recorded)""",
               "match pending { Some(p) => s.apply_report(p.report, Source::Attachment(p.from)) || p.recorded, "
               "None => false }")

rust = (
    """use proto::{Cells, ErrorCode, Event, Exit, LabelParams, OnExit, Open, Profile, ResizeParams, Size,
    SizePolicy, Status, StatusReason, StatusRecord, StreamCursor, Viewport};
pub type Fail = (ErrorCode, String);
pub struct Attachment { pub id: u64, pub viewport: Option<Cells> }
#[derive(Clone, Copy, PartialEq, Eq)]
"""
    + between(session, "pub enum Source {", "pub struct Pending")
    + between(session, "pub struct Pending", "pub struct PtyIo")
    + """pub struct Stream { bytes: u64, markers: u64 }
impl Stream {
    fn offset(&self) -> u64 { self.bytes }
    fn latest_seq(&self) -> u64 { self.markers }
    fn mark(&mut self) { self.markers += 1; }
}
pub struct Live {
    pub stream: Stream,
    pub pending: Option<Pending>,
    pub timer_running: bool,
    pub current: Size,
}
pub struct Parked { pub offset: u64, pub marker: u64 }
pub enum Body { Live(Live), Parked(Parked) }
pub struct Rows;
pub struct Records { rows: Rows, reply: Vec<StatusRecord> }
impl Records {
    fn ack(&mut self, _ids: Option<&[String]>) -> Vec<StatusRecord> { std::mem::take(&mut self.reply) }
}
pub struct Viewers { changed: bool, least: Option<(u16, u16)>, recorded: Option<(u64, Size)> }
pub struct Session {
    pub id: String,
    pub label: String,
    pub on_exit: OnExit,
    pub exited_at: Option<String>,
    pub exit: Option<Exit>,
    pub attached: Vec<Attachment>,
    pub size_policy: SizePolicy,
    pub size_owner: Option<u64>,
    pub records: Records,
    pub events: Vec<Event>,
    pub viewers: Viewers,
    pub body: Body,
}
impl Session {
"""
    + method("status") + method("running") + method("live_mut") + method("cursor")
    + method("apply_report") + method("set_policy") + method("remove_attachment") + method("ack")
    + """    fn size(&self) -> Size {
        match &self.body {
            Body::Live(live) => live.current,
            Body::Parked(_) => Size { cols: 0, rows: 0, cell_width: None, cell_height: None },
        }
    }
    fn record_viewport(&mut self, id: u64, size: &Size) -> bool {
        self.viewers.recorded = Some((id, *size));
        self.viewers.changed
    }
    fn smallest(&self) -> Option<(u16, u16)> { self.viewers.least }
    fn set_profile(&mut self, _profile: &Profile) {
        if let Body::Live(live) = &mut self.body { live.stream.mark(); }
    }
    fn touch(&mut self) {}
    fn announce(&mut self) {}
    fn resize_to(&mut self, cols: u16, rows: u16, cell_width: Option<u32>, cell_height: Option<u32>) -> bool {
        let Body::Live(live) = &mut self.body else { return false; };
        live.current = Size { cols, rows, cell_width, cell_height };
        live.stream.mark();
        true
    }
}
pub fn open(s: &mut Session, id: u64, open: Open) {
"""
    + opened
    + """}
pub fn resize(s: &mut Session, p: &ResizeParams) -> Result<bool, Fail> {
"""
    + resize
    + """    Ok(changed)
}
pub fn label(s: &mut Session, p: LabelParams) {
"""
    + label
    + """}
fn queue(live: &mut Live, from: u64, report: Viewport, recorded: bool) {
"""
    + queue
    + """}
pub fn submit(s: &mut Session, from: u64, report: Viewport) {
    let recorded = s.record_viewport(from, &report.size);
    let Some(live) = s.live_mut() else { return; };
    queue(live, from, report, recorded);
}
pub fn claim(s: &mut Session, from: u64, report: Viewport) -> bool {
"""
    + claim
    + """
}
fn wake(live: &mut Live) -> Option<Pending> {
"""
    + wake
    + """}
fn tick(s: &mut Session, pending: Option<Pending>) -> bool {
"""
    + tick.rstrip()
    + """;
    changed
}
pub fn timer(s: &mut Session) -> bool {
    let pending = match s.live_mut() { Some(live) => wake(live), None => None };
    tick(s, pending)
}
"""
)
rust = re.sub(r"\bBody\b", "SealedBody", re.sub(r"\bSource\b", "SealedSource", rust))
Path("sealed.rs").write_text(rust)
