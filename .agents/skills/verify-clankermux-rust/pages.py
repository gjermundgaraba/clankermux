from hashlib import sha256
from pathlib import Path

files = ["registry", "runner", "session", "control"]
sources = {name: Path(name + ".rs").read_text() for name in files}
selected = {name: [] for name in files}


def part(name, start, end, *edits):
    text = sources[name]
    i = text.index("\n" + start) + 1
    j = text.index("\n" + end, i) + 1
    selected[name].append((i, j))
    block = text[i:j]
    for old, new in edits:
        if block.count(old) != 1:
            raise SystemExit(f"Expected one {old!r} in {name}.rs from {start!r}")
        block = block.replace(old, new)
    return block


out = """use proto::{AttachmentInfo, Cells, Peer, OnExit, Exit, Status, SizePolicy, SizeInfo, StreamCursor, Limits, Page, ErrorCode};
struct Index(Vec<(String, runner::Entry)>);
struct Range<'a>(&'a [(String, runner::Entry)]);
impl Index {
    fn find_row(&self, _key: &String) -> Option<&runner::Entry> { unreachable!() }
    fn range(&self, _bounds: (std::ops::Bound<String>, std::ops::Bound<String>)) -> Range<'_> { unreachable!() }
}
impl Range<'_> {
    fn filter_map(&self, _f: impl FnMut((&String, &runner::Entry)) -> Option<Shared>) -> Vec<Shared> { unreachable!() }
}
use crate::stream::Stream;
struct Codec<T>(T);
struct Config { limits: Limits }
struct Registry { config: Config, state: Guard<State>, stopping: bool, codec: Codec<proto::Session> }
struct Guard<T>(T);
impl<T> Guard<T> {
    fn lock(&self) -> Option<&T> { Some(&self.0) }
}
type Shared = Guard<Session>;
impl Clone for Guard<Session> { fn clone(&self) -> Self { unreachable!() } }
type Fail = (ErrorCode, String);
mod runner {
use super::Shared;
"""
out += part("runner", "pub(super) enum Entry", "        stop: CancellationToken,")
out += part("runner", "    },\n}\n\nimpl Entry {", "impl Registry {")
out += "}\n"
out += part("session", "pub struct Attachment {", "    pub close:") + "}\n"
out += part("session", "impl Attachment {", "#[derive(Clone, Copy, PartialEq, Eq)]")
out += """pub struct Commands(Option<proto::Command>);
impl Commands { fn current(&self) -> Option<proto::Command> { self.0 } }
pub struct Records { all: Vec<proto::StatusRecord>, selected: Option<proto::Attention> }
impl Records {
    fn resolved(&self) -> Vec<proto::StatusRecord> { self.all.clone() }
    fn attention(&self) -> Option<proto::Attention> { self.selected.clone() }
}
struct Screen { columns: u16, lines: u16, caption: String, path: String }
impl Screen {
    fn cols(&self) -> u16 { self.columns }
    fn rows(&self) -> u16 { self.lines }
    fn title(&self) -> String { self.caption.clone() }
    fn normalized_pwd(&self) -> String { self.path.clone() }
}
pub struct Live {
    pub pid: Option<u32>,
    term: Screen,
    pub stream: Stream,
}
"""
out += part("session", "pub struct Parked {", "    pub snapshot_path:") + "}\n"
out += part("session", "pub enum Body {", "    pub(crate) managed:")
out += part("session", "    pub id: String,", "    pub wake:",
            ("    pub(crate) exit_publication: Option<Arc<Mutex<()>>>,\n", ""))
out += part("session", "    pub text_limit:", "    pub records_limit:")
out += part("session", "    pub attached: Vec<Attachment>,", "    pub events: Vec<Event>,")
out += part("session", "    pub body: Body,", "    pub fn blank(")
out += part("session", "    pub fn status(", "    pub fn running(")
out += part("session", "    pub fn cursor(", "    pub fn queue_input(",
            ("pwd_path(&live.term.pwd())", "live.term.normalized_pwd()"),
            ("map(Attachment::to_proto)", "map(|a| Attachment::to_proto(a))")) + "}\n"
out += part("session", "pub fn truncate(", "pub fn printable(")
out += part("registry", "const PAGE_MARGIN:", "const PTY_READ_BUDGET:")
out += part("registry", "struct State {", "    subscribers: Vec<Writer>,",
            ("BTreeMap<String, runner::Entry>", "Index")) + "}\n"
out += part("registry", "impl State {", "    fn cursor(",
            ("id: &str", "id: &String"), ("Option<&Shared>", "Option<Shared>"),
            ("sessions.get(id)", "sessions.find_row(id)"),
            (".and_then(runner::Entry::terminal)", ".and_then(|row| runner::Entry::terminal(row).cloned())")) + "}\n"
out += """mod serde_json {
    pub fn to_writer(_codec: &super::Codec<proto::Session>, _buf: &mut Vec<u8>, _session: &proto::Session) -> Option<()> { unreachable!() }
}
enum Effect {
    Page(i64, Page),
    Reply(i64, proto::Session),
    Edit(Session, bool),
    Emit(Event),
}
struct Writer { trace: std::collections::VecDeque<Effect> }
enum Event { SessionChanged { session: proto::Session } }
impl Writer {
    fn reply_page(&mut self, id: i64, value: Page) { self.trace.push_back(Effect::Page(id, value)) }
    fn reply(&mut self, id: i64, value: proto::Session) { self.trace.push_back(Effect::Reply(id, value)) }
    fn emit(&mut self, event: Event) { self.trace.push_back(Effect::Emit(event)) }
}
impl Registry {
"""
out += part("registry", "    pub fn get(", "    pub fn subscribe(",
            ("id: &str", "id: &String"), ("            .cloned()\n", ""),
            ("writer: &Writer", "writer: &mut Writer"), ("after: Option<&str>", "after: Option<String>"),
            ("writer.reply(", "writer.reply_page("))
out += part("registry", "    fn page_of(", "    pub fn emit(",
            ("after: Option<&str>", "after: Option<String>"), ("range::<str, _>", "range"),
            ("std::ops::Bound::Excluded)", "|key| std::ops::Bound::Excluded(key))"),
            ("s.terminal())", "s.terminal().cloned())"),
            ("serde_json::to_writer(", "serde_json::to_writer(&self.codec, ")) + "}\n"
out += """enum Call { Label(proto::LabelParams), List(proto::ListParams), Inspect(proto::SessionParams) }
fn dispatch(registry: &Registry, writer: &mut Writer, id: i64, call: Call) -> Result<(), Fail> {
    match call {
"""
out += part("control", "        Call::Label(", "        Call::Resize(",
            ("writer.reply(id, label(registry, p)?)",
             "{ let value = label(registry, p, writer)?; writer.reply(id, value) }"))
out += part("control", "        Call::List(", "        Call::Subscribe(", ("p.after.as_deref()", "p.after"))
out += part("control", "        Call::Inspect(", "        Call::End(")
out += """    }
    Ok(())
}

"""
out += part("registry", "pub fn internal(", "#[cfg(test)]",
            ("impl std::fmt::Display", "&str"), ("err.to_string()", "err.into()"))
out += """impl Registry {
    fn is_stopping(&self) -> bool { self.stopping }
"""
out += part("registry", "    pub(crate) fn edit_metadata", "        let dirty =",
            ("self: &Arc<Self>", "&self, writer: &mut Writer"), ("id: &str", "id: &String"),
            ("impl FnOnce(&mut Session) -> (T, bool)", "impl FnOnce(Session) -> ((T, bool), Session)"),
            ("let mut s = session.lock().unwrap();", "let s = session.0;"),
            ("let (result, changed) = edit(&mut s);", "let ((result, changed), s) = edit(s);"))
out += """        writer.trace.push_back(Effect::Edit(s, changed));
        Ok(result)
    }
}
"""
out += part("control", "fn label(", "fn resize(",
            ("&Arc<Registry>", "&Registry"), ("p: proto::LabelParams)", "p: proto::LabelParams, writer: &mut Writer)"),
            ("registry.edit_metadata(", "registry.edit_metadata(writer, "),
            ("|s| {", "|mut s| { let result = {"), ("    })?;", "    }; (result, s) })?;"),
            ("registry.emit(", "writer.emit("))

context = sha256()
for name in files:
    offset = 0
    for start, end in sorted(selected[name]):
        if start < offset:
            raise SystemExit(f"Overlapping spans in {name}.rs")
        context.update(sources[name][offset:start].encode())
        offset = end
    context.update(sources[name][offset:].encode())
if context.hexdigest() != "1d8df734577ab7c94edeac0556546982847676f1537c8b08556b26bab4a42ad2":
    raise SystemExit("Review registry, runner, session and control context for pages and metadata edits")
Path("pages.rs").write_text(out)
