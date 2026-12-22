from hashlib import sha256
from pathlib import Path
import re


def reviewed(name, digest):
    data = Path(name + ".rs").read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"Review {name}.rs before extracting publications")
    return data.decode()


registry = reviewed("registry", "420ac205c7fc3d28a82809cde3a3193a1463193ffbf79efbbb59b23a5234c6cb")
runner = reviewed("runner", "774167e35a5e6b0dd8ba9c78de4e939940827166420e5714f8fe37cbfddb02b8")
session = reviewed("session", "5938ed27660b6323b08f4ac7f937b884c21985370faf6997b301cc69bef96d96")
attach = reviewed("attach", "8533083d92b0ff0fab390debe6f3a1300248baf7d9193c50801f874376ea8f74")
terminal = reviewed("terminal", "4d2610c79c596b210fd75669d8bc4c72d1fc95e6881d3bb4fd957ae379094a88")


def span(src, first, stop):
    start = src.index(first)
    return src[start:src.index(stop, start)]


def projected(body, cuts):
    for line, step in cuts:
        if body.count(line) != 1:
            raise SystemExit(f"Review exit synchronization at {line}")
        body = body.replace(line, step)
    return body


def locked(source, signature, first, lead="", publish=None, diverge=None):
    body = span(source, signature, "\n    }\n").split("\n", 1)[1]
    guard = lead + "        let mut state = self.state.lock().unwrap();\n"
    held = body.removeprefix(guard)
    for step in filter(None, (publish, diverge)):
        if held.count(step) != 1:
            raise SystemExit(f"Review the guarded step in {signature}")
        held = held.replace(step, "")
    if not body.startswith(guard + first) or re.search(
        r"\b(?:drop|forget|await)\b|&mut state\b|let (?:mut )?state =", held
    ):
        raise SystemExit(f"Review state guard through {signature}")


append = "self.publish(&mut state, event);"
locked(registry, "    pub fn emit(&self,", "        if let Event::SessionChanged", publish=append)
locked(registry, "    pub(crate) fn publish_summary(", "        let slot = state\n", """\
        let (Event::SessionChanged { session: row } | Event::SessionExited { session: row }) =
            &mut event
        else {
            unreachable!()
        };
""", append, """drop(state);
            unreachable!("exit gate holds membership");""")
locked(registry, "    fn insert_entry(&self,", "        state.sessions.insert(id, entry);",
       publish="self.publish(&mut state, Event::SessionCreated { session });")
locked(runner, "    pub(super) fn retire(&self,", "        if let Entry::Command")
sources = registry + runner + session + attach + Path("control.rs").read_text()
for site, count in [(r"\bself\.publish\(", 3), (r"\bfn publish\(&self, state: &mut State, event: Event\)", 1),
                    (r"\.seq \+= ", 1), (r"\.retained\.push_back\(", 1), (r"\.subscribers\.retain\(", 1),
                    (r"\.emit_(?:all|session)\(", 1), (r"\bemit\(", 7)]:
    if len(re.findall(site, sources)) != count:
        raise SystemExit(f"Review event numbering and raw emission at {site}")
constructor = span(registry, "        let registry = Arc::new(Registry {", "        for loaded in")
if constructor.count("runtime: tokio::runtime::Handle::current(),") != 1:
    raise SystemExit("Review the runtime used to join a busy save")
if span(registry, "        let _admission = remove.then(", "            let registry = self.clone();") != """        let _admission = remove.then(|| self.launches.token());
        if self.is_stopping() {
            return;
        }
        if remove {
            park::remove(&self.sessions_dir(), &id);
            self.remove_after_grace(id, None);
        } else {
""":
    raise SystemExit("Review the first automatic erase and its admission scope")


critical = projected(
    span(registry, "    fn ended(", "        if self.is_stopping()").split("\n", 1)[1], [
        ("let publication = Arc::new(Mutex::new(()));", "let publication = fresh;"),
        ("let publishing = publication.lock().unwrap();",
         "let publishing = publication; trace.push_back(Edge::Acquire(publishing));"),
        ("let mut s = session.lock().unwrap();", "trace.push_back(Edge::LockSession);"),
        ("s.exit_publication = Some(publication.clone());",
         "let installed = Some(publication.clone()); trace.push_back(Edge::Install(publication));"),
        ("let snapshot = s.end(exit);", "trace.push_back(Edge::Seal);"),
        ("let events = s.drain(session, Some(Event::SessionExited { session: snapshot }));",
         "trace.push_back(Edge::Drain); let tail = Some(Event::SessionExited { session: snapshot });"),
        ("drop(s);", "trace.push_back(Edge::UnlockSession);"),
        ("events.publish(self);",
         "self.emit_all(events); trace.push_back(Edge::Flush); self.finish(tail); trace.push_back(Edge::Publish);"),
        ("drop(publishing);", "trace.push_back(Edge::Release(publishing));"),
        ("let _admission = remove.then(|| self.launches.token());",
         "if remove { trace.push_back(Edge::Automatic); }"),
    ])

withdraw = projected(
    span(registry, "    fn remove_now(", "\n    }\n}\n").split("\n", 1)[1], [
        ("drop(publication.lock().unwrap());", "trace.push_back(Edge::Wait(publication));"),
        ("let Some(session) = self.retire(id) else {",
         "trace.push_back(Edge::Retire); let Some(_) = winner else {"),
        ("return;", "return trace;"),
        ("let mut s = session.lock().unwrap();", "trace.push_back(Edge::LockSession);"),
        ("s.removed = true;", "trace.push_back(Edge::Mark);"),
        ("s.close_attachments(ClosedReason::Removed);", "trace.push_back(Edge::Close);"),
        ("s.wake.notify_waiters();", "trace.push_back(Edge::Wake);"),
        ("s.park_lock.clone()", "park_lock.clone()"),
        ("if saving.try_lock().is_err()", "trace.push_back(Edge::UnlockSession); trace.push_back(Edge::Probe(saving)); if busy"),
        ("self.launches\n                .spawn_on(async move { drop(saving.lock().await) }, &self.runtime);",
         "trace.push_back(Edge::Join(saving));"),
        ("park::remove(&self.sessions_dir(), id);", "trace.push_back(Edge::Erase);"),
        ("self.emit(Event::SessionRemoved { id: id.to_string() });",
         "self.emit(Event::SessionRemoved { id }); trace.push_back(Edge::Publish);"),
    ])


def completion(source, start, end, selected):
    body = span(source, start, end)
    left, right = body.split("        tokio::spawn(async move {")
    if not right.endswith("        });\n") or re.search(r"\b(?:while|loop|for|iter|for_each)\b", body):
        raise SystemExit("Review the one completion task per registration")
    if left.count(selected) != 1 or right.count("registry.ended(") != 1:
        raise SystemExit("Review the screen passed to the completion task")


completion(registry, "        let shared = terminal.session.clone();",
           "        Ok(snapshot)", "let snapshot = self.register(&shared);")
completion(runner, "        let (screen, initial) = match &output {",
           "        Ok(started)", "terminal: screen.clone().map(Slot::new),")

entry = projected(span(runner, "pub(super) enum Entry", "    pub(super) fn slot_mut("), [
    ("Standalone(Slot)", "Standalone(Shared)"),
    ("Option<Slot>", "Option<Shared>"),
    ("Some(&slot.shared)", "Some(slot)"),
    ("terminal.as_ref().map(|slot| &slot.shared)", "terminal.as_ref()"),
])
if span(session, "    pub(crate) fn publish(self", "\n    }\n").split("\n", 1)[1] != (
    "        self.publish_with(registry, || {});"
):
    raise SystemExit("Review publication without work before the last event")
capture = span(session, "    pub(crate) fn drain<'a>(", "\n    }\n").split("\n", 1)[1]
if not capture.startswith("        let events = self.take_events();\n") or not capture.endswith("""
        Drain {
            source,
            events,
            before,
            tail,
        }""") or len(re.findall(r"\btail\b", capture)) != 2 or (
    len(re.findall(r"\bevents\b", capture)) != 3 or "&mut events" in capture
):
    raise SystemExit("Review the captured events and last event")
ordered = span(session, "    pub(crate) fn publish_with(", "\n    }\n").split("\n", 1)[1]
offers, last = ordered.split("        before_tail();\n") if ordered.count("before_tail();\n        if let") == 1 else (ordered, "")
offers = projected(offers, [
    ("        let mut position = self.before;\n", ""),
    ("in self.events", "in events"),
    ("                position += 1;\n", ""),
    ("registry.publish_summary(self.source, position, event);", "self.emit(event);"),
    ("registry.emit(event);", "self.emit(event);"),
])
last = projected(last, [
    ("= self.tail", "= tail"),
    ("registry.publish_summary(self.source, position + 1, event);", "self.emit(event);"),
])
change = projected(span(session, "        self.drain(\n            source,", "\n    }\n"), [
    ("self.drain(\n            source,\n", ""),
    (",\n        )", ""),
])
insert = projected(span(registry, "        if let Some(session) = initial {", "\n    }\n"), [
    ("self.publish(&mut state, Event::SessionCreated { session });", "self.emit(Event::SessionCreated { session });"),
])
created = projected(span(registry, "        self.insert_entry(", "        tokio::spawn(park_when_due"), [
    ("""            snapshot.id.clone(),
            runner::Entry::Standalone(Slot::new(shared.clone())),
""", ""),
])
managed = projected(span(runner, "        self.insert_entry(", "        tokio::spawn(async move"), [
    ("""            id.clone(),
            Entry::Command {
                terminal: screen.clone().map(Slot::new),
                stop: stop.clone(),
                done: rx,
            },
""", ""),
])
if span(runner, "        let (screen, initial) = match &output {", "        self.insert_entry(") != """\
        let (screen, initial) = match &output {
            Output::Terminal(term) => {
                let mut session = term.session.lock().unwrap();
                session.managed = true;
                (Some(term.session.clone()), Some(session.to_proto(false)))
            }
            Output::Pipe(_) => (None, None),
        };
""":
    raise SystemExit("Review the initial command snapshot")
withdrawn = projected(span(attach, "            let changed = (!removed)", "        };\n        let registry"), [
    ("(!removed).then(|| s.to_proto(false));", "(!removed).then_some(snapshot.clone());"),
    ("(s.changes(&session, changed), s.id.clone(), last)",
     "let tail = Pending::changes(changed); let id = snapshot.id.clone();"),
])
handler = span(attach, "        events.publish_with(&registry, || {", "\n    }\n")
if not handler.startswith("""        events.publish_with(&registry, || {
            if last {""") or not handler.endswith("""
            });
        });""") or handler.count("registry.emit(") != 1:
    raise SystemExit("Review the attachment close before its session change")
stamp = projected(
    span(registry, "        if let Event::SessionChanged", "\n    }\n")
    + span(registry, "        state.seq += 1;", "        state.subscribers.retain"),
    [(append, "")])
fanout = span(registry, "        state.subscribers.retain", "        state.retained_bytes +=")
with Path("journal.rs").open("a") as file:
    file.write("""
mod publication {
use super::{Writer, VecDeque};
use proto::{Numbered, FrameType, Event};
type Shared = u64;
struct Completion { unsaved: bool }
mod runner {
    use super::{Shared, Completion};
    type CancellationToken = ();
    mod watch { pub type Receiver<T> = T; }
""" + entry + """}
}
use runner::Entry;
struct Slots<T>(VecDeque<(String, T)>);
type Sessions = Slots<Entry>;
impl Slots<Entry> {
    fn get(&self, _id: &String) -> Option<&Entry> { unreachable!() }
}
struct State { sessions: Sessions, seq: u64 }
impl State {
""" + span(registry, "    fn terminal(&self, id:", "    fn cursor(")
        .replace("&str", "&String")
        .replace(".and_then(runner::Entry::terminal)", "?.terminal()") + """
}
fn encode_json_frame(tag: FrameType, channel: u32, body: Numbered) -> (FrameType, u32, Numbered) {
    (tag, channel, body)
}

fn stamp(state: &mut State, event: Event) -> Option<(FrameType, u32, Numbered)> {
""" + stamp.replace("return;", "return None;").replace("&Numbered", "Numbered") + """
    Some(bytes)
}

fn retain<T, F: FnMut(T) -> (bool, T)>(_items: &mut Vec<T>, _test: F) -> VecDeque<T> {
    unreachable!()
}
fn fanout(subscribers: &mut Vec<Writer>, bytes: Vec<u8>) -> VecDeque<Writer> {
""" + fanout.replace("state.subscribers.retain(|w| ", "retain(subscribers, |mut w| (").replace(");", ", w))") + """
}
enum Edge {
    Acquire(u64), LockSession, Install(u64), Seal, Drain, UnlockSession, Flush, Publish,
    Release(u64), Automatic, Wait(u64), Retire, Mark, Close, Wake, Probe(u64), Join(u64), Erase,
}
struct Pending(VecDeque<Event>);
impl Pending {
    fn emit(&mut self, event: Event) { self.0.push_back(event); }
    pub fn emit_all(&mut self, events: Vec<Event>) {
""" + offers + """    }
    fn finish(&mut self, tail: Option<Event>) {
""" + last + """
    }
    fn changes(changed: Option<proto::Session>) -> Option<Event> {
""" + change + """
    }
    pub fn emit_session(&mut self, events: Vec<Event>, changed: Option<proto::Session>) {
        let tail = Self::changes(changed);
        self.emit_all(events);
        self.finish(tail);
    }
}
use proto::{OnExit, Attention, Closed, ClosedReason, ErrorCode, Peer};
""" + span(session, "#[derive(Default, PartialEq)]\npub struct Announced", "/// Relative luminance")
    + span(attach, "pub enum Ending {", "pub struct Gone;")
    + span(attach, "enum End {", "impl End {") + """
struct Activity {
    announced: Announced,
    events: Vec<Event>,
}
impl Activity {
""" + span(session, "    pub fn announce(&mut self)", "    fn mark(")
        .replace("&mut self)", "&mut self, session: proto::Session)")
        .replace("        let session = self.to_proto(false);", "") + """
}
struct Attachment { client: Peer }
struct Open { read_only: bool }
struct Attached { id: String, attached: Vec<Attachment>, events: Vec<Event> }
fn opened(s: &mut Attached, id: u64, open: Open) {
""" + span(attach, "        let opened = Event::AttachmentOpened", "        if !open.read_only") + """
}
struct Task { registry: Pending, id: u64 }
impl Task {
    fn finished(&mut self, end: End, events: Vec<Event>, snapshot: proto::Session) {
""" + span(attach, "        let removed = matches!(", "        let session = self.session.clone();")
    + withdrawn + """        self.registry.emit_all(events);
""" + span(handler, "            let reason = match &end {", "            if let End::Frame(ending) = end")
        .replace("closed.reason.to_string()", "closed_text(closed.reason)")
        .replace("code.to_string()", "error_text(*code)")
        .replace('"disconnected".into()', 'super::literal("disconnected")')
    + handler[handler.index("            self.registry.emit("):].removesuffix("        });") + """        self.registry.finish(tail);
    }
    fn closed(&mut self, end: End, snapshot: proto::Session) {
        self.finished(end, Vec::new(), snapshot);
    }
}
fn closed_text(_c: ClosedReason) -> String { unreachable!() }
fn error_text(_e: ErrorCode) -> String { unreachable!() }

impl Pending {
    fn insert_entry(&mut self, initial: Option<proto::Session>) {
""" + insert + """
    }
    fn register(&mut self, snapshot: proto::Session) -> proto::Session {
""" + created + """
        snapshot
    }
    fn withdraw(&mut self, id: String, publication: Option<u64>, winner: Option<u64>,
                park_lock: u64, busy: bool) -> VecDeque<Edge> {
        let mut trace = VecDeque::new();
""" + withdraw + """
        trace
    }
    fn critical(&mut self, fresh: u64, events: Vec<Event>, snapshot: proto::Session)
        -> (String, bool, Option<u64>, VecDeque<Edge>) {
        let mut trace = VecDeque::new();
""" + critical + """
        (id, remove, installed, trace)
    }
    fn ended(&mut self, events: Vec<Event>, snapshot: proto::Session) -> (String, bool) {
        let (id, remove, _, _) = self.critical(0, events, snapshot);
        (id, remove)
    }
    fn removed(&mut self, id: String) {
""" + span(registry, "        self.emit(Event::SessionRemoved", "\n    }").replace("id.to_string()", "id") + """
    }
    fn command(&mut self, initial: Option<proto::Session>) {
""" + managed + """
    }
}
use std::time::{Duration, Instant};
use crate::pages::truncate;
""" + re.sub(r"#\[derive.*", "", span(terminal, "pub enum ProgramStatusState", "/// Effects raised"))
    + span(session, "pub const BELL_COALESCE:", "\n\n")
    + span(session, "pub enum Notice", "impl Effects {")
    + """
struct Effects {
    changed: bool,
    offset: u64,
    notices: Vec<(u64, Notice)>,
}
impl Effects {
""" + span(session, "    fn title_changed(", "fn pieces(") + """
enum Call {
    Mark(SemanticPrompt, Option<i32>, u64),
    Report(ProgramStatus, String),
    Prompt(PromptKind, u64),
    Emit(Event),
    Announce,
}
struct Log(VecDeque<Call>);
impl Log {
    fn push(&mut self, e: Event) { self.0.push_back(Call::Emit(e)); }
}
struct Session {
    id: String,
    text_limit: usize,
    last_bell: Option<Instant>,
    events: Log,
    changes: VecDeque<bool>,
    clock: VecDeque<Instant>
}
impl Session {
    fn mark(&mut self, p: SemanticPrompt, exit: Option<i32>, offset: u64) -> bool {
        self.events.0.push_back(Call::Mark(p, exit, offset));
        self.changes.pop_front().unwrap()
    }
    fn prompt_started(&mut self, p: PromptKind, offset: u64) -> bool {
        self.events.0.push_back(Call::Prompt(p, offset));
        self.changes.pop_front().unwrap()
    }
    fn apply_status_report(&mut self, r: ProgramStatus, now: &String) {
        self.events.0.push_back(Call::Report(r, now.clone()));
    }
    fn announce(&mut self) { self.events.0.push_back(Call::Announce); }

    fn flush(&mut self, notices: Vec<(u64, Notice)>, mut changed: bool, now: String) {
""" + span(session, "        if notices.is_empty() && !changed", "    fn apply_status_report(")
        .replace("        let now = now();", "")
        .replace("Instant::now()", "self.clock.pop_front().unwrap()") + """
}
""" + span(session, "fn pieces(", "#[derive(Default, PartialEq)]") + """
struct Buffer { held: Vec<(u64, Notice)>, notices: Vec<(u64, Notice)> }

fn resume(effects: &mut Buffer, bytes: &[u8]) {
""" + span(session, "        let after_st =", "        let mut start = 0;") + """
}

fn hold(effects: &mut Buffer, base: u64, bytes: &[u8]) {
""" + span(session, "        if bytes.last() == Some(&0x1b)", "        live.stream.append(bytes)")
        .replace("            let effects = live.term.handler_mut();", "") + """
}
}
""")

with Path("journal.rs").open("a") as file:
    file.write("""
mod piece {
struct Terminal { offset: u64 }
impl Terminal {
    fn handler_mut(&mut self) -> &mut Self { self }
    fn vt_write<'a>(&mut self, part: &'a [u8]) -> (u64, &'a [u8]) {
        (self.offset, part)
    }
}
struct Live { term: Terminal }
fn write(bytes: &[u8], base: u64, start: usize, end: usize) -> (u64, &[u8]) {
    let mut live = Live { term: Terminal { offset: 0 } };
""" + span(session, "            live.term.handler_mut().offset = base", "            start = end;").rstrip().removesuffix(";") + """
}
}
""")
