from hashlib import sha256
from pathlib import Path
import re


def reviewed(name, digest):
    data = Path(name + ".rs").read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"Review {name}.rs before extracting publications")
    return data.decode()


registry = reviewed("registry", "a981570b936339a034e18d77469a2bc7682b96fd4fcb5f8fd6ac330caf37a3a3")
runner = reviewed("runner", "0b2cb7bc9690d00442d15d2b6425f1012a9162b99b16140e9b9f2076550fbff3")
session = reviewed("session", "6e5df467842609f681c154a319e4b3517e413e84fd9df05443bc30621f3e51f5")
attach = reviewed("attach", "abbd741f56e6f911a9cc0411a734472baedf64a430f678a5332c64f815b15097")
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


def locked(source, signature, first):
    body = span(source, signature, "\n    }\n")
    guard = "        let mut state = self.state.lock().unwrap();\n"
    if not body.split("\n", 1)[1].startswith(guard + first) or re.search(
        r"\b(?:drop|forget|await)\b|&mut state\b|let (?:mut )?state =", body.split(guard, 1)[1]
    ):
        raise SystemExit(f"Review state guard through {signature}")


locked(registry, "    pub fn emit(&self,", "        if let Event::SessionChanged")
locked(runner, "    pub(super) fn retire(&self,", "        if let Entry::Command")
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
        ("let events = s.take_events();", "trace.push_back(Edge::Drain);"),
        ("drop(s);", "trace.push_back(Edge::UnlockSession);"),
        ("self.emit_all(events);", "self.emit_all(events); trace.push_back(Edge::Flush);"),
        ("self.emit(Event::SessionExited { session: snapshot });",
         "self.emit(Event::SessionExited { session: snapshot }); trace.push_back(Edge::Publish);"),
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
completion(runner, "        let screen = match &output {",
           "        Ok(started)", "terminal: screen.clone(),")
stamp = span(registry, "        if let Event::SessionChanged", "        state.subscribers.retain")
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
""" + span(runner, "pub(super) enum Entry", "impl Registry {") + """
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
""" + span(registry, "    pub fn emit_all(", "    pub fn create(").replace("&self,", "&mut self,") + """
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
    fn closed(&mut self, end: End, snapshot: proto::Session) {
""" + span(attach, "        let removed = matches!(", "        if let End::Frame(ending) = end")
        .replace("closed.reason.to_string()", "closed_text(closed.reason)")
        .replace("code.to_string()", "error_text(*code)")
        .replace('"disconnected".into()', 'super::literal("disconnected")')
    + span(attach, "        self.registry.emit(Event::AttachmentClosed", "    fn send_ending(") + """
}
fn closed_text(_c: ClosedReason) -> String { unreachable!() }
fn error_text(_e: ErrorCode) -> String { unreachable!() }

impl Pending {
    fn register(&mut self, snapshot: proto::Session) -> proto::Session {
""" + span(registry, "        self.emit(Event::SessionCreated", "        tokio::spawn(park_when_due") + """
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
    fn command(&mut self, screen: Option<proto::Session>) {
""" + span(runner, "        if let Some(screen) = &screen", "        tokio::spawn(async move")
        .replace("&screen {", "screen {")
        .replace("screen.lock().unwrap().to_proto(false)", "screen") + """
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
