from hashlib import sha256
from pathlib import Path
import re


def reviewed(name, digest):
    data = Path(name + ".rs").read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"Review {name}.rs before extracting publications")
    return data.decode()


registry = reviewed("registry", "f574fcaa6002600e9e369836e7713f64fbfb32e7429c135c692b6344c40c00cf")
runner = reviewed("runner", "0b2cb7bc9690d00442d15d2b6425f1012a9162b99b16140e9b9f2076550fbff3")
session = reviewed("session", "cb78d98c8eb317c6b1157d20d10451422e231dfbe7378be10be831671c9af418")
attach = reviewed("attach", "abbd741f56e6f911a9cc0411a734472baedf64a430f678a5332c64f815b15097")
terminal = reviewed("terminal", "4d2610c79c596b210fd75669d8bc4c72d1fc95e6881d3bb4fd957ae379094a88")


def span(src, first, stop):
    start = src.index(first)
    return src[start:src.index(stop, start)]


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
        .replace('"disconnected".into()', 'literal("disconnected")')
    + span(attach, "        self.registry.emit(Event::AttachmentClosed", "    fn send_ending(") + """
}
fn closed_text(_c: ClosedReason) -> String { unreachable!() }
fn error_text(_e: ErrorCode) -> String { unreachable!() }
fn literal(_s: &str) -> String { unreachable!() }

impl Pending {
    fn register(&mut self, snapshot: proto::Session) -> proto::Session {
""" + span(registry, "        self.emit(Event::SessionCreated", "        tokio::spawn(park_when_due") + """
        snapshot
    }
    fn ended(&mut self, events: Vec<Event>, snapshot: proto::Session) -> (String, bool) {
""" + span(registry, "        self.emit_all(events);\n        let id = snapshot.id", "        if self.is_stopping()") + """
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
