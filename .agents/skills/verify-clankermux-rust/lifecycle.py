from hashlib import sha256
from pathlib import Path

import slots

session, registry, runner, log = [Path(name + ".rs").read_text() for name in ("session", "registry", "runner", "log")]


def part(src, start, stop):
    _, rest = src.split(start)
    return start + rest[:rest.index(stop)]


stream = Path("stream.rs").read_text()
kind = part(stream, "pub enum MarkerKind {", "pub struct Marker {")
live_mut = part(session, "    pub fn live_mut(", "    pub fn parked(")
end = part(session, "    pub(crate) fn end(", "    pub fn park_file(")
body = part(session, "pub enum Body {", "#[must_use]\npub(crate) struct Drain")
gates = part(session, "    pub fn status(&", "    pub fn live(&")
entry = slots.entry(runner)
terminal = part(registry, "    fn terminal(&self, id:", "    fn cursor(&self)")
retire = part(runner, "        if let Entry::Command { terminal, done, .. }", "\n    }")
stop = part(runner, "        let Some(Entry::Command { stop, done, .. })", "\n    }")
watch = part(runner, "        let live = match self.state", "        let completion = if let")
observe = part(runner, "        let completion = if let", "            let closed = done")
result = part(log, "pub struct Completion {", "pub fn create")
fields = "\n".join(line for line in result.splitlines() if not line.strip().startswith("#[serde("))


get = part(registry, "    pub fn get(&self,", "    pub fn reply_page(")
registration = part(registry, "    fn register(self:", "    fn ended(")
create = part(registration, "        self.insert_entry(", "        tokio::spawn(park_when_due(")
created = slots.insertion(registry, create, ("Slot::new(shared.clone())", "shared.clone()"), "Some(snapshot.clone())")
run = part(runner, "        self.insert_entry(", "        tokio::spawn(async move {\n            let mut result")
started = slots.insertion(registry, run, ("screen.clone().map(Slot::new)", "screen.clone()"), "initial")
keep = part(registry, "fn keep_log(", "fn spawn_error(")
ended = part(registry, "        let snapshot = s.end", "    pub(crate) fn edit_metadata")
remove = part(registry, "        let Some(session) = self.retire(", "\n}\n\nstruct Launch")

callers = (
    part(session, "pub type Shared =", "\n"),
    part(session, "pub struct Effects", "pub enum Notice"),
    part(session, "pub struct Live", "impl Session {").replace(body, ""),
    part(session, "    pub fn cursor(", "    pub fn queue_input("),
    part(session, "    pub fn flush_effects(", "    pub fn ack("),
    part(session, "pub fn announced(", "pub fn luminance("),
    part(registry, "struct State {", "    fn terminal(&self, id:"),
    part(registry, "    pub fn create(", "    fn prepare("),
    part(registry, "    fn register(self:", "        let snapshot = s.end").replace(create, ""),
    part(registry, "    fn remove_after_grace(", "        let Some(session) = self.retire("),
    part(runner, "    pub(crate) fn run(", "    pub(super) async fn wait_for_commands(")
        .replace(run, "").replace(retire, "").replace(stop, ""),
    result,
    *slots.storage(registry, runner),
    *slots.publication(session, registry),
)
expected = "bef440813b9a866224900a4fc79bed7fdaa3a1c7a66df92326de89827ab18018"
if sha256("\0".join(callers).encode()).hexdigest() != expected:
    raise SystemExit("Review session fields, effect assumptions, task boundaries and registry lock scopes")

Path("lifecycle.rs").write_text("""
use proto::{Exit, ErrorCode, OnExit, Status, FollowParams};
use std::collections::BTreeMap;
use std::time::Duration;

type Fail = (ErrorCode, String);
""" + kind + """
pub struct Stream;
impl Stream {
    fn add_marker(&mut self, _kind: MarkerKind) { unreachable!() }
}
type Notice = u64;
pub struct Effects {
    pub notices: Vec<(u64, Notice)>,
    pub held: Vec<(u64, Notice)>,
}
pub struct Terminal { pub effects: Effects }
impl Terminal {
    fn handler_mut(&mut self) -> &mut Effects { &mut self.effects }
}
pub struct Live {
    pub pid: Option<u32>, pub pty: Option<u64>,
    pub stream: Stream, pub term: Terminal,
}
pub struct Parked { pub offset: u64, pub marker: u64 }
""" + body + """
pub struct Session {
    pub on_exit: OnExit,
    pub exited_at: Option<String>,
    pub removed: bool,
    pub body: Body,
    pub revision: u64,
    pub exit: Option<Exit>,
    pub flushed: Option<(Stream, Effects, Option<u64>)>,
    pub dropped: Option<(Stream, StatusReason)>,
    pub sent: Option<Snapshot>,
    pub wake: Notify,
    pub park_due: Notify,
    pub id: String,
}
use proto::StatusReason;
pub struct Notify { pub waiters: Option<bool> }
impl Notify {
    fn notify_waiters(&mut self) { unreachable!() }
    fn notify_one(&mut self) { unreachable!() }
}
pub struct Snapshot {
    pub id: String,
    pub on_exit: OnExit,
    pub stream: Stream,
    pub dropped: Option<(Stream, StatusReason)>,
    pub exit: Option<Exit>,
    pub exited_at: Option<String>,
    pub with_records: bool,
}
fn announced(_snapshot: &Snapshot) -> Option<Snapshot> { unreachable!() }
impl Session {
    fn flush_effects(&mut self) { unreachable!() }
    fn drop_transient_records(&mut self, _reason: StatusReason) -> bool { unreachable!() }
    fn to_proto(&self, _records: bool) -> Snapshot { unreachable!() }
""" + gates + live_mut + end.replace("pub(crate)", "pub")
    .replace("exit: Exit) -> proto::Session", "exit: Exit, timestamp: String) -> Snapshot")
    .replace("Some(now())", "Some(timestamp)")
    .replace("self.announced", "self.sent") + """
}
type Shared = u64;
""" + fields + """
pub struct CancellationToken { pub cancelled: bool, pub key: u64 }
impl CancellationToken {
    fn cancel(&mut self) { unreachable!() }
    fn clone(&self) -> Self { unreachable!() }
}
pub mod watch {
    pub struct Receiver<T> { pub at: T, pub token: u64 }
    impl<T> Receiver<T> {
        pub fn borrow(&self) -> &T { unreachable!() }
        pub fn clone(&self) -> Self { unreachable!() }
    }
}
pub mod runner {
    use super::{CancellationToken, Shared, Completion, watch};
""" + entry.replace("pub(super)", "pub") + """
}
use runner::Entry;
pub struct State {
    sessions: BTreeMap<String, Entry>,
}
impl State {
    pub """ + terminal.lstrip().replace("Option<&Shared>", "Option<Shared>")
    .replace(".and_then(runner::Entry::terminal)", ".and_then(|e| e.terminal().cloned())") + """
}

pub fn retire(state: &mut State, id: &str) -> Option<Shared> {
    let Some(current) = state.sessions.get_mut(id) else { return None };
""" + slots.replace(slots.replace(retire, "state.sessions.get_mut(id)?", "current"),
                      "terminal.take().map(|slot| slot.shared)", "terminal.take()") + """
}

pub fn stop_command(state: &mut State, id: &str) -> Result<(), Fail> {
""" + stop.replace(".get(id)", ".get_mut(id)") + """
}

pub fn live(state: &State, p: &FollowParams) -> Option<watch::Receiver<Option<Completion>>> {
""" + watch.replace("self.state.lock().unwrap()", "state") + """
    live
}

pub fn observe(state: &State, p: FollowParams, value: &Option<Completion>)
    -> Option<(watch::Receiver<Option<Completion>>, Option<(Duration, bool)>)> {
    let live = live(state, &p);
""" + observe.replace("let completion = if let Some(mut done)", "if let Some(done)")
    .replace("let _ =\n                    tokio::time::timeout(", "return Some((done, Some((")
    .replace("done.wait_for(Option::", "Option::").replace("))\n                        .await;", "(value)))));") + """
        return Some((done, None));
    }
    None
}

impl State {
""" + get.replace("self.state\n            .lock()\n            .unwrap()", "self")
    .replace("            .cloned()\n", "")
    .replace('format!("no session {id}")', 'String::new()') + """
}
pub struct Created { pub id: String }
pub fn register(state: &mut State, snapshot: Created, shared: Shared) {
""" + created + """
}
pub fn register_command(state: &mut State, id: String, screen: Option<Shared>,
    stop: CancellationToken, rx: watch::Receiver<Option<Completion>>) {
""" + started + """
}
pub struct File { pub key: u64, pub retained: bool }
pub mod tempfile {
    pub struct NamedTempFile { pub key: u64, pub disabled: bool }
    impl NamedTempFile {
        pub fn disable_cleanup(&mut self, _disable: bool) { unreachable!() }
        pub fn into_file(self) -> super::File { unreachable!() }
    }
}
pub """ + keep + """
pub enum Event {
    Drained(u64),
    SessionExited { session: Snapshot },
    Erase(String),
    Defer(String),
    Save(Shared),
}
pub enum Removal {
    Mark(Shared, bool),
    Close(Shared, proto::ClosedReason),
    Wake(Shared),
    Erase(String),
    SessionRemoved { id: String },
}
pub struct Trace<T>(pub Vec<T>);
impl<T> Trace<T> {
    fn emit(&mut self, _event: T) { unreachable!() }
}
pub fn ended(s: &mut Session, session: Shared, exit: Exit, stamp: String, drained: u64,
    stopping: bool, out: &mut Trace<Event>) {
""" + slots.replace(ended, """let events = s.drain(session, Some(Event::SessionExited { session: snapshot }));
        drop(s);
        events.publish(self);
""", """out.emit(Event::Drained(drained));
        out.emit(Event::SessionExited { session: snapshot });
""").replace("s.end(exit)", "s.end(exit, stamp)")
    .replace("        drop(publishing);\n        let _admission = remove.then(|| self.launches.token());\n", "")
    .replace("self.is_stopping()", "stopping")
    .replace("park::remove(&self.sessions_dir(), &id);", "out.emit(Event::Erase(id.clone()));")
    .replace("self.remove_after_grace(id, None);", "out.emit(Event::Defer(id));")
    .replace("let registry = self.clone();\n            let session = session.clone();\n            tokio::spawn(async move { registry.park(&session).await });", "out.emit(Event::Save(session));") + """
use proto::ClosedReason;
pub fn remove_now(state: &mut State, id: String, out: &mut Trace<Removal>) {
""" + remove.replace("self.retire(id)", "retire(state, &id)")
    .replace("let saving = {", "{")
    .replace("let mut s = session.lock().unwrap();", "")
    .replace("            s.park_lock.clone()\n        };\n        if saving.try_lock().is_err() {\n            self.launches\n                .spawn_on(async move { drop(saving.lock().await) }, &self.runtime);\n        }", "        }")
    .replace("s.removed = true;", "out.emit(Removal::Mark(session, true));")
    .replace("s.close_attachments(ClosedReason::Removed);", "out.emit(Removal::Close(session, ClosedReason::Removed));")
    .replace("s.wake.notify_waiters();", "out.emit(Removal::Wake(session));")
    .replace("park::remove(&self.sessions_dir(), id);", "out.emit(Removal::Erase(id.clone()));")
    .replace("self.emit(Event::SessionRemoved { id: id.to_string() });", "out.emit(Removal::SessionRemoved { id });"))
