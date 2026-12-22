from pathlib import Path
from hashlib import sha256

import slots


def split(s, m):
    if s.count(m) != 1:
        raise SystemExit(f"Check restore: expected one {m!r}")
    return s.split(m)


def replace(s, old, new):
    return new.join(split(s, old))


def between(s, start, stop):
    return start + split(split(s, start)[1], stop)[0]


r = Path("registry.rs").read_text()
s = Path("session.rs").read_text()
p = Path("park.rs").read_text()
records = Path("records.rs").read_text()
runner = Path("runner.rs").read_text()

park = between(p, "pub struct ParkFile", "const SESSION_JSON")
record = between(records, "pub struct Loaded", "fn transient(")
body = between(s, "pub struct Parked", "    pub fn running(")
drain = slots.section(s, "#[must_use]\npub(crate) struct Drain<'a> {", "pub struct Session {")
body = replace(body, drain, "")
body = replace(body, "    pub(crate) issued: u64,\n", "")
body = replace(body, "            issued: 0,\n", "")
body = replace(body, "    pub(crate) exit_publication: Option<Arc<Mutex<()>>>,\n", "")
body = replace(body, "            exit_publication: None,\n", "")
gone = between(s, "    pub fn gone(", "    pub fn live(")
announced = between(s, "pub struct Announced", "/// Relative luminance")
restore = between(r, "    fn restore(", "    pub async fn park(")
guard = between(r, "let running = session.lock().unwrap().status() == ", ";\n                    if running {")
visits = between(r, "for loaded in park::load(&registry.sessions_dir()) {", "        let timer = Arc::downgrade(&registry);")
startup = between(r, "    pub fn new(config: Config)", "    fn sessions(")
context = (
    replace(replace(startup, visits, ""), guard, ""),
    between(s, "    pub fn to_proto(&self, with_records:", "    pub fn queue_input"),
    between(p, "pub struct Loaded", "const SESSION_JSON"),
    drain,
    *slots.storage(r, runner),
)
if sha256("\0".join(context).encode()).hexdigest() != "f4e854859a273bae7783c221bc37a1fcdcfda64eac82dfa6109daa292c28a682":
    raise SystemExit("Check the registry startup order, loaded fields and summary caller before updating restore")

restore = replace(restore, "fn restore(&self, loaded: park::Loaded)", """fn restore(
    &mut self, loaded: park::Loaded,
    load_records: impl FnOnce(Vec<proto::StatusRecord>) -> records::Loaded,
    load_commands: impl FnOnce(Vec<proto::Command>) -> Commands,
    publish: impl FnOnce(&Session, bool) -> proto::Session,
)""")
restore = replace(restore, "Records::load(", "load_records(")
restore = replace(restore, "Commands::load(", "load_commands(")
restore = replace(restore, "session.to_proto(", "publish(&session, ")
restore = replace(restore, "self.state.lock().unwrap().sessions.insert(", "self.insert(")
restore = replace(restore, "Slot::new(Arc::new(Mutex::new(session)))", "Arc::new(Mutex::new(session))")
guard = replace(guard, "session.lock().unwrap()", "session")
restore = replace(restore, "crate::session::announced", "crate::installed::announced")
visits = replace(visits, "park::load(&registry.sessions_dir())", "selected")
visits = replace(visits, "registry.restore(", "restore(")

Path("restoring.rs").write_text("""use std::path::PathBuf;
use proto::{Attention, Exit, OnExit, SizePolicy, Status, StatusReason, Event};
use installed::{Body, Parked, Session};
mod park {
    use super::*;
""" + park + """
}
mod records {
    use super::*;
""" + record + """
}
#[derive(Default)]
pub struct Records(pub Vec<(proto::StatusRecord,u64)>);
#[derive(Default)]
pub struct Commands(pub Vec<proto::Command>);
pub struct Live;
pub struct Attachment;
pub struct Instant;
pub struct Unparked;
mod tokio {
    pub mod task { pub type JoinHandle<T> = Option<T>; }
    pub mod sync { pub type Mutex<T> = Option<T>; }
}
pub struct Notify;
impl Notify { fn new() -> Notify { Notify } }
pub struct Arc<T>(pub T);
impl<T> Arc<T> { fn new(x: T) -> Arc<T> { Arc(x) } }
impl<T:Default> Default for Arc<T> {
    fn default() -> Self { Arc(T::default()) }
}
pub struct Mutex<T>(pub T);
impl<T> Mutex<T> { fn new(x: T) -> Mutex<T> { Mutex(x) } }
mod installed {
    use super::*;
    #[derive(Default)]
""" + announced + body + gone + """
}
}
mod runner {
    pub enum Entry { Standalone(super::Arc<super::Mutex<super::Session>>) }
}
struct Config { limits: proto::Limits }
enum Action { Insert(String,runner::Entry), Emit(Event) }
struct Registry { config: Config, actions: Vec<Action> }
impl Registry {
    fn insert(&mut self, id: String, entry: runner::Entry) {
        self.actions.push(Action::Insert(id,entry))
    }
    fn emit(&mut self, ev: Event) { self.actions.push(Action::Emit(ev)) }
""" + restore + """
}
fn timer(session: &Session) -> bool {
    """ + guard + """;
    running
}
fn startup<F: FnMut(park::Loaded)>(mut restore: F, selected: Vec<park::Loaded>) -> F {
    """ + visits + """    restore
}
""")
