from pathlib import Path
import re
from slots import replace, section


registry = Path("registry.rs").read_text()
runner = Path("runner.rs").read_text()
slot = section(registry, "struct Slot {", "#[derive(Default)]\nstruct State")
entry = section(runner, "pub(super) enum Entry", "impl Registry {")
entry = replace(entry, "terminal.as_ref().map(|slot| &slot.shared)",
                "match terminal { Some(slot) => Some(&slot.shared), None => None }")
offers = section(registry, "    pub(crate) fn publish_summary", "    fn publish(&self,")
retire = section(runner, "    pub(super) fn retire", "    pub(crate) fn stop_command")
lock = "        let mut state = self.state.lock().unwrap();\n"
offers = replace(offers, lock + """        let slot = state
            .sessions
            .get_mut(&row.id)
            .and_then(runner::Entry::slot_mut)
            .filter(|slot| Arc::ptr_eq(&slot.shared, source));
        if let Some(slot) = slot {""", """        let key = key(row);
        let selected = if let Some(entry) = self.sessions.get_mut(&key)
            && let Some(slot) = entry.slot_mut()
            && Arc::ptr_eq(&slot.shared, source) {""")
offers = replace(offers, "        } else if matches!(event,", """            true
        } else { false };
        if selected {
        } else if matches!(event,""")
offers = replace(offers, '            drop(state);\n            unreachable!("exit gate holds membership");',
                 '            unreachable!("exit gate holds membership");')
offers = replace(offers, lock + "        state.sessions.insert(id, entry);", "        self.sessions.insert(id, entry);")
offers = replace(offers, "self.publish(&mut state, ", "self.publish(", 2)
retire = replace(retire, "pub(super) fn retire(&self, id: &str)", "fn retire(&self, id: &String)")
retire = replace(retire, lock + "        if let Entry::Command { terminal, done, .. } = state.sessions.get_mut(id)?",
                 """        let Some(entry) = self.sessions.get_mut(id) else { return None };
        if let Entry::Command { terminal, done, .. } = entry""")
retire = replace(retire, "done.borrow().as_ref()", "done.as_ref()")
retire = replace(retire, "state.sessions.remove(id)?", "self.sessions.remove(id)?")
methods = replace(offers + retire, "(&self,", "(&mut self,", 3)

source = """type Shared = u64;
struct Arc;
impl Arc { fn ptr_eq(a: &Shared, b: &Shared) -> bool { *a == *b } }
enum Event {
    SessionChanged { session: proto::Session },
    SessionExited { session: proto::Session },
    SessionCreated { session: proto::Session },
}
""" + slot + """
mod runner {
    use super::{Slot, Shared};
    type CancellationToken = ();
    mod watch { pub type Receiver<T> = T; }
    pub struct Completion { pub unsaved: bool }
""" + entry + """
}
use runner::Entry;
struct Map<T>(T);
impl<T> Map<T> {
    fn get_mut(&mut self, _key: &String) -> Option<&mut T> { unreachable!() }
    fn insert(&mut self, _key: String, _entry: T) { unreachable!() }
    fn remove(&mut self, _key: &String) -> Option<T> { unreachable!() }
}
struct Registry { sessions: Map<Entry>, offered: Option<Event> }
impl Registry {
    fn publish(&mut self, e: Event) { self.offered = Some(e); }
""" + methods + """}
fn key(_: &proto::Session) -> String { unreachable!() }
"""
source = re.sub(r"\bEntry\b", "PublishEntry", source)
Path("order.rs").write_text(re.sub(r"\bEvent\b", "Offer", source))
