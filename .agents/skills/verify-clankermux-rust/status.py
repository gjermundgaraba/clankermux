from pathlib import Path
from hashlib import sha256

terminal = Path("terminal.rs").read_bytes()
records = Path("records.rs").read_bytes()
if sha256(records).hexdigest() != "1712bb64f2bb95185ca4215e200288c9026b25d7ab8b8724e56287220ce3c88f":
    raise SystemExit("Review records.rs, including writers after the test module")
session = Path("session.rs").read_bytes()
control = Path("control.rs").read_bytes()
registry = Path("registry.rs").read_bytes()

start = terminal.index(b"pub enum ProgramStatusState")
end = terminal.index(b"pub enum ProgressState")
types = terminal[terminal.rindex(b"#[derive(", 0, start):terminal.rindex(b"#[derive(", start, end)]
ack = session[session.index(b"    pub fn ack("):session.index(b"    pub fn size(")]

edit = control[control.index(b"\nfn ack("):control.index(b"\nfn label(")]
changes = edit[edit.index(b"        let ids = s.ack("):edit.index(b"    })?;")]
reply = edit[edit.index(b"proto::Acked {"):edit.index(b")\n}")]

restore = registry[registry.index(b"    fn restore("):registry.index(b"    pub async fn park(")]
load = restore[restore.index(b"        let records::Loaded"):restore.index(b"        let body =")]
removed = restore[restore.index(b"        if !dropped.is_empty()"):restore.rindex(b"    }\n")]
context = edit.replace(changes, b"").replace(reply, b"") + restore.replace(load, b"").replace(removed, b"")
if sha256(context).hexdigest() != "01c5173eabce1965c9c1a60276a6c276105d8968deb6fbbf3959dec37140221b":
    raise SystemExit("Review control.rs ack and registry.rs restore around record edits")

if changes.count(b"p.record_ids.as_deref()") != 1:
    raise SystemExit("Review AckParams.record_ids borrow")
changes = changes.replace(b"p.record_ids.as_deref()", b"ids")


Path("status.rs").write_bytes(
    b"mod ghostty_vt {\n" + types + b"}\n" + records.split(b"#[cfg(test)]")[0]
    + b"""
use proto::{Event, StatusReason};
use crate as records;

struct Session {
    records: Records,
    id: String,
    events: Vec<Event>,
    calls: Vec<(Records, Vec<Event>)>,
}

impl Session {
    fn announce(&mut self) { unreachable!() }
"""
    + ack
    + b"""
}

fn edit(s: &mut Session, ids: Option<&[String]>) -> (proto::Acked, bool) {
    let (record_ids, changed) = {
"""
    + changes
    + b"    };\n    (" + reply + b""", changed)
}

struct Registry { emitted: Vec<Event> }

impl Registry {
    fn emit(&mut self, event: Event) { self.emitted.push(event) }
    fn restored(&mut self, info: proto::Session) -> Records {
"""
    + load + removed
    + b"""        records
    }
}
"""
)
