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
if sha256(context).hexdigest() != "c7c4e1a1b1d98ddb9c707d114d963936bcd3bf92bf59da4a05f7a3dd76fc414e":
    raise SystemExit("Review control.rs ack and registry.rs restore around record edits")

if changes.count(b"p.record_ids.as_deref()") != 1:
    raise SystemExit("Review AckParams.record_ids borrow")
if changes.count(b"(ids, changed, None)") != 1:
    raise SystemExit("Review the ACK result and absence of a direct change")
changes = changes.replace(b"p.record_ids.as_deref()", b"ids").replace(b"(ids, changed, None)", b"(ids, changed)")


def lift(source, start, end, call, signature, result):
    if source.count(start) != 1 or source.count(end) != 1:
        raise SystemExit(f"Review records.rs helper boundaries for {signature!r}")
    a = source.index(start)
    b = source.index(end, a)
    return (
        source[:a] + call + b"\n" + source[b:]
        + b"\nimpl Records {\n    fn " + signature + b" {\n" + source[a:b]
        + b"        " + result + b"\n    }\n}\n"
    )


records = records.split(b"#[cfg(test)]")[0]
records = lift(
    records, b"        let evicted =", b"        Change::Set {",
    b"        let evicted = self.evict(new, max);",
    b"evict(&mut self, new: bool, max: usize) -> Option<String>", b"evicted",
)
records = lift(
    records, b"                let beneath =", b"                return Change::Cleared",
    b"                let cleared = self.clear(report);",
    b"clear(&mut self, report: ProgramStatus) -> Vec<String>", b"cleared",
)
records = lift(
    records, b"                let beneath =", b"                for id in &cleared",
    b"                let cleared = self.beneath(report);",
    b"beneath(&self, report: ProgramStatus) -> Vec<String>", b"cleared",
)
for old, new in [
    (b"kind.map(String::from)", b"kind.map(|k| k.to_owned())"),
    (b"(new && self.by_id.len() > max).then(|| {", b"if new && self.by_id.len() > max {"),
    (b"            oldest\n        });", b"            Some(oldest)\n        } else { None };"),
    (b"let beneath = |id: &str|", b"let beneath = |id: &String|"),
    (b"|| id == report.id", b"|| id == &report.id"),
    (b'id.starts_with(&format!("{}/", report.id))', b'starts(id, &report.id, "/")'),
    (b".cloned()", b".map(|id| id.clone())"),
    (b"|id: &str| self.by_id.get(id)", b"|id: &String| self.by_id.get(id)"),
    (b"let mut id = record.id.as_str();", b"let mut id = record.id.clone();"),
    (b"while let Some(cut) = id.rfind('/') {\n            id = &id[..cut];",
     b"while let Some(parent) = slash(&id) {\n            id = parent;"),
    (b"Some(app) = app_of(id)", b"Some(app) = app_of(&id)"),
    (b'app_of("")', b'app_of(&String::new())'),
    (b"let depth = |id: &str|", b"let depth = |id: &String|"),
    (b"id.matches('/').count()", b"slashes(id)"),
    (b"Some((record, key))", b"Some((record.clone(), key))"),
    (b"app: self.app(record),\n            msg:", b"app: self.app(&record),\n            msg:"),
    (b"self.by_id.values().collect()", b"self.by_id.values().map(|pair| pair.clone()).collect()"),
]:
    if records.count(old) != 1:
        raise SystemExit(f"Review records.rs change around {old!r}")
    records = records.replace(old, new)

blank = session[session.index(b"    pub fn blank("):]
blank = blank[:blank.index(b"\n    }")]


def initializer(field):
    prefix = b"            " + field + b": "
    value, = (line for line in blank.splitlines() if line.startswith(prefix))
    return value[len(prefix):]


apply_report = session[session.index(b"    fn apply_status_report("):session.index(b"    fn prompt_started(")]
cleanup = session[session.index(b"    fn drop_transient_records("):session.index(b"    pub fn ack(")]


prompt = session[session.index(b"    fn prompt_started("):session.index(b"    pub fn announce(")]
prompt = prompt[prompt.index(b"        changed |= self.drop_transient_records("):]
ending = session[session.index(b"    pub(crate) fn end("):session.index(b"    pub fn park_file(")]
ending = ending[ending.index(b"        self.drop_transient_records("):ending.index(b"        let ended =")]

Path("status.rs").write_bytes(
    b"mod ghostty_vt {\n" + types + b"}\n" + records
    + b"""
use proto::{Event, StatusReason};
use crate as records;

fn starts(_s: &String, _a: &String, _b: &str) -> bool { unreachable!() }
fn slash(_id: &String) -> Option<String> { unreachable!() }
fn slashes(_id: &String) -> usize { unreachable!() }

fn initial(limits: &proto::Limits) -> (Records, usize) {
    (""" + initializer(b"records") + b" " + initializer(b"records_limit") + b""")
}

struct Session {
    records: Records,
    records_limit: usize,
    id: String,
    events: Vec<Event>,
    calls: Vec<(Records, Vec<Event>)>,
}

impl Session {
    fn announce(&mut self) { unreachable!() }
"""
    + b"    fn prompt_cleanup(&mut self, mut changed: bool) -> bool {\n" + prompt
    + b"    fn exit_cleanup(&mut self) {\n" + ending + b"    }\n"
    + apply_report + cleanup + ack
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
