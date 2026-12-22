from pathlib import Path
import re


def span(source, start, stop):
    if source.count(start) != 1:
        raise SystemExit(f"Review summary drain at {start.strip()}")
    tail = source.split(start)[1]
    if stop not in tail:
        raise SystemExit(f"Review summary drain after {start.strip()}")
    return start + tail[:tail.index(stop)]


def swap(body, cuts):
    for line, step in cuts:
        if body.count(line) != 1:
            raise SystemExit(f"Review summary drain at {line}")
        body = body.replace(line, step)
    return body


session = Path("session.rs").read_text()
registry = Path("registry.rs").read_text()
message = Path("proto/message.rs").read_text()
event = swap(re.sub(r"\n +(?:///|#\[serde).*", "", span(message, "pub enum Event {", "\n}\n")), [
    ("pub enum Event {", "pub enum DrainEvent {")]) + "\n}\n"
names = ("attach", "cache", "commands", "control", "log", "park", "records", "registry", "runner", "server-connection",
         "server-lib", "server-pty", "server-read", "session", "stream", "vt", "wait", "ws")
files = {name: Path(name + ".rs").read_text() for name in names}

drain = span(session, "#[must_use]\npub(crate) struct Drain<'a> {", "\npub struct Session {")
reserve = span(session, "    pub(crate) fn changes<'a>(", "    /// The engine ends a sequence")
for name, source in files.items():
    rest = source
    if name == "session":
        rest = rest.replace(drain, "").replace(reserve, "")
    for bad in (r"\bDrain\b", r"\.issued\s*(?:[-+*/|&^]|<<|>>)?=(?!=)", r"&mut \w+\.issued\b", r"\btake_events\b", r"\bbefore_tail\b"):
        if re.search(bad, rest):
            raise SystemExit(f"Review another reservation or drain access in {name}.rs")
if session.count("            issued: 0,\n") != 1:
    raise SystemExit("Review the first reservation")

drain = swap(drain, [
    ("publish(self, registry: &Registry) {", "publish(self, registry: Registry) -> Registry {"),
    ("self.publish_with(registry, || {});", "self.publish_with(registry, |registry| registry)"),
    ("registry: &Registry, before_tail: impl FnOnce()) {",
     "mut registry: Registry, before_tail: impl FnOnce(Registry) -> Registry) -> Registry {"),
    ("before_tail();", "registry = before_tail(registry);"),
    ("        }\n    }\n}\n", "        }\n        registry\n    }\n}\n"),
])
edit = swap(span(registry, "        let events = s.changes(&session, summary);", "    }\n\n    fn remove_after_grace("), [
    ("        drop(s);\n", ""),
    ("&session, summary", "session, summary"),
    ("events.publish_with(self, || {", "let registry = events.publish_with(registry, |mut registry| {"),
    ("""                let registry = self.clone();
                let session = session.clone();
                tokio::spawn(async move { registry.park_if(&session, true).await });
            }
""", """                registry.park(*session);
            }
            registry
"""),
    ("Ok((result, reply))", "((result, reply), registry)"),
])
claim = swap(span(session, "            let changed = s.to_proto(false);\n            let events = s.changes(session, Some(changed));", "\n        }"), [
    ("s.to_proto(false)", "row"),
    ("            drop(s);\n", ""),
    ("events.publish(registry);", "return events.publish(registry);"),
])
Path("summary_drain.rs").write_text("""
use std::collections::VecDeque;
use proto::{Peer, ProgressState, StatusReason, StatusRecord};
use DrainEvent as Event;

type Shared = u64;

""" + event.replace("session: Session", "session: proto::Session") + """
pub enum DrainStep {
    Summary { source: u64, position: u64, event: Event },
    Raw { event: Event },
    Park { source: u64 },
}

pub struct Registry { steps: VecDeque<DrainStep> }

impl Registry {
    fn publish_summary(&mut self, source: &Shared, position: u64, event: Event) {
        self.steps.push_back(DrainStep::Summary { source: *source, position, event });
    }
    fn emit(&mut self, event: Event) { self.steps.push_back(DrainStep::Raw { event }); }
    fn park(&mut self, source: Shared) { self.steps.push_back(DrainStep::Park { source }); }
}

""" + drain + """
pub struct Session { events: Vec<Event>, issued: u64 }

impl Session {
""" + reserve + """}

fn edit<T>(registry: Registry, session: &Shared, s: &mut Session, result: T,
           summary: Option<proto::Session>, park_now: bool) -> ((T, Option<proto::Session>), Registry) {
""" + edit + """}
fn claim(registry: Registry, session: &Shared, s: &mut Session, row: proto::Session, send: bool) -> Registry {
    if send {
""" + claim + """
    }
    registry
}
""")
