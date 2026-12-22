from pathlib import Path
import re


def select(text, pattern):
    part, = re.findall("^" + pattern + "\n", text, re.M | re.S)
    return part


attach = Path("attach.rs").read_text()
session = Path("session.rs").read_text()
pull = select(attach, r"    fn pull\(.*?^    }")
task = select(attach, r"    let task = Task \{.*?^    };")
note = select(attach, r"    fn note_finished\(&self\) \{.*?^    }")
spawn = select(attach, r"        task: registry\.attachments\.spawn\(task\.run\(([^\n]*)\)\),")
initial = select(task, r"        finished,.*?^        done: [^\n]+")
chunk = select(attach, r"        let last = end [^\n]+\n        if last \{.*?^        }")
finish = select(pull, r"        let sent = .*?^    }")
flags = re.findall(r"^    let (\w+) = Arc::new\(AtomicBool::new\(([^\n]+)\)\);$", attach, re.M)
if [name for name, _ in flags] != ["finished", "ended"]:
    raise SystemExit("Review initial flags in attach.rs")


def observe(text, call, effect):
    pattern = re.escape(call) + r"\(([^;]+)\);"
    observed, count = re.subn(pattern, rf"self.log.push(Effect::{effect}(\1));", text)
    if count != 1:
        raise SystemExit(f"Review {call} in attach.rs")
    return observed


Path("activation.rs").write_text(
    """use crate::{Stream, Trace};
use proto::{Limits, Status, StreamCursor};
use std::sync::atomic::Ordering;

pub struct Live { stream: Stream }
pub struct Parked;
"""
    + select(session, r"pub enum Body \{.*?^}")
    + """struct Session {
"""
    + select(session, r"    pub exited_at: [^\n]+")
    + select(session, r"    pub body: Body,")
    + """    attached: Vec<u64>,
}
impl Session {
"""
    + select(session, r"    pub fn status\(.*?^    }")
    + select(session, r"    pub fn live\(.*?^    }")
    + """}

fn last(s: &Session) -> bool {
"""
    + select(attach, r"            let last = s\.attached[^\n]+")
    + """    last
}

enum Effect { Store(bool, Ordering), Send(Trace) }
enum Pull { Sent, Idle }
struct Task {
    id: u64,
    channel: u32,
    finished: bool,
    ended: bool,
    max_frame: usize,
    cursor: StreamCursor,
    snapshot: Option<()>,
    last_output: Option<()>,
    complete: bool,
    log: Vec<Effect>,
}
struct Config { limits: Limits }
struct Registry { config: Config }

fn begin(registry: &Registry, id: u64, channel: u32, resume: Option<StreamCursor>)
    -> (Task, Option<StreamCursor>) {
"""
    + "".join(f"    let {name} = {value};\n" for name, value in flags)
    + select(task, r"    let task = Task \{\n        id,\n        channel,")
    + initial.replace("ended.clone()", "ended").replace("done:", "complete:")
    + """        log: Vec::new(),
    };
"""
    + f"    (task, {spawn})\n"
    + """}

impl Task {
"""
    + observe(note, "self.finished.store", "Store").replace("self.done", "self.complete").replace("&self", "&mut self")
    + """    fn commit_chunk(&mut self, end: usize, total: usize) {
"""
    + chunk
    + """    }
    fn after(&mut self, s: &Session, frames: Vec<Trace>) -> Pull {
"""
    + select(pull, r"            let Some\(live\) = .*?^            };\n            let stream = [^\n]+")
    + select(pull, r"            self.done = [^\n]+").replace("self.done", "self.complete")
    + observe(finish, "self.writer.send", "Send").replace("self.done", "self.complete")
    + "}\n"
)

withdraw = select(attach, r"            s\.remove_attachment\([^\n]+\n            self\.ended\.store\([^\n]+")
fields = select(session, r"        self\.attached\.retain\(\|a\| a\.id .*?^        }")
run = select(attach, r"    async fn run\(mut self, resume: .*?^    }")
steps = ["self.serve(resume).await",
         "let removed = matches!(\n            &end,\n            End::Frame(Ending::Closed(Closed {\n"
         "                reason: ClosedReason::Removed,",
         "let session = self.session.clone();\n        let (events, id, last) = {",
         "let mut s = self.session.lock().unwrap();", withdraw, "let last = s.attached",
         "let changed = (!removed).then(|| s.to_proto(false));",
         "(s.changes(&session, changed), s.id.clone(), last)\n        };",
         "events.publish_with(&registry, || {", "if last {", "registry.park(&session).await",
         "let reason = match &end {", "if let End::Frame(ending) = end", "self.close.close();", "self.close.try_recv()",
         "self.registry.emit(Event::AttachmentClosed", "reason,\n            });\n        });"]
for step in steps:
    if run.count(step) != 1:
        raise SystemExit(f"Review withdrawal in attach.rs around {step!r}")
    run = run.split(step)[1]

with Path("activation.rs").open("a") as f:
    f.write("""
impl Task {
    fn withdraw(&self, s: &mut crate::size::Session) -> (bool, Ordering) {
""" + withdraw.replace("self.ended.store(", "return (") + """    }
}

fn fields(s: &mut crate::pages::Session, id: u64) {
""" + fields.replace("self.", "s.") + """}

fn summary(s: &crate::pages::Session) -> proto::Session {
""" + select(attach, r"            let changed = \(!removed\)\.then\(\|\| (s\.to_proto\(false\))\);") + """}
""")
