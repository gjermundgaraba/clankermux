from pathlib import Path
import re

a = Path("attach.rs").read_text()
c = Path("server-connection.rs").read_text()
s = Path("session.rs").read_text()

def one(source, pat):
    body, = re.findall(pat, source, re.S | re.M)
    return body

fn = one(c, r"^    async fn open\(.*?^    }$")
stop = one(fn, r"^        if self.registry.is_stopping\(\).*?^        }$")
decode = one(fn, r"^        let mut open: Open = .*?^        };$")
viewport = one(fn, r"^        if let Some\(size\).*?^        }$")
lookup = one(fn, r"^        let session = match self.registry.get.*?^        };$")
engine = one(fn, r"^        let engine = hello.engine.*?^        }$")
full = one(a, r"^pub fn open\(.*?^}$")
limit = one(full, r"^        if s.attached.len\(\).*?^        }$")
apply = one(full, r"^        if !open.read_only .*?^        }$")
send = one(a, r"^    fn send_attached\(.*?^    }$")

def ok(body, actual, hook):
    if body.count(actual) != 1:
        raise SystemExit(actual)
    return body.replace(actual, hook)

block = one(fn, r"^        if let Some\(previous\) = .*?^        }$")
def ordered(source, *parts):
    for part in parts:
        if source.count(part) != 1:
            raise SystemExit(f"Review OPEN order around {part!r}")
        source = source.split(part)[1]


invoke = """        match attach::open(
            &self.registry,
            &self.writer,
            channel,
            &hello.client,
            open,
            &session,
        ) {"""
finish = one(fn, r"^        match attach::open\(.*?^        }$")
withdraw = one(block, r"if let Some\(previous\) = (self\.channels\.remove\(.*?\)) \{")
restore = one(block, r"self\.channels\.insert\([^;]+;")
store = one(finish, r"self\.channels\.insert\([^;]+;")
retain = one(fn, r"self\.channels\s*\.retain\([^;]+;")
predicate = ok(retain, "self.channels\n            .retain(", "retain_table(&mut self.channels, ")
finish = ok(finish, invoke, "        match verdict {")
finish = ok(finish, "self.channels.insert(channel, handle);", "Decision::Insert(channel, handle)")
finish = ok(finish, "self.writer.error(", "Decision::Error(")
ordered(fn, block, retain, stop, decode,
        "if let Some(session) = self.access.session()", "open.read_only = true;",
        viewport, lookup, "let hello = self.hello.as_ref()", engine, invoke)
ordered(full, "let resume = open", "let id = NEXT_ID.fetch_add(", "let mut s = session.lock()",
        limit, "if resume.is_some_and(", "s.attached.push(", "s.events.push(opened);",
        apply, "let changed = s.to_proto(false);\n        s.changes(session, Some(changed))\n    };",
        "events.publish(registry);",
        "let task = Task {", "Ok(Handle {")

take_previous = ok(block, "self.channels.remove(&channel)", "previous")
take_previous = ok(take_previous, "previous.state()", "previous.phase")
take_previous = ok(take_previous, 'previous\n                        .end(', 'self.end(')
take_previous = ok(take_previous, '"channel in use".into())', '"channel in use".into(), previous.accepted)')
take_previous = ok(take_previous, 'self.channels.insert(channel, previous);', 'self.restored = Some((channel, previous));')
take_previous = ok(take_previous, 'self.writer\n                            .error(', 'self.set_error(')
take_previous = ok(take_previous, "previous.join().await", "self.joined = true")

capacity = "    *issued = Some(id);\n" + limit
Path("opening.rs").write_text("""use proto::{Attached, ErrorCode, FrameType, Open, Profile, Size, StreamCursor, Viewport};
type Fail = (ErrorCode, String);

struct Writer(Option<(u32, ErrorCode)>);
impl Writer {
    fn error(&mut self, channel: u32, code: ErrorCode, _: impl Into<String>) {
        self.0 = Some((channel, code));
    }
}

struct Connection { writer: Writer }

struct Hello { engine: Option<String> }

use crate::size as session;

enum ChannelState { Open, Ending, Finished }

struct Previous {
    phase: ChannelState,
    accepted: Result<(), ()>,
}

struct Attempt {
    ended: Option<ErrorCode>,
    restored: Option<(u32, Previous)>,
    error: Option<(u32, ErrorCode)>,
    joined: bool,
    proceed: bool,
}

impl Attempt {
    fn end(&mut self, code: ErrorCode, _: String, accepted: Result<(), ()>) -> Result<(), ()> {
        self.ended = Some(code);
        accepted
    }
    fn set_error(&mut self, channel: u32, code: ErrorCode, _: &str) {
        self.error = Some((channel, code));
    }
    fn reserve(&mut self, channel: u32, previous: Option<Previous>) {
""" + take_previous + """
        self.proceed = true;
    }
}

impl Connection {
    fn decode(&mut self, channel: u32, stopping: bool, decoded: Result<Open, String>, payload: &mut Option<Open>) {
""" + ok(stop, "self.registry.is_stopping()", "stopping") + "\n" + ok(decode, "proto::decode_object(payload)", "decoded").replace("let mut open:", "let open:") + """
        *payload = Some(open);
    }

    fn validate(&mut self, channel: u32, open: &Open, hello: &Hello, expected: &str,
                found: Result<(), Fail>, searched: &mut Option<String>) {
""" + re.sub(r"\bsize\b", "dimensions", viewport) + "\n        *searched = Some(open.session.clone());\n" + ok(lookup, "self.registry.get(&open.session)", "found").replace("let session =", "let _session =") + "\n" + engine.replace("ghostty_vt::ENGINE", "expected") + """
    }
}

struct Limits { attachments: u64 }
struct State { attached: Vec<()> }

fn capacity(s: &State, limits: &Limits, id: u64, issued: &mut Option<u64>) -> Result<(), Fail> {
""" + capacity + """
    Ok(())
}

enum Source { Attachment(u64) }
enum Act {
    Record(u64, Size),
    Report(Viewport, Source),
    Profile(Profile),
}

struct Effects {
    run: Result<(), ()>,
    trace: Vec<Act>,
}

impl Effects {
    fn running(&self) -> Result<(), ()> { self.run }
    fn record_viewport(&mut self, id: u64, size: &Size) { self.trace.push(Act::Record(id, *size)); }
    fn apply_report(&mut self, report: Viewport, source: Source) { self.trace.push(Act::Report(report, source)); }
    fn set_profile(&mut self, p: &Profile) { self.trace.push(Act::Profile(p.clone())); }
}

fn report(open: Open, s: &mut Effects, id: u64) {
""" + apply + """
}

struct Task {
    channel: u32,
    cursor: StreamCursor,
    packet: Option<(FrameType, u32, Attached)>,
}

impl Task {
    fn send_json(&mut self, ty: FrameType, p: Attached) {
        self.packet = Some((ty, self.channel, p));
    }
""" + ok(send, "&Attached {", "Attached {") + """
}
""")

text_limit = one(a, r"^const CLIENT_TEXT: .*?;$")
normal = one(a, r"^fn client_text\(.*?^}$")
push = one(full, r"^        s.attached.push\(Attachment \{.*?^        \}\);$")
push = ok(push, "s.attached.push(", "let row = ")
push = ok(push, "});", "};")
fields = one(s, r"^pub struct Attachment \{.*?^}$")
fields = ok(fields, "mpsc::WeakUnboundedSender<Ending>", "u64")
fields = ok(fields, "Arc<AtomicBool>", "bool")
with Path("opening.rs").open("a") as out:
    out.write("""
use crate::pages::{self, Session, truncate};
use proto::{Cells, ClientPeer, Peer};

struct Sender(u64);
impl Sender {
    fn downgrade(&self) -> u64 { self.0 }
}

""" + fields + """

""" + one(s, r"^pub fn printable\(.*?^}$") + """
""" + text_limit + "\n" + normal + """
fn register(s: &mut Session, id: u64, open: &Open, client: &ClientPeer, since: String,
            close_tx: &Sender, finished: &bool) -> (u64, u64, bool) {
""" + ok(push, "since: now(),", "since,") + """
    s.attached.push(pages::Attachment {
        id: row.id, client: row.client, read_only: row.read_only,
        viewport: row.viewport, since: row.since, last_input: row.last_input,
    });
    (row.id, row.close, row.finished)
}
""")

generated = Path("reconnect.rs").read_text()
admit = one(generated, r"^fn open\(.*?^}$")
admit = ok(admit, "fn open(", "fn offer(")
admit = ok(admit, "(ErrorCode, String)", "Fail")
resume = one(a, r"^    fn resume_session\(.*?^    }$")
resume = ok(resume, "&self, resume:", "&self, s: &Session, resume:")
resume = ok(resume, "        let s = self.session.lock().unwrap();\n", "")
start = one(a, r"^        if let Some\(cursor\) = resume.*?^        }$")
start = ok(start, "self.resume_session(cursor)", "self.resume_session(s, cursor)")
start = ok(start, "        } else if let Err(end) = self.bootstrap(None).await {\n            return end;", "            return true;")
with Path("opening.rs").open("a") as out:
    out.write("""
struct Registry {
    incarnation: String,
}

""" + admit + """

impl Task {
""" + resume + """

    fn start(&mut self, s: &Session, resume: Option<StreamCursor>) -> bool {
""" + start + """
        false
    }
}
""")

construct = one(full, r"^    Ok\(Handle \{.*?^    }\)$")
construct = ok(construct, "Ok(Handle", "Handle")
construct = ok(construct, "    })", "    }")
handle = one(a, r"^pub struct Handle \{.*?^}$")
handle = ok(handle, "mpsc::UnboundedSender<Ending>", "u64")
construct = ok(construct, "task: registry.attachments.spawn(task.run(resume))", "task")
Path("opened.rs").write_text("""use super::{Shared, Session, Arc, Weak, AtomicBool, Open};
""" + handle + """

fn create(session: &Shared, id: u64, open: &Open, close_tx: u64, ended: Arc<AtomicBool>,
          task: tokio::task::JoinHandle<()>) -> Handle {
""" + construct + """
}

enum Decision {
    Insert(u32, Handle),
    Error(u32, proto::ErrorCode, String),
}

fn finish(channel: u32, verdict: Result<Handle, (proto::ErrorCode, String)>) -> Decision {
""" + finish + """
}
""")

with Path("gate.rs").open("a") as gate:
    gate.write(f"""
mod opened;
mod registry_ids;
fn retain_table(table: &mut HashMap<u32, Handle>, keep: impl Fn(&u32, &Handle) -> bool) {{
    table.retain(|k, h| keep(k, h))
}}

impl Connection {{
    fn withdraw(&mut self, channel: u32) -> Option<Handle> {{
        {withdraw}
    }}

    fn restore(&mut self, channel: u32, previous: Handle) {{
        {restore}
    }}

    fn collect(&mut self) {{
        {predicate}
    }}

    fn store_handle(&mut self, channel: u32, handle: Handle) {{
        {store}
    }}
}}
""")
