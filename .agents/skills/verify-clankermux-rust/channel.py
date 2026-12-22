from hashlib import sha256
from pathlib import Path
import re

connection = Path("server-connection.rs").read_text()
control = Path("control.rs").read_text()


def one(text, pattern):
    found, = re.findall(pattern, text, re.M | re.S)
    return found


def method(name):
    return one(connection, rf"^    fn {name}\(.*?^    }}\n")


def body(source):
    return source.split("\n", 1)[1].removesuffix("    }\n")


def drop(source):
    return source.replace("=> return,", "=> return Next::Drop,")


deny = method("refuse_read_only")
data = method("input")
view = method("viewport")
end = method("end")
binding = one(control, r"^    let (\(\w+, \w+\)) = oneshot::channel\(\);\n    s\.queue_input\(")
awaited = one(control, r"^        if (\w+)\.await\.is_err\(\) \{")
handoff = one(control, r"^    s\.queue_input\(([^\n]+)\)\?;$")
digest = sha256("\0".join([deny, data, view, end, binding, handoff, awaited]).encode()).hexdigest()
if digest != "ac3682bedc4c1040989c7524a79eb2a6fbddd15b7700fe0f9bb523ddff056356":
    raise SystemExit("Review channel dispatch, selected attachment and send handoff: " + digest)

deny = body(deny).replace("self.writer\n            .error(", "Next::Error(")
deny = deny.replace(', "attachment is read-only");', ')')
before, enqueue = body(data).split(
    "        let pushed = {\n            let mut s = session.lock().unwrap();\n")
args = one(enqueue, r"^            let pushed = s\.queue_input\(([^\n]+)\);$")
tail = enqueue.replace(f"s.queue_input({args})", "queued").replace("session::now()", "now")
select = one(tail, r"s\.attached\.iter_mut\(\)\.find\(\|a\| ([^\n]+)\)")
tail = tail.replace(f"s.attached.iter_mut().find(|a| {select})", "&mut s.attached")
tail = tail.replace("self.writer.error(channel, code, message);", "return Some((channel, code, message));")

first, last = body(view).split("        if let Err((code, message)) = session::check_size(&viewport.size)")
first = first.replace("return;", "return Next::Drop;", 1)
first = first.replace("proto::decode_object(payload)", "decoded").replace("Err(err)", "Err(())")
first = re.sub(r"self\.end\(\s+([^,]+),\s+(ErrorCode::\w+),.*?\);\n                return;",
               r"return Next::End(\1, \2);", first, flags=re.S)
last = last.replace("self.end(channel, code, message);\n            return;", "return Next::End(channel, code);")
last = last.replace("(code, message)", "(code, _)").replace("session.lock().unwrap().running()", "running")
last = last.replace("self.writer.error(channel, code, message);\n            return;", "return Next::Error(channel, code);")
last = last.replace("session::report_viewport(&self.registry, &session, id, viewport);",
                    "Next::Report(session, id, viewport)")
end = body(end).replace("h.end(code, message.clone())", "sending").replace("|h|", "|_|")
end = end.replace("self.writer.error(channel, code, message);", "return Some((channel, code));")

gate = Path("gate.rs")
gate.write_text(gate.read_text() + f"""
use proto::Viewport;

enum Next {{
    Drop,
    Error(u32, ErrorCode),
    End(u32, ErrorCode),
    Queue(u64, Shared, Vec<u8>, Option<oneshot::Sender<()>>),
    Check(Viewport),
    Report(Shared, u64, Viewport),
}}

impl Connection {{
    fn refuse_read_only(&self, channel: u32) -> Next {{
{deny}    }}

    fn input(&self, channel: u32, payload: &[u8]) -> Next {{
{drop(before)}        Next::Queue(id, session, {args})
    }}

    fn viewport(&self, channel: u32, decoded: Result<Viewport, ()>) -> Next {{
{first}        Next::Check(viewport)
    }}

    fn after_size(&self, channel: u32, viewport: Viewport, valid: Result<(), (ErrorCode, String)>,
                  running: Result<(), (ErrorCode, String)>) -> Next {{
        if let Err((code, _)) = valid{drop(last)}    }}

    fn end(&self, channel: u32, code: ErrorCode, sending: Result<(), ()>) -> Option<(u32, ErrorCode)> {{
{end}        None
    }}
}}

struct Updated {{ id: u64, last_input: Option<String> }}
struct Entries {{ attached: Option<Updated> }}

fn selected(a: &Updated, id: u64) -> bool {{ {select} }}

fn after_input(s: &mut Entries, channel: u32, now: String,
               queued: Result<(), (ErrorCode, String)>) -> Option<(u32, ErrorCode, String)> {{
        let pushed = {{
{tail}        None
}}

fn handoff(bytes: Vec<u8>, endpoints: (oneshot::Sender<()>, oneshot::Receiver<()>))
    -> ((Vec<u8>, Option<oneshot::Sender<()>>), oneshot::Receiver<()>) {{
    let {binding} = endpoints;
    (({handoff}), {awaited})
}}
""")

source = Path("session.rs").read_text()
live = one(source, r"^    pub fn live\(.*?^    }\n")
live_mut = one(source, r"^    pub fn live_mut\(.*?^    }\n")
record = one(source, r"^    pub fn record_viewport\(.*?^    }\n")
action = one(source, r"^enum ReportAction \{.*?^impl Session \{.*?^}\n")
submit = one(source, r"^pub fn report_viewport\(.*?^    drop\(s\);\n")
digest = sha256((live + live_mut + record + action + submit).encode()).hexdigest()
if digest != "26fe66c1c3a5ebb84bf652167bc3606a87dedcf683e893e01b04563c4d68c183":
    raise SystemExit("Review VIEWPORT eligibility, attachment, application and coalescing: " + digest)

eligible = one(action, r"let eligible = (match self.size_owner \{.*?^                \});")
action = action.replace(eligible, "self.eligible(from)")
select = one(record, r"\.find\(\|a\| ([^\n]+)\) \{")
_, submit = submit.split("    let mut s = session.lock().unwrap();\n")
submit, _ = submit.split("    live.pending = Some(")
submit = submit.replace("s.record_viewport(from, &report.size)", "record(found, &report.size)")
publish = """            let changed = s.to_proto(false);
            let events = s.changes(session, Some(changed));
            drop(s);
            events.publish(registry);"""
if submit.count(publish) != 1:
    raise SystemExit("Review immediate VIEWPORT summary capture, reservation, unlock and publication")
submit = submit.replace(publish, "            return true;").replace("return;", "return false;")
size = Path("size.rs")
size.write_text(size.read_text() + f"""
use proto::ViewportIntent;
{action}
impl Session {{
    fn eligible(&self, from: u64) -> bool {{ {eligible} }}
{live}{live_mut}}}

fn selected(a: &Attachment, id: u64) -> bool {{ {select} }}

fn submit(s: &mut Session, found: Option<&mut Attachment>, from: u64, report: Viewport, schedule: &mut bool) -> bool {{
{submit}    queue(live, from, report, recorded, schedule);
    false
}}
""")
