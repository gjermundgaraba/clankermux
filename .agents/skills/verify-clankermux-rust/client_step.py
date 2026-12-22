from pathlib import Path
from hashlib import sha256
import re


def get(source, pattern):
    result, = re.findall(pattern, source, re.S | re.M)
    return result


def replace(s, old, new):
    pre, post = s.split(old)
    return pre + new + post


cli = Path("cli-attach.rs").read_bytes().decode()
if sha256(cli.encode()).hexdigest() != "76d5c37b4d134f4c136a5de4ddd8231c5084d14196d500cd955a6b4a55d2a77d":
    raise SystemExit("Review Shell::apply, write_out, the continuation after LinkEvent::Frame, "
                     "window and input handling, and the retry loop including the carried backoff")
src = Path("attachment.rs").read_bytes().decode()
held = Path("client.rs").read_text()
handle = get(src, r"^    pub fn handle\(.*?^    }\n")
kind = get(handle, r"^        let kind = frame.header.frame_type;\n        match kind \{\n")
arms = get(handle, r"^            FrameType::Gap =>.*?(?=^            other =>)")
for key in ("Gap", "Closed", "ErrorMessage"):
    arms = replace(arms, f"{key} = frame.json()?", f"{key} = frame.{key.lower()}(decode)?")
done = get(handle, r"^        }\n        Ok\(\(\)\)\n    }\n$")
apply = get(cli, r"^    fn apply\(.*?^    }\n")
gap = get(apply, r"^            Action::Gap[^\n]*\n")
apply = get(apply, r"^            Action::Closed\(closed\).*")
apply = replace(apply, 'Error::Server(error).to_string()', 'error')
apply = replace(apply, 'write_out(', 'write_out(&mut self.console, ')
write = get(cli, r"^fn write_out\(.*?^}\n")
write = replace(write, "fn write_out(bytes: &[u8])", "fn write_out(out: &mut Console, bytes: &[u8])")
write = replace(write, "    let mut out = std::io::stdout().lock();\n", "")
deliver = get(src, r"^    fn deliver\(.*?^    }\n")
deliver = replace(deliver, "emit: &mut impl FnMut(Action, Option<&mut Terminal<H>>, Option<&Session>),",
                  "emit: &mut Calls<Action, Terminal<H>>,")
deliver = replace(deliver, "emit(action,", "observe(emit, action,")
term = get(src, r"^impl<H: Handler> State<H> \{.*?^}\n")
action = get(src, r"^pub (enum Action \{.*?^}\n)")
term_method = get(src, r"^    pub fn term\(.*?^    }\n")
marker = get(src, r"^    fn check_marker\(.*?^    }\n")
stream = get(src, r"^    fn stream\(.*?^    }\n")
stream = replace(stream, "emit: &mut impl FnMut(Action, Option<&mut Terminal<H>>, Option<&Session>),",
                 "emit: &mut Calls<Action, Terminal<H>>, decode: &Decode,")
for report in ("Resized", "Exited"):
    stream = replace(stream, f"{report} = frame.json()?", f"{report} = frame.{report.lower()}(decode)?")
dispatch = get(cli, r"^                        Ok\(\(\)\) => \{\n                            if let Some\(outcome\).*?^                    continue;\n")
dispatch = replace(dispatch, "break outcome;", "return Path::Stop(outcome);")
dispatch = replace(dispatch, "break Outcome::Failed(err.to_string())", "return Path::Failed(err)")
fresh = get(dispatch, r"attachment = Attachment::new\(\);.*?^                    } else if attached \{.*?^                    }\n")
dispatch = replace(dispatch, fresh, "return Path::Fresh;\n                    }\n")
dispatch = replace(dispatch, "continue;", "Path::Remain")
base = held[:held.index("struct Record")]
base = replace(base, "struct Decoder<H> {", "struct Owned<T> { term: T }\nstruct Decoder<H> {")
base = replace(base, "    fn into_terminal(self)", """    fn owned(self) -> Result<Owned<Terminal<H>>, ()> {
        match self.into_terminal() {
            Ok(term) => Ok(Owned { term }),
            Err(e) => Err(e),
        }
    }
    fn into_terminal(self)""")
dispatch_held = get(held, r"^    fn snapshot_end\(.*?(?=^    fn stream\()")
dispatch_held = replace(dispatch_held, "fn handle(", "fn dispatch_held(")
dispatch_held = replace(dispatch_held, "emit: &mut Record", "emit: &mut Calls<Action, Terminal<H>>, decode: &Decode")
dispatch_held = replace(dispatch_held, "self.handle(held, emit)?;", "self.dispatch_held(held, emit, decode)?;")
dispatch_held = replace(dispatch_held, "self.stream(&frame, emit)?;", "self.stream(&frame, emit, decode)?;")
dispatch_held = replace(dispatch_held, ".map(|s| s.status)", ".map(|s| status(s))")
dispatch_held = replace(dispatch_held, "let term = decoder\n", "let Owned { term } = decoder\n")
dispatch_held = replace(dispatch_held, ".into_terminal()", ".owned()")
snapshot = get(handle, r"^            FrameType::Snapshot => \{.*?(?=^            FrameType::SnapshotEnd =>)")
snapshot = replace(snapshot, "push(&frame.payload)", "push(&frame.payload, reader)")
snapshot = replace(snapshot, ".ready_available()", ".ready_available(reader)")
snapshot = replace(snapshot, ".ready()", ".ready(reader)")
snapshot = replace(snapshot, ".drain_pages()", ".drain(reader)")
history = """
    fn history(&mut self, frame: Frame, emit: &mut Calls<Action, Terminal<H>>, reader: &mut Reader<H>)
        -> Result<(), Error> {
""" + kind + snapshot + "            _ => unreachable!(),\n" + done
impl = src.split("#[cfg(test)]")[0]
start = "".join(get(impl, rf"^    pub fn {name}\(.*?^    }}\n") for name in ("new", "open", "resume", "ended"))
attached = get(impl, r"^    fn attached\(.*?^    }\n")
attached = replace(attached, "attached: Attached", "attached: Attached, create: &mut Factory<H>")
attached = replace(attached, "Decoder::with_handler(H::default())", "create.with_handler(H::default())")
attached = replace(attached, ".set_max_continuation_bytes(self.continuation)",
                   ".set_max_continuation_bytes(self.continuation, create)")
channel = get(cli, r"^const CHANNEL:.*?;\n")
active = get(cli, r"^fn active_size\(.*?^}\n")
login = get(cli, r"^    let resume = attachment.open.*?^}\n")
login = replace(login, "conn.open(", "conn.offer(")
Path("client_step.rs").write_text(
    base + """
use proto::{Closed, ErrorMessage, Exit, Exited, Gap, Resized, parse_output};
impl<H> Terminal<H> {
    fn vt_write(&mut self, _bytes: &[u8]) { unreachable!() }
    fn resize(&mut self, _cols: u16, _rows: u16, _cw: u32, _ch: u32) -> Result<(), ()> { unreachable!() }
}
struct Reader<H>(std::marker::PhantomData<H>);
impl<H> Decoder<H> {
    fn push(&mut self, _: &[u8], _: &mut Reader<H>) { unreachable!() }
    fn ready_available(&self, _: &mut Reader<H>) -> bool { unreachable!() }
    fn ready(&mut self, _: &mut Reader<H>) -> Result<(), ()> { unreachable!() }
    fn drain(&mut self, _: &mut Reader<H>) -> Result<(), ()> { unreachable!() }
}
use proto::{Welcome, Attached};
struct Factory<H>(std::marker::PhantomData<H>);
impl<H> Factory<H> {
    fn with_handler(&mut self, _: H) -> Result<Decoder<H>, ()> { unreachable!() }
}
impl<H> Decoder<H> {
    fn set_max_continuation_bytes(&mut self, _: usize, _: &mut Factory<H>) -> Result<(), ()> { unreachable!() }
}
struct Decode;
fn status(s: &Session) -> proto::Status { s.status }
impl Frame {
    fn resized(&self, _: &Decode) -> Result<Resized, Error> { unreachable!() }
    fn exited(&self, _: &Decode) -> Result<Exited, Error> { unreachable!() }
    fn gap(&self, _: &Decode) -> Result<Gap, Error> { unreachable!() }
    fn closed(&self, _: &Decode) -> Result<Closed, Error> { unreachable!() }
    fn errormessage(&self, _: &Decode) -> Result<ErrorMessage, Error> { unreachable!() }
}

struct Calls<T,U>(Vec<(T,U)>);
fn observe<T,U>(_: &mut Calls<T,U>, _: T, _: Option<&mut U>, _: Option<&Session>) { unreachable!() }
""" + action + get(src, r"^pub\(crate\) fn keeps_attachment\(.*?^}\n") + term + """
impl<H: Handler + Default> Attachment<H> {
""" + get(src, r"^    fn end\(.*?^    }\n") + deliver + term_method + stream + marker + history + start + attached + dispatch_held + """
    fn handle(&mut self, frame: Frame, emit: &mut Calls<Action, Terminal<H>>, decode: &Decode)
        -> Result<(), Error> {
""" + kind + arms + '            _ => unreachable!(),\n' + done + """
}

struct Console;
impl Console {
    fn write_all(&mut self, _: &[u8]) -> Result<(), ()> { unreachable!() }
    fn flush(&mut self) -> Result<(), ()> { unreachable!() }
}
struct Shell { reopen: bool, console: Console }
enum Outcome { Closed(Closed), Failed(ErrorMessage) }
""" + write + """
impl Shell {
    fn apply(&mut self, action: Action) -> Option<Outcome> {
        match action {
            Action::Screen | Action::Output(_) | Action::Resized { .. } | Action::Exited(_) => unreachable!(),
""" + gap + apply + """
}

enum Path { Remain, Fresh, Failed(Error), Stop(Outcome) }
fn following(shell: &mut Shell, result: Result<(),Error>, outcome: Option<Outcome>) -> Path {
    match result {
""" + dispatch + "}\n" + """use proto::{Open, Size};
struct Options { session: String, read_only: bool }
struct Login { opts: Options, outer: Size }
struct Connection { welcome: Welcome }
impl Connection {
    fn offer(&self, _channel: u32, _request: &Open) -> (u32, Open) { unreachable!() }
}
""" + channel + active + """fn login<H: Handler + Default>(automatic: bool, shell: &Login, attachment: &mut Attachment<H>, conn: &Connection) -> (u32, Open) {
""" + login
)
with Path("client_step.rs").open("a") as out:
    for name, caller in (("initial", "let frames ="), ("again", "link = match")):
        call = get(cli, caller + r" open\((.*?), &shell, &mut attachment, &conn\)")
        out.write(f"""fn {name}<H: Handler + Default>(shell: &Login, attachment: &mut Attachment<H>, conn: &Connection) -> (u32, Open) {{
    login({call}, shell, attachment, conn)
}}
""")
