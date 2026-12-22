from hashlib import sha256
from pathlib import Path
import re


def get(source, pattern):
    part, = re.findall(pattern, source, re.S | re.M)
    return part


def replace(source, before, after):
    prefix, suffix = source.split(before)
    return prefix + after + suffix


cli = Path("cli-attach.rs").read_bytes().decode()
activity = Path("cli-activity.rs").read_bytes()
if sha256(activity).hexdigest() != "11bb6d194a9dee03e7bab1d0d53b688a0d1d31946a87b2d71bbfa6f5f923028a":
    raise SystemExit("Review the supplied Activity::typed observation and rerun the split-input tests")
client = Path("connection.rs").read_bytes().decode()
errors = get(client, r"^pub enum Error \{.*?^}\n")
errors = replace(errors, "Arc<io::Error>", "usize")
size = get(cli, r"^fn outer_size\(.*?^}\n")
size = replace(size, "fn outer_size()", "fn outer_size(ws: Option<Dimensions>)")
size = replace(size, "    let ws = termios::tcgetwinsize(std::io::stdout()).ok();\n", "")
viewport = get(cli, r"^            _ = winch.recv\(\) => \{\n(.*?)^                continue;\n            },\n")
viewport = viewport.replace("continue;", "return shell;")
viewport = replace(viewport, "outer_size()", "outer_size(ws)")
viewport = replace(viewport, "shell.paint(attachment.term())", "shell.paint()")
keyboard = get(cli, r"^        let \(bytes, detach\) = match keys \{.*?^        if detach \{.*?^        }\n")
keyboard = replace(keyboard, "break Outcome::Shortcut", "return true")
keyboard = replace(keyboard, "shell.input(&link,", "shell.input(link,")
methods = get(cli, r"^    fn attached\(.*?^    fn input\(.*?^    }\n")
methods = methods.replace("link: &Link", "link: &mut Link")
methods = replace(methods, "self.activity.typed(bytes)", "self.activity.typed(bytes, &self.observe)")
report = get(cli, r"^fn report\(.*?^}\n")
report = replace(report, "conn: &Connection", "conn: &mut Connection")
attached = get(cli, r"^                    let attached = .*?;\n")
attached = replace(attached, "frame.header.frame_type", "kind")
after = get(cli, r"^                    if shell.reopen \{.*?^                    }\n")
after = replace(after, "                        attachment = Attachment::new();\n", "")
after = replace(after, "link = Link::Down(reconnect(shell.opts.endpoint.clone()));", "return true;")
after = replace(after, "shell.attached(&link, attachment.session.as_ref())", "shell.attached(link, session)")
lost = get(cli, r"^                LinkEvent::Lost\(Some.*?^                }\n            },")
lost = replace(lost, "&shell, &mut attachment, &conn", "shell, &conn")
lost = replace(lost, "outer_size()", "outer_size(ws)")
lost = replace(lost, "            },", "")
lost = lost.replace("break Outcome::Failed(err.to_string())", "return Path::Failed(err)")
lost = replace(lost, "link = Link::Down(reconnect(shell.opts.endpoint.clone()));\n                    continue;",
               "return Path::Down;")
lost = replace(lost, "link = match ", "return match ")
lost = replace(lost, "Link::Up { conn, frames }", "Path::Up { conn, frames }")
lost = replace(lost, "Link::Down(reconnect(shell.opts.endpoint.clone()))", "Path::Down")
lost = replace(lost, "                    continue;\n", "")
retry = get(cli, r"^            match crate::connect.*?^            }\n")
retry = replace(retry, "crate::connect(&endpoint).await", "attempt")
retry = replace(retry, "return Ok(conn)", "Some(Ok(conn))")
retry = replace(retry, "return Err(err)", "Some(Err(err))")
retry = replace(retry, "Err(_) => {}", "Err(_) => None,")
prefixes = """
use proto::{ErrorMessage, FrameType, Size, SizePolicy, Viewport, ViewportIntent, Welcome};
#[derive(Clone,Copy)]
struct Dimensions { ws_col:u16, ws_row:u16, ws_xpixel:u16, ws_ypixel:u16 }
""" + errors + get(cli, r"^const CHANNEL:.*?;\n") + """
struct History<T>(Vec<T>);
enum Attempt { Input(FrameType,u32,Vec<u8>), Viewport(FrameType,u32,Viewport) }
struct Opening<S,T>(S,T);
struct Connection {
    welcome: Welcome,
    opening: Opening<Size,Result<Receiver,Error>>,
    report_result: Result<(),Error>,
    send_result: Result<(),Error>,
    calls: History<Attempt>,
}
struct Connecting;
struct Receiver;
struct Options { read_only: bool }
struct Session { status: proto::Status, size: proto::SizeInfo }
struct Observation;
mod activity {
    pub struct Activity;
    impl Activity {
        pub fn default() -> Self { unreachable!() }
        pub fn typed(&mut self, _: &[u8], _: &super::Observation) -> bool { unreachable!() }
    }
}
struct Shell {
    opts: Options, outer: Size, disconnected_at: Option<Size>,
    activity: activity::Activity, observe: Observation, reopen: bool, painted: Option<Size>,
}
fn active_size(_: &Connection) -> bool { unreachable!() }
impl Shell { fn paint(&mut self) { unreachable!() } }
impl Connection {
    fn send(&mut self, _: FrameType, _: u32, _: &[u8]) -> Result<(),Error> { unreachable!() }
    fn send_json(&mut self, _: FrameType, _: u32, _: &Viewport) -> Result<(),Error> { unreachable!() }
}
enum Link { Up { conn: Connection, frames: Receiver }, Down(Connecting) }
enum LinkEvent { Lost(Option<Error>), Connected(Connection), Refused(Error) }
enum Path { Up { conn: Connection, frames: Receiver }, Down, Failed(Error) }
fn open(_: bool, _: &Shell, _: &Connection) -> Result<Receiver,Error> { unreachable!() }
"""
code = prefixes + size + report + "impl Shell {\n" + methods + "}\n" + get(cli, r"^enum Keys \{.*?^}\n") + """
fn resize(mut shell: Shell, link: &mut Link, ws: Option<Dimensions>) -> Shell {
""" + viewport + """    shell
}
fn keyboard(shell: &mut Shell, link: &mut Link, keys: Keys) -> bool {
""" + keyboard + """    false
}
fn after(shell: &mut Shell, link: &mut Link, kind: FrameType, session: Option<&Session>) -> bool {
""" + attached + after + """    false
}
fn next(event: LinkEvent, shell: &mut Shell, ws: Option<Dimensions>) -> Path {
    match event {
""" + lost + """    }
}
fn retry(attempt: Result<Connection,Error>) -> Option<Result<Connection,Error>> {
""" + retry + """}
"""
code = code.replace("&link)", "link)")
start = get(cli, r"^        let mut backoff = Duration[^\n]*;\n")
delay = get(cli, r"^            tokio::time::sleep\(backoff\).await;\n            backoff = [^\n]+;\n")
delay = replace(delay, "tokio::time::sleep(backoff).await;", "let sleep = backoff;")
code += "use std::time::Duration;\nfn delay(prev: Option<Duration>) -> (Duration,Duration) {\n" + start
code += "    if let Some(previous) = prev { backoff = previous; }\n" + delay + "    (sleep,backoff)\n}\n"
turn = get(cli, r"^fn reconnect\(.*?^}\n")
turn = replace(turn, """fn reconnect(endpoint: Endpoint) -> Connecting {
    Box::pin(async move {
""", """enum RetryOutcome {
    Again(Duration),
    Done(Result<Connection,Error>),
}
fn turn(prev: Option<Duration>, attempt: Result<Connection,Error>) -> (Duration,RetryOutcome) {
""")
turn = replace(turn, "        loop {\n", """        if let Some(previous) = prev { backoff = previous; }
        let sleep;
        {
""")
turn = replace(turn, "tokio::time::sleep(backoff).await;", "sleep = backoff;")
turn = replace(turn, "crate::connect(&endpoint).await", "attempt")
turn = replace(turn, "return Ok(conn)", "return (sleep, RetryOutcome::Done(Ok(conn)))")
turn = replace(turn, "return Err(err)", "return (sleep, RetryOutcome::Done(Err(err)))")
turn = replace(turn, "    })\n}\n", "    (sleep, RetryOutcome::Again(backoff))\n}\n")
new = get(cli, r"^    fn new\(opts: Options, outer: Size\).*?^    }\n")
new = replace(new, "outer: Size)", "outer: Size, observe: Observation)")
new = replace(new, """            repaint_at: None,
            pending: Vec::new(),
            keys_at: None,
            armed: None,""", "            painted: None, observe,")
initial = get(cli, r"^    let mut shell = Shell::new\(.*?^    let frames = open\(.*?;\n")
initial = replace(initial, "let mut shell", "let shell")
initial = replace(initial, "outer_size()", "outer_size(ws), observe")
initial = replace(initial, "    let mut attachment = Attachment::new();\n", "")
initial = replace(initial, "&shell, &mut attachment, &conn)?", "&shell, conn)")
start = "impl Shell {\n" + new + "}\n" + """
fn start(opts: Options, ws: Option<Dimensions>, observe: Observation, conn: &Connection)
    -> (Shell, Result<Receiver, Error>) {
""" + initial + "    (shell, frames)\n}\n"
Path("cli_link.rs").write_text(code + turn + start)
