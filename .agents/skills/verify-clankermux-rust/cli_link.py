from pathlib import Path
import re


def get(source, pattern):
    part, = re.findall(pattern, source, re.S | re.M)
    return part


def replace(source, before, after):
    prefix, suffix = source.split(before)
    return prefix + after + suffix


cli = Path("cli-attach.rs").read_bytes().decode()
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
lost = get(cli, r"^                LinkEvent::Lost\(Some.*?^                }\n            },")
lost = replace(lost, "open(&shell, &mut attachment, &conn)", "open(&conn)")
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
use proto::{ErrorMessage, FrameType, Size, Viewport};
#[derive(Clone,Copy)]
struct Dimensions { ws_col:u16, ws_row:u16, ws_xpixel:u16, ws_ypixel:u16 }
""" + errors + get(cli, r"^const CHANNEL:.*?;\n") + """
struct History<T>(Vec<T>);
enum Attempt { Input(FrameType,u32,Vec<u8>), Viewport(FrameType,u32,Viewport) }
struct Connection {
    key: usize,
    opening: Result<Receiver,Error>,
    send_result: Result<(),Error>,
    calls: History<Attempt>,
}
struct Connecting;
struct Receiver;
struct Options { read_only: bool }
struct Shell { opts: Options, outer: Size, painted: Option<Size> }
impl Shell { fn paint(&mut self) { unreachable!() } }
impl Connection {
    fn send(&mut self, _: FrameType, _: u32, _: &[u8]) -> Result<(),Error> { unreachable!() }
    fn send_json(&mut self, _: FrameType, _: u32, _: &Viewport) -> Result<(),Error> { unreachable!() }
}
enum Link { Up { conn: Connection, frames: Receiver }, Down(Connecting) }
enum LinkEvent { Lost(Option<Error>), Connected(Connection), Refused(Error) }
enum Path { Up { conn: Connection, frames: Receiver }, Down, Failed(Error) }
fn open(_: &Connection) -> Result<Receiver,Error> { unreachable!() }
"""
code = prefixes + size + get(cli, r"^enum Keys \{.*?^}\n") + """
fn resize(mut shell: Shell, link: &mut Link, ws: Option<Dimensions>) -> Shell {
""" + viewport + """    shell
}
fn keyboard(shell: Shell, link: &mut Link, keys: Keys) -> bool {
""" + keyboard + """    false
}
fn next(event: LinkEvent) -> Path {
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
Path("cli_link.rs").write_text(code + turn)
