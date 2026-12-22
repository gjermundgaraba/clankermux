from hashlib import sha256
from pathlib import Path
import re

connection = Path("server-connection.rs").read_text()
attach = Path("attach.rs").read_text()
control = Path("control.rs").read_text()
client = Path("attachment.rs").read_text()
session = Path("session.rs").read_text()
ws = Path("ws.rs").read_text()
registry = Path("registry.rs").read_text()


def one(source, pattern):
    match, = re.findall(pattern, source, re.M | re.S)
    return match


def method(source, name):
    return one(source, rf"^    (?:pub )?fn {name}\(.*?^    }}\n")


access = one(connection, r"^pub\(crate\) enum Access \{.*?^impl Access \{.*?^}\n")
writable = one(connection, r"^enum Writable \{.*?^}\n")
permits = method(connection, "permits")
lookup = method(connection, "handle")
write = method(connection, "writable")
handle = one(attach, r"^pub struct Handle \{.*?^}\n")
sender = one(handle, r"^    close: mpsc::UnboundedSender<Ending>,\n")
state = one(attach, r"^#\[derive\([^\n]+\)\]\npub enum ChannelState \{.*?^}\n")
observe = method(attach, "state")
upgrade = method(attach, "session")
keep = one(client, r"^pub\(crate\) fn keeps_attachment\(.*?^}\n")
request, request_id, rejection = one(connection,
    r"(^        if !self\.permits\(&request\) \{\n)"
    r"            self\.writer\.reject\(\n                (.+?),\n                \(\n"
    r"                    (ErrorCode::\w+),\n")
scope, channel, refusal, force = one(connection,
    r"(^        if let Some\(session\) = self\.access\.session\(\)\n            && open\..*?\n        \{\n)"
    r"            self\.writer\.error\(\n                (.+?),\n                (ErrorCode::\w+),\n"
    r"                [^\n]+\n            \);\n            return;\n"
    r"(        }\n        if matches!\(self\.access, .*?^        }\n)")


def omitted(source, *parts):
    for part in parts:
        before, source = source.split(part, 1)
        yield before
    yield source


context = [
    one(control, r"^pub fn dispatch\(.*?^    match call \{\n"),
    one(session, r"^use std::sync::\{Arc, Mutex\};\n"),
    one(ws, r"^use proto::\{[^\n]+\n"),
    one(ws, r"^async fn serve_socket<.*?^}\n\nimpl<.*? FrameReader for .*?^}\n"),
    one(registry, r"^pub struct Config \{.*?^}\n"),
    one(registry, r"^pub struct Registry \{.*?^}\n"),
    *omitted(connection, access, writable, request, request_id, rejection, permits, lookup,
             scope, channel, refusal, force, write),
    *omitted(attach, handle, state, observe, upgrade),
    sender,
    *omitted(client, keep),
]
digest = sha256("\0".join(context).encode()).hexdigest()
if digest != "d6e1fbe2c06cc434e5a3effaf8e87a75e31fb11fae34afd13003ca83cd36b7c1":
    raise SystemExit("Review connection setup, framing, handshake, request and OPEN projections: " + digest)

def routing(connection):
    def part(begin, end):
        before, rest = connection.split(begin)
        body, after = rest.split(end, 1)
        return body

    body = part("    async fn receive(", "        ControlFlow::Continue(())")
    route = body.split("\n", 1)[1]
    mailbox = one(method(attach, "close"), r"^        let _ = self\.(\w+)\.send\(Ending::Closed\(Closed \{")
    close = part("            FrameType::Close => {\n", "                    handle.close();")
    route = route.replace(close + "                    handle.close();\n                }\n            }",
                          "\n                Action::Close(channel)\n            }")
    route = route.replace("        match frame_type {", "        Ok(match frame_type {")
    route = route.replace("_ => {}\n        }\n", "_ => Action::Drop,\n        })\n")

    def fatal(body):
        return re.sub(
            r"self\.fatal\(\s*(ErrorCode::\w+),.*?\);\n +return ControlFlow::Break\(\(\)\);",
            r"return Err(\1);", body, flags=re.S)

    route = re.sub(r"self\.(\w+)(\([^\n]+?\))(?:\.await|\?)?,\n",
                   lambda m: "Action::" + m[1].title() + m[2] + ",\n", fatal(route))
    route = route.replace("return self.hello(payload);", "return Ok(Action::Hello(payload));")
    hello = part("    fn hello(&mut self, payload: &[u8]) -> ControlFlow<()> {\n",
                 "        ControlFlow::Continue(())")
    hello = fatal(hello).replace("serde_json::from_slice::<serde_json::Value>(payload)", "raw")
    hello = hello.replace("serde_json::Value::as_u64", "|v| v.as_u64()")
    hello = hello.replace("serde_json::from_value::<Hello>(raw)", "decoded")
    hello = hello.replace("self.writer.send_json(", "return Ok((").replace("&Welcome", "Welcome")
    hello = hello.removesuffix("        );\n") + "        ));\n"
    hello = hello.replace("ghostty_vt::ENGINE", "engine").replace("Err(err)", "Err(())")
    envelope = part("    fn request(&mut self, payload: &[u8]) -> ControlFlow<()> {\n",
                    "        if !self.permits(&request) {")
    envelope = envelope.replace("proto::decode_object(payload)", "typed")
    envelope = envelope.replace("serde_json::from_slice::<serde_json::Value>(payload)", "raw")
    envelope = re.sub(r' +let message = format!\("malformed request: [^\n]+\n', '', envelope)
    envelope = re.sub(
        r"self\.writer\.reject\((.+?), \((ErrorCode::\w+), message\)\);\n"
        r" +return ControlFlow::Continue\(\(\)\);",
        r"return Ok(Err((\1, \2)));", fatal(envelope)).replace("Err(err)", "Err(())")
    setup = part("    let mut state = Connection {\n", "    };")
    setup = setup.replace("        writer,\n", "").replace("        pending: control::Pending::default(),\n", "")
    delay = part("tokio::time::sleep_until(accepted + ", ");")
    guard = part("() = &mut hello_timeout, if ", " => break,")
    frame = part("        let (header, payload) = match frame {", "        if state.receive(")
    frame = frame.replace("e.kind() == io::ErrorKind::InvalidData", "e")
    frame = re.sub(
        r"state\.fatal\((ErrorCode::\w+), e.to_string\(\)\);\n                break;",
        r"return Err(\1);", frame).replace("=> break,", "=> return Ok(None),")
    timer = """
    fn deadline(state: &Connection, limits: &Limits) -> (std::time::Duration, bool) {
        (""" + delay + ", " + guard + """)
    }

    fn read<'a>(frame: Result<Option<(Header, &'a [u8])>, bool>)
        -> Result<Option<(Header, &'a [u8])>, ErrorCode> {
        let (header, payload) = match frame {""" + frame + """        Ok(Some((header, payload)))
    }

"""
    return """
use std::time::Duration;
use proto::{FrameType, Header, Hello, Welcome, Limits};
struct Config { version: String, limits: Limits }
struct Registry { config: Config, incarnation: String }
enum Action<'a> {
    Hello(&'a [u8]),
    Request(&'a [u8]),
    Open(u32, &'a [u8]),
    Input(u32, &'a [u8]),
    Viewport(u32, &'a [u8]),
    Close(u32),
    Drop,
}
impl Connection {
""" + timer + """    fn start(access: Access, registry: Registry) -> Self {
        Self {
""" + setup + """        }
    }

    fn route<'a>(&self, header: Header, payload: &'a [u8]) -> Result<Action<'a>, ErrorCode> {
""" + route + """    }

    fn hello(&mut self, raw: Result<serde_json::Value, ()>, decoded: Result<Hello, ()>,
             engine: &str) -> Result<(FrameType, u32, Welcome), ErrorCode> {
""" + hello + """    }

    fn envelope(&self, typed: Result<proto::Request, ()>, raw: Result<serde_json::Value, ()>)
        -> Result<Result<proto::Request, (i64, ErrorCode)>, ErrorCode> {
""" + envelope + """        Ok(self.admit(request))
    }

    fn close_target(&self, channel: u32) -> Option<(u64, u64)> {
""" + close + """                    Some((handle.id, handle.""" + mailbox + """))
                } else {
                    None
                }
    }

    fn drop_close(&self, channel: u32) -> Option<u64> {
        match self.close_target(channel) {
            Some((id, _)) => Some(id),
            None => None,
        }
    }
}
"""

Path("gate.rs").write_text(
    """use std::sync::{Arc, Weak, Mutex, atomic::{AtomicBool, Ordering}};
use std::collections::HashMap;
use proto::{ErrorCode, Open};
"""
    + one(connection, r"^use proto::catalog::[^\n]+\n")
    + one(session, r"^pub type Shared = [^\n]+\n")
    + "pub struct Session {\n" + one(session, r"^    pub id: String,\n") + "}\n"
    + access + writable + handle.replace(sender, "    close: u64,\n") + state
    + "impl Handle {\n" + observe + upgrade + "}\n"
    + """struct Connection {
    registry: Registry,
    hello: Option<Hello>,
    subscribed: bool,
    access: Access,
"""
    + one(connection, r"^    channels: HashMap<[^\n]+\n}\n")
    + "impl Connection {\n" + permits + lookup + write
    + """
    fn admit(&self, request: proto::Request) -> Result<proto::Request, (i64, ErrorCode)> {
"""
    + request + f"            return Err(({request_id}, {rejection}));\n"
    + """        }
        Ok(request)
    }

    fn open_access(&self, channel: u32, mut open: Open) -> Result<Open, (u32, ErrorCode)> {
"""
    + scope + f"            return Err(({channel}, {refusal}));\n" + force
    + """        Ok(open)
    }
}
"""
    + keep + routing(connection)
)
