from pathlib import Path
import re

source = Path("connection.rs").read_bytes().decode()


def get(text, pattern):
    part, = re.findall(pattern, text, re.S | re.M)
    return part


def replace(source, before, after):
    prefix, suffix = source.split(before)
    return prefix + after + suffix


frame = get(source, r"^pub struct Frame \{.*?^}\n")
budget = get(source, r"^const EVENT_QUEUE_BYTES: .*?;\n")
route = get(source, r"^fn route\(.*?^}\n")
prefix = """fn route(
    routes: &Mutex<Routes>,
    outgoing: &WeakSender<Vec<u8>>,
    frame: Frame,
) -> Result<(), Error> {
    let mut routes = routes.lock().unwrap();
"""
if not route.startswith(prefix):
    raise SystemExit("Review route before locking: expected only the function signature before the lock")
body = route.removeprefix(prefix)
if not body.startswith("    let channel = frame.header.channel;\n"):
    raise SystemExit("Review route before dispatch: expected the channel read immediately after locking")
branch = get(body, r"^    if channel != 0 \{.*?^    }\n")
body = replace(body, branch, "    if channel != 0 { return Err(Error::Attachment); }\n")
body = replace(body, "routes.ended.borrow()", "routes.ended")
for key in ["reply", "error", "event"]:
    decl = get(body, rf"^            let {key}: [^\n]+? = frame.json\(\)\?;")
    body = replace(body, decl, decl.replace("frame.json()", f"frame.{key}(parse)"))
body = replace(body, "tx.send(Ok(reply.result))", "tx.complete(Ok(reply.result), callbacks)")
body = replace(body, "tx.send(Err(error))", "tx.complete(Err(error), callbacks)")
event_send = get(body, r"tx.send\(event, [^\n]+?\)(?= \{)")
body = replace(body, event_send, event_send.replace("tx.send(", "tx.post(")[:-1] + ", cost, posted)")
body = replace(body, 'Error::Protocol(format!("{other:?} on channel 0"))', "Error::Unexpected(other)")
events = get(source, r"^    pub fn events\(.*?^    }\n")
events = replace(events, "pub fn events(&self) -> Receiver<Numbered>", "pub fn events(routes: &mut Locked, endpoint: &Pair) -> usize")
events = replace(events, "queue::channel(EVENT_QUEUE_BYTES)", "channel(EVENT_QUEUE_BYTES, endpoint)")
events = replace(events, "        let mut routes = self.routes.lock().unwrap();\n", "")
events = replace(events, "routes.ended.borrow()", "routes.ended")

Path("arrival.rs").write_text("""use proto::{FrameType, Header, Numbered, ErrorMessage};
""" + frame + budget + """
pub struct Pair;
struct Decode<F,R,E,N>(std::marker::PhantomData<(F,R,E,N)>);
type Parse = Decode<Frame,proto::Reply,ErrorMessage,Numbered>;
struct Remaining<T>(std::marker::PhantomData<T>);
type Pending = Remaining<Callback>;
struct Port;
struct Posted;
type Response = Result<serde_json::Value,ErrorMessage>;
struct Log<T>(std::marker::PhantomData<T>);
type Callbacks = Log<Response>;
struct Endpoint<T>(std::marker::PhantomData<T>);
type Callback = Endpoint<Response>;
pub struct Locked {
    pending: Pending,
    events: Option<Port>,
    ended: Option<usize>,
}
enum Error {
    Attachment,
    Unexpected(FrameType),
    Desync(String),
    Server(ErrorMessage),
    Decode(usize),
}
enum SendError<T> { Full(T), Closed }
fn channel(_: usize, _: &Pair) -> (Port, usize) { unreachable!() }
impl Callback {
    fn complete(self, _: Result<serde_json::Value, ErrorMessage>, _: &mut Callbacks) { unreachable!() }
}
impl Pending {
    fn remove(&mut self, _: &i64) -> Option<Callback> { unreachable!() }
}
impl Port {
    fn post(&self, _: Numbered, _: usize, _: usize, _: &mut Posted) -> Result<(), SendError<Numbered>> { unreachable!() }
}
impl Frame {
    fn reply(&self, _: &Parse) -> Result<proto::Reply, Error> { unreachable!() }
    fn error(&self, _: &Parse) -> Result<ErrorMessage, Error> { unreachable!() }
    fn event(&self, _: &Parse) -> Result<Numbered, Error> { unreachable!() }
}
""" + events + """
fn route(routes: &mut Locked, frame: Frame, parse: &Parse, cost: usize,
         posted: &mut Posted, callbacks: &mut Callbacks) -> Result<(), Error> {
""" + body)
