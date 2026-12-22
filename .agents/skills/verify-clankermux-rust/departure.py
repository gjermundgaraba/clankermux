from pathlib import Path
import re

connection = Path("connection.rs").read_bytes().decode()


def get(source, pattern):
    match, = re.findall(pattern, source, re.M | re.S)
    return match


def replace(source, before, after):
    start, end = source.split(before)
    return start + after + end


send = get(connection, r"^    pub fn send\(.*?^    }\n")
send = replace(send, "&self,", "&mut self,")
send = replace(send, """Error::Protocol(format!(
                        "request is {} bytes; limit is {limit} bytes",
                        payload.len()
                    ))""", "Error::Size(payload.len(), limit)")
send = replace(send, "encode_frame(frame_type, channel, payload)", "encode_frame(frame_type, channel, payload, &self.env)")
json = get(connection, r"^    pub fn send_json<.*?^    }\n")
json = replace(json, "&self,", "&mut self,")
json = replace(json, "send_json<T: Serialize>", "send_json")
json = replace(json, "body: &T", "body: &Body")
json = replace(json, "serde_json::to_vec(body)", "self.serialize(body)")
json = replace(json, 'Error::Protocol(format!("cannot encode request: {e}"))', "Error::Serialize(e)")
json = replace(json, "encode_json_frame(frame_type, channel, body)", "encode_json_frame(frame_type, channel, body, &self.env)")
budget = get(connection, r"^const ATTACHMENT_QUEUE_BYTES: .*?;\n")
begin = get(connection, r"^    pub fn begin<.*?^    }\n")
begin = replace(begin, "begin<T: Serialize>(&self, method: &str, params: T)", "begin(&mut self, method: &str, params: Object)")
begin = replace(begin, "self.next_id.fetch_add(1, Ordering::Relaxed)", "self.allocate()")
begin = replace(begin, "oneshot::channel()", "self.reply_pair()")
begin = replace(begin, "let mut routes = self.routes.lock().unwrap();", "let routes = &mut *self;")
begin = replace(begin, "routes.ended.borrow().clone()", "routes.at_lock()")
begin = replace(begin, "routes.pending.insert(id, reply_tx);", "routes.insert(id, reply_tx);")
begin = replace(begin, "self.routes.lock().unwrap().pending.remove(&id);", "self.remove(id);")
begin = replace(begin, "&proto::Request {", "&request(proto::Request {")
begin = replace(begin, "            },\n", "            }),\n")
opening = get(connection, r"^    pub fn open\(.*?^    }\n")
opening = replace(opening, "&self,", "&mut self,")
opening = replace(opening, "Receiver<Frame>", "Receiver")
opening = replace(opening, "queue::channel(ATTACHMENT_QUEUE_BYTES)", "self.channel(ATTACHMENT_QUEUE_BYTES)")
opening = replace(opening, "let mut routes = self.routes.lock().unwrap();", "let routes = &mut *self;")
opening = replace(opening, "routes.ended.borrow().clone()", "routes.at_lock()")
opening = replace(opening, "routes.channels.contains_key(&channel)", "routes.occupied(channel)")
opening = replace(opening, "routes.channels.insert(channel, Channel::Open(tx));", "routes.register(channel, Channel::Open(tx));")
opening = replace(opening, "channel, open)?;", "channel, &attached(open))?;")
adapters = """use proto::Open;
struct Object;
struct Receiver;
struct Sender;
struct ReplySender;
struct Response;
enum Channel { Open(Sender) }
struct Reply { id: i64, rx: Response }
fn request(_: proto::Request<Object>) -> Body { unreachable!() }
fn attached(_: &Open) -> Body { unreachable!() }
impl Connection {
    fn at_lock(&mut self) -> Option<Error> { unreachable!() }
    fn occupied(&mut self, _: u32) -> bool { unreachable!() }
    fn register(&mut self, _: u32, _: Channel) { unreachable!() }
    fn channel(&mut self, _: usize) -> (Sender, Receiver) { unreachable!() }
    fn allocate(&mut self) -> i64 { unreachable!() }
    fn reply_pair(&mut self) -> (ReplySender, Response) { unreachable!() }
    fn insert(&mut self, _: i64, _: ReplySender) { unreachable!() }
    fn remove(&mut self, _: i64) { unreachable!() }
""" + begin + opening + "}\n"
Path("departure.rs").write_text("""use proto::{FrameType, Welcome};
struct Body;
struct Env;
struct Sent;
enum Error {
    Size(usize, u64),
    Serialize(String),
    Prior(usize),
    Protocol(String),
}
struct Connection {
    welcome: Welcome,
    env: Env,
    sent: Sent,
}
fn encode_frame(_: FrameType, _: u32, _: &[u8], _: &Env) -> Vec<u8> { unreachable!() }
fn encode_json_frame(_: FrameType, _: u32, _: &Body, _: &Env) -> Vec<u8> { unreachable!() }
impl Connection {
    fn serialize(&mut self, _: &Body) -> Result<Vec<u8>,String> { unreachable!() }
    fn ended(&mut self) -> Option<Error> { unreachable!() }
    fn send_frame(&mut self, _: Vec<u8>) -> Result<(),Error> { unreachable!() }
""" + send + json + "}\n" + budget + adapters)
