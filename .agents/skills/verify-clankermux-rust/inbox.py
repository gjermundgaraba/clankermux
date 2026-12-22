from hashlib import sha256
from pathlib import Path
import re

queue = Path("queue.rs").read_bytes().decode()
connection = Path("connection.rs").read_bytes().decode()


def get(source, pattern):
    match, = re.findall(pattern, source, re.M | re.S)
    return match


def replace(source, before, after):
    start, end = source.split(before)
    return start + after + end


frame = get(connection, r"^pub struct Frame \{.*?^}\n")
budget = get(connection, r"^const ATTACHMENT_QUEUE_BYTES: .*?;\n")
types = get(queue, r"\A.*?(?=^pub struct Receiver)")
channel = get(queue, r"^pub\(crate\) fn channel<T>\(.*?^}\n")
if sha256(channel.encode()).hexdigest() != "2b4532ce7eea5341899232a76854a3fd2f22ac76e209c84dd0362f92bdcb29bb":
    raise SystemExit("Review queue::channel and the available permits supplied to Sender::send")
send = get(queue, r"^impl<T> Sender<T> \{.*?(?=^    pub fn downgrade)")
weak = get(queue, r"^impl<T> WeakSender<T> \{.*?^}\n")
rest = queue
context = []
for part in (types, channel, send, weak):
    before, rest = rest.split(part, 1)
    context.append(before)
digest = sha256("\0".join([*context, rest]).encode()).hexdigest()
if digest != "3fb783e3e51ba616b4b10be287725b74adbe11cdb5bf3a6798427d02af9992a6":
    raise SystemExit("Review queue.rs downgrade/upgrade identity, permit release on recv and drop, "
                     "and semaphore closure " + digest)
if send.count(".send(") != 2 or send.count(".try_acquire_many_owned(") != 1:
    raise SystemExit("Review Sender::send and Sender::end observations")
send = replace(send, "bytes: usize)", "bytes: usize, width: usize, posted: &mut Posts<T>)")
send = replace(send, "size_of::<Queued<T>>()", "width")
send = replace(send, "fn end(self, value: T)", "fn end(self, value: T, posted: &mut Posts<T>)")
send = replace(send, "self.tx\n            .send(Queued {", "post(&self.tx, posted, Queued {")
send = replace(send, "self.tx.send(Queued {", "post(&self.tx, posted, Queued {")

weak = replace(weak, "bytes: usize)", "bytes: usize, width: usize, posted: &mut Posts<T>)")
weak = replace(weak, ".send(value, bytes)", ".send(value, bytes, width, posted)")

Path("inbox.rs").write_text(
    "use proto::Header;\n" + frame + budget + types + """
pub struct Posts<T>(std::marker::PhantomData<T>);
fn post<T>(tx: &mpsc::UnboundedSender<Queued<T>>, _: &mut Posts<T>, value: Queued<T>)
    -> Result<(), mpsc::error::SendError<Queued<T>>> {
    tx.send(value)
}
pub fn width() -> usize { const { size_of::<Queued<Frame>>() } }
pub fn wire_width() -> usize { const { size_of::<Queued<Vec<u8>>>() } }
pub fn event_width() -> usize { const { size_of::<Queued<proto::Numbered>>() } }
pub fn bound() -> usize { ATTACHMENT_QUEUE_BYTES }
""" + send + "}\n" + weak
)

outbound = get(connection, r"^const OUTGOING_QUEUE_BYTES: .*?;\n")
send_frame = get(connection, r"^    fn send_frame\(.*?^    }\n")
send_frame = re.sub(r"\bError\b", "EgressError", send_frame)
send_frame = replace(send_frame, "frame: Vec<u8>)", "frame: Vec<u8>, cost: usize, log: &mut Trace)")
if send_frame.count("self.ended()") != 3:
    raise SystemExit("Review connection status observations")
send_frame = send_frame.replace("self.ended()", "self.ended(log)")
send_frame = replace(send_frame,"self.tx.send(frame, len)", "self.tx.send(frame, len, cost, &mut log.posts)")
send_frame = replace(send_frame,"&self.routes,", "&self.routes, log,")
with Path("inbox.rs").open("a") as source:
    source.write(outbound + """pub fn outgoing() -> usize { OUTGOING_QUEUE_BYTES }
enum EgressError { Prior(usize), Desync(String), Closed }
enum Visit { Check(usize), End(usize, EgressError) }
struct Visits<T>(std::marker::PhantomData<T>);
struct Trace {
    calls: Visits<Visit>,
    posts: Posts<Vec<u8>>,
}
struct Connection {
    tx: Sender<Vec<u8>>,
    routes: usize,
    first: Option<EgressError>,
    later: Option<EgressError>,
}
fn end_routes(_: &usize, _: &mut Trace, _: EgressError) { unreachable!() }
impl Connection {
    fn ended(&self, _: &mut Trace) -> Option<EgressError> { unreachable!() }
""" + send_frame + "}\n")
