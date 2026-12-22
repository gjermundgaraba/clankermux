from pathlib import Path
import re

connection = Path("connection.rs").read_bytes().decode()


def replace(source, before, after):
    start, end = source.split(before)
    return start + after + end


def extract(pattern):
    result, = re.findall(pattern, connection, re.M | re.S)
    return result


channel = extract(r"^enum Channel \{.*?^}\n")
channel = replace(channel, "Sender<Frame>", "Port")
channel = re.sub(r"\bChannel\b", "RouteState", channel)
turn = extract(r"^fn end_routes\(.*?^}\n")
turn = replace(turn, "routes: &Mutex<Routes>, reason: Error", "routes: &mut Locked, reason: Error, sent: &mut Log, encode: &Encode")
turn = replace(turn, "    let mut routes = routes.lock().unwrap();\n", "")
turn = replace(turn, "routes.ended.borrow()", "routes.ended")
turn = replace(turn, "routes.channels.drain()", "routes.channels.drain_all()")
turn = replace(turn, "tx.end(loss_frame(channel, message))", "tx.end(loss_frame(channel, message, encode), sent)")
turn = replace(turn, "routes.ended.send_replace(Some(reason))", "routes.ended = Some(reason)")
turn = re.sub(r"\bChannel\b", "RouteState", turn)
turn = re.sub(r"\bError\b", "Refusal", turn)
Path("terminate.rs").write_text(channel + """
enum Refusal { Prior(usize), Desync(String), Closed }
struct Port;
struct Frame;
struct Log;
struct Encode;
struct Locked {
    pending: Pending,
    channels: Channels<RouteState>,
    events: Option<usize>,
    ended: Option<Refusal>,
}
struct Channels<T>(std::marker::PhantomData<T>);
struct Pending;
impl<T> Channels<T> {
    fn drain_all(&mut self) -> Vec<(u32,T)> { unreachable!() }
}
impl Pending {
    fn clear(&mut self) { unreachable!() }
}
impl Port {
    fn end(self, _: Frame, _: &mut Log) { unreachable!() }
}
fn loss_frame(_: u32, _: &str, _: &Encode) -> Frame { unreachable!() }
""" + turn)
