from pathlib import Path
import re


def get(source, pattern):
    matches = re.findall(pattern, source, re.S | re.M)
    if len(matches) != 1:
        raise SystemExit(f"Review pump projection: expected one {pattern}")
    return matches[0]


def replace(source, before, after):
    if source.count(before) != 1:
        raise SystemExit(f"Review pump projection: expected one {before!r}")
    return source.replace(before, after)


def selection(loop, expression, branch, projected):
    if loop.count(expression) != 1:
        raise SystemExit(f"Review {branch} select: stop priority, cancellation and selected result")
    return loop.replace(expression, projected)


def turn(source, name):
    loop = get(source, rf"^async fn {name}.*?^}}\n")
    head, _, body = loop.partition("    let reason = loop {\n")
    exit_call = "    end_routes(&routes, reason);\n"
    if body.count("    };\n" + exit_call) != 1:
        raise SystemExit(f"Review {name} exit: expected end_routes immediately after the terminal step")
    step, exit_body = body.split("    };\n" + exit_call)
    return head, step, exit_call + exit_body


source = Path("connection.rs").read_bytes().decode()
reader, read, finish_read = turn(source, "read_loop")
writer, write, finish = turn(source, "write_loop")
if reader != """async fn read_loop<R: AsyncRead + Unpin>(
    mut reader: R,
    mut decoder: FrameDecoder,
    max_frame: u64,
    routes: Arc<Mutex<Routes>>,
    outgoing: WeakSender<Vec<u8>>,
    mut stopped: watch::Receiver<Option<Error>>,
) {
    let mut buf = vec![0u8; 64 * 1024];
""" or writer != """async fn write_loop<W: AsyncWrite + Unpin>(
    mut writer: W,
    mut rx: Receiver<Vec<u8>>,
    routes: Arc<Mutex<Routes>>,
    mut stopped: watch::Receiver<Option<Error>>,
) {
""":
    raise SystemExit("Review reader and writer inputs, read buffer and loop entry")

read = replace(read, "stopped.borrow()", "stopped")
read = replace(read, "            return;", "            return Step::Stopped;")
read = replace(read, "route(&routes, &outgoing, Frame", "route(routes, Frame")
read = replace(read, "break reason;", "return Step::End(reason);")
read = replace(read, "continue;", "return Step::Next;")
read = replace(read, "break Error::Protocol(err.to_string())", "return Step::End(Error::Protocol(err))")
read = selection(read, """        let read = tokio::select! {
            biased;
            _ = stopped.changed() => return,
            read = reader.read(&mut buf) => read,
        };
""", "read_loop read", "        let Some(read) = selected else { return Step::Stopped; };\n")
read = replace(read, "break Error::Closed", "return Step::End(Error::Closed)")
read = replace(read, "break err.into()", "return Step::End(err.into())")

if not write.startswith("        let next = tokio::select!"):
    raise SystemExit("Review write_loop dequeue select: expected it first")
write = selection(write, """        let next = tokio::select! {
            biased;
            _ = stopped.changed() => return,
            next = rx.rx.recv() => next,
        };
""", "write_loop dequeue", "        let Some(next) = received else { return Step::Stopped; };\n")
write = replace(write, "break Error::Closed;", "return Step::End(Error::Closed);")
dequeued = write
write = selection(dequeued, """        let result = tokio::select! {
            biased;
            _ = stopped.changed() => return,
            result = async {
                writer.write_all(&bytes.value).await?;
                writer.flush().await
            } => result,
        };
""", "write_loop send", """        if !completed { return Step::Stopped; }
        let result = send(writer, bytes);
""")
send = get(dequeued, r"^                writer.write_all.*?^                writer.flush\(\).await\n").replace(".await", "")
write = replace(write, "break err.into();", "return Step::End(err.into());")

finish = replace(finish, "&routes", "writer")
finish = finish.replace("writer.shutdown().await", "writer.shutdown()")
finish_read = replace(finish_read, "&routes", "routes")
convert = get(source, r"^impl From<io::Error> for Error \{.*?^}\n")
convert = replace(convert.replace("io::Error", "usize"), "Arc::new(e)", "e")
frame = get(source, r"^pub struct Frame \{.*?^}\n")
code = """
use proto::Header;
struct Decoder;
struct WireError;
struct RoutingError;
enum Error { Protocol(WireError), Closed, Routed(RoutingError), Io(usize) }
""" + convert + frame + """
enum Step { Stopped, Next, End(Error) }
struct Calls<T>(Vec<T>);
struct Routes;
struct Writer;
struct Queued { value: Vec<u8> }
impl Decoder {
    fn next_frame(&mut self, _: u64) -> Result<Option<(Header,Vec<u8>)>,WireError> { unreachable!() }
    fn push(&mut self, _: &[u8]) { unreachable!() }
}
fn route(_: &mut Routes, _: Frame) -> Result<(),Error> { unreachable!() }
impl Writer {
    fn write_all(&mut self, _: &[u8]) -> Result<(),usize> { unreachable!() }
    fn flush(&mut self) -> Result<(),usize> { unreachable!() }
}
impl Calls<Error> {
    fn shutdown(&mut self) -> Result<(),usize> { unreachable!() }
}
fn end_routes(_: &mut Calls<Error>, _: Error) { unreachable!() }
fn receive(decoder: &mut Decoder, max_frame: u64, routes: &mut Routes,
           stopped: Option<usize>, selected: Option<Result<usize,usize>>, buf: &[u8]) -> Step {
""" + read + """    Step::Next
}
fn send(writer: &mut Writer, bytes: Queued) -> Result<(),usize> {
""" + send + """}
fn write(writer: &mut Writer, received: Option<Option<Queued>>, completed: bool) -> Step {
""" + write + """    Step::Next
}
fn finish_read(routes: &mut Calls<Error>, reason: Error) {
""" + finish_read + """fn finish_write(writer: &mut Calls<Error>, reason: Error) {
""" + finish
Path("pump.rs").write_text(code)
