from hashlib import sha256
from pathlib import Path
import re


def get(source, pattern):
    matches = re.findall(pattern, source, re.S | re.M)
    if len(matches) != 1:
        raise SystemExit(f"Review greeting projection: expected one {pattern}")
    return matches[0]


def replace(source, before, after):
    if source.count(before) != 1:
        raise SystemExit(f"Review greeting projection: expected one {before!r}")
    return source.replace(before, after)


source = Path("connection.rs").read_bytes().decode()
hello = get(source, r"^pub fn hello\(.*?^}\n")
hello = replace(hello, "name: &str,", "name: &str, version: &str,")
hello = replace(hello, 'env!("CARGO_PKG_VERSION")', "version")
hello = replace(hello, "engine.map(str::to_string)", "engine.map(|value| str::to_string(value))")
handshake = get(source, r"^    pub async fn handshake<.*?^    }\n")
start = get(handshake, r"^        writer\n.*?writer.flush\(\).await\?;\n")
init = get(handshake, r"^        let mut decoder = FrameDecoder::default\(\);\n        let mut buf = vec!\[0u8; [^\n]+\];\n        let welcome = loop \{\n")
poll = get(handshake, r"^            if let Some\(\(header, payload\)\) = decoder.*?^            }\n")
read = get(handshake, r"^            match reader.read\(&mut buf\).await\? \{.*?^            }\n")
body = start + init + poll + read
if handshake.count(body) != 1:
    raise SystemExit("Review greeting: expected contiguous write, initialization, poll and read")
context = handshake.replace(body, "") + get(source, r"^    pub fn json<.*?^    }\n")
if sha256(context.encode()).hexdigest() != "98beb8765ab21561195a9a65a7ecde2257369a42d06e7e81b841454eb4eb81a8":
    raise SystemExit("Review handshake split, task handoff, negotiated limits and Frame::json before updating the digest")

start = start.replace(".await?", "?")
start = replace(start, "&encode_json_frame(", "&encode_json_frame(encoder, ")
frame = get(source, r"^pub struct Frame \{.*?^}\n")
convert = get(source, r"^impl From<ErrorMessage> for Error \{.*?^}\n")
io = get(source, r"^impl From<io::Error> for Error \{.*?^}\n")
io = replace(io.replace("io::Error", "usize"), "Arc::new(e)", "e")
poll = replace(poll, "Error::Protocol(e.to_string())", "Error::Wire(e)")
poll = replace(poll, "break frame.json::<Welcome>()?,", "return Ok(Some(frame.welcome(parser)?)),")
poll = replace(poll, "frame.json::<ErrorMessage>()?", "frame.error(parser)?")
poll = replace(poll, 'Error::Protocol(format!("{other:?} before WELCOME"))', "Error::Unexpected(other)")
code = """
use proto::{Hello, ClientPeer, Welcome, ErrorMessage, FrameType, Header, Limits};
struct Decoder;
struct WireError;
struct Parser;
enum Error { Io(usize), Payload(FrameType,usize), Unexpected(FrameType), Wire(WireError), Server(ErrorMessage), Closed }
""" + convert + io + frame + """
impl Frame {
    fn welcome(&self, _: &Parser) -> Result<Welcome,Error> { unreachable!() }
    fn error(&self, _: &Parser) -> Result<ErrorMessage,Error> { unreachable!() }
}
impl Decoder {
    fn next_frame(&mut self, _: u64) -> Result<Option<(Header, Vec<u8>)>, WireError> { unreachable!() }
}
fn poll(decoder: &mut Decoder, parser: &Parser) -> Result<Option<Welcome>,Error> {
""" + poll + """    Ok(None)
}
struct Writer;
struct Encoder;
fn encode_json_frame(_: &Encoder, _: FrameType, _: u32, _: &Hello) -> Vec<u8> { unreachable!() }
impl Writer {
    fn write_all(&mut self, _: &[u8]) -> Result<(),usize> { unreachable!() }
    fn flush(&mut self) -> Result<(),usize> { unreachable!() }
}
fn start(writer: &mut Writer, encoder: &Encoder, hello: Hello) -> Result<(),Error> {
""" + start + """    Ok(())
}
""" + hello
read = replace(read, "reader.read(&mut buf).await?", "read?")
size = get(init, r"vec!\[0u8; ([^\n]+)\];")
code += "fn capacity() -> usize { " + size + " }\n"
code += """
impl Decoder {
    fn push(&mut self, _: &[u8]) { unreachable!() }
}
fn refill(decoder: &mut Decoder, buf: &[u8], read: Result<usize,usize>) -> Result<(),Error> {
""" + read + """    Ok(())
}
"""
Path("greeting.rs").write_text(code)
