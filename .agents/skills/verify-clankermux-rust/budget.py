from hashlib import sha256
from pathlib import Path
import re

source = Path("server-connection.rs").read_text()
root = Path("proto/lib.rs").read_bytes()
if sha256(root).hexdigest() != "1a2077242c440018700c8683d31f9523107d3032edd9286b49eabc2690a2384d":
    raise SystemExit("Review the binary and JSON frame encoder re-exports in proto/src/lib.rs against the writer calls")
frame = Path("proto/frame.rs").read_text()
encoders = frame[frame.index("pub fn encode_json_frame<"):frame.index("pub fn parse_frame(")]
if sha256(encoders.encode()).hexdigest() != "4ddabd139c1e6cade8ec94ac8188c6859986f0821895a957efe2ffa15cc2943e":
    raise SystemExit("Review JSON delegation, reservation, serializer, frame length and header backfill")


def body(name):
    method, = re.findall(rf"^    (?:pub )?fn {name}\([^\n]+? \{{\n(.*?)^    }}\n", source, re.M | re.S)
    return method


def replace(text, old, new):
    if text.count(old) != 1:
        raise SystemExit("Review writer projection: " + old)
    return text.replace(old, new)


def delivery(name):
    call = body(name)
    if name == "fatal":
        call = replace(call, "self.writer\n            .send_last(self.writer.", "(true, self.")
    else:
        call = replace(call, "self.send(", "(false, ")
    if name != "reject":
        call = replace(call, "message.into()", "message")
    return replace(call, ");", ")")


error = body("error_frame")
initial, fallback = re.findall(r"encode_json_frame\(([^\n]+)\)", error)
error = replace(error, f"let frame = encode_json_frame({initial});", "let frame = self.error;")
error = replace(error, "return frame;", f"return ({replace(initial, '&error', 'error')});")
error = replace(error, f"encode_json_frame({fallback})", f"({replace(fallback, '&error', 'error')})")


def reply(name, encoder):
    call = body(name)
    operands, = re.findall(rf"let frame = {re.escape(encoder)}\((.*?)\);", call, re.S)
    args = replace(operands, "&proto::Reply", "proto::Reply")
    forward = "self.send_reply(id, frame)"
    if name == "reply_raw":
        if source.count("pub fn reply_raw(&self, id: i64, result: &serde_json::value::RawValue)") != 1:
            raise SystemExit("Review borrowed RawValue writer input")
        call = replace(call, 'cfg!(target_pointer_width = "64")', "wide")
        call = replace(call, "result.get().len()", "raw_len")
        args = replace(args, "            capacity,\n", "")
        forward = f"(capacity, {forward})"
    call = replace(call, f"{encoder}({operands})", f"(self.reply, ({args}))")
    return replace(call, "self.send_reply(id, frame);", forward)


send = body("send_reply")
send = replace(send, "frame.len()", "frame.0.len()")
send = replace(send, "self.reject(", "Err(self.reject(")
send = replace(send, "            );", "            ))")
send = replace(send, "self.send(frame);", "Ok(frame.1)")

with Path("gate.rs").open("a") as gate:
    gate.write(f"""
use proto::ErrorMessage;
type Problem = (ErrorCode, String);
type Fault = (FrameType, u32, ErrorMessage);
type Release = (bool, Fault);
type Response<T> = (FrameType, u32, proto::Reply<T>);
struct Writer<'a> {{ max_frame: usize, reply: &'a [u8], error: &'a [u8] }}

impl<'a> Writer<'a> {{
    fn error_frame(&self, channel: u32, id: Option<i64>, (code, message): Problem) -> Fault {{
{error}    }}
    fn reject(&self, id: i64, fail: Problem) -> Release {{
{delivery("reject")}    }}
    fn error(&self, channel: u32, code: ErrorCode, message: String) -> Release {{
{delivery("error")}    }}
    fn fatal(&self, code: ErrorCode, message: String) -> Release {{
{delivery("fatal")}    }}
    fn reply<T>(&self, id: i64, result: T) -> Result<Response<T>, Release> {{
{reply("reply", "encode_json_frame")}    }}
    fn reply_raw<'r, T>(&self, id: i64, result: &'r T, raw_len: usize, wide: bool)
        -> (usize, Result<Response<&'r T>, Release>) {{
{reply("reply_raw", "proto::encode_json_frame_with_capacity")}    }}
    fn send_reply<T>(&self, id: i64, frame: (&[u8], Response<T>)) -> Result<Response<T>, Release> {{
{send}    }}
}}
""")
