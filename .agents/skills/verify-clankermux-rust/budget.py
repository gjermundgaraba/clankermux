from pathlib import Path
import re

source = Path("server-connection.rs").read_text()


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

reply = body("reply")
args, = re.findall(r"let frame = encode_json_frame\(([^\n]+)\);", reply)
reply = replace(reply, f"let frame = encode_json_frame({args});",
                f"let args = ({replace(args, '&proto::Reply', 'proto::Reply')});\n        let frame = self.reply;")
reply = replace(reply, "self.reject(", "Err(self.reject(")
reply = replace(reply, "            );", "            ))")
reply = replace(reply, "self.send(frame);", "Ok(args)")

with Path("gate.rs").open("a") as gate:
    gate.write(f"""
use proto::ErrorMessage;
type Problem = (ErrorCode, String);
type Fault = (FrameType, u32, ErrorMessage);
type Release = (bool, Fault);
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
    fn reply<T>(&self, id: i64, result: T) -> Result<(FrameType, u32, proto::Reply<T>), Release> {{
{reply}    }}
}}
""")
