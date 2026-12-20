from pathlib import Path
import re

conn = Path("connection.rs").read_text()
attach = Path("attachment.rs").read_text()


def get(source, pattern):
    match, = re.findall(pattern, source, re.M | re.S)
    return match


def swap(source, before, after):
    start, end = source.split(before)
    return start + after + end


route = get(conn, r"^fn route\(.*?^}\n")
channel = get(route, r"^    let channel = .*?;\n")
dispatch = get(route, r"^    if channel != 0 \{.*?^    }\n")
dispatch = swap(dispatch, "tx.send(frame, bytes)", "tx.send(frame, bytes, trace)")
dispatch = swap(dispatch, "tx.end(overflow_frame(&rejected))",
                "tx.end(trace, overflow_frame(&rejected, decode, loss_bytes, writer))")
frame = get(conn, r"^pub struct Frame \{.*?^}\n")
new = get(conn, r"^    pub fn new\(frame_type:.*?^    }\n")
keep = get(attach, r"^pub\(crate\) fn keeps_attachment\(.*?^}\n")
loss = get(conn, r"^fn loss_frame\(.*?^}\n")
loss = swap(loss, "message: &str)", "message: &str, loss_bytes: &Loss)")
loss = swap(loss, "    })\n", "    }, loss_bytes)\n")
strict = get(conn, r"^fn detached\(.*?^}\n")
ending = get(strict, r"^    struct Ending \{.*?^    }\n")
ending = swap(ending, '        #[serde(default, deserialize_with = "message")]\n', "")
strict = get(strict, r"^    std::str::from_utf8.*?^}\n")
strict = swap(strict, "proto::decode_object(payload)", "decode_object(payload, decode)")
overflow = get(conn, r"^fn overflow_frame\(.*?^}\n")
start = "    let mut payload = loss.payload;\n"
branch, write = overflow.split(start)
branch = swap(branch, "frame: &Frame)", "frame: &Frame, decode: &Decode, loss_bytes: &Loss, writer: &mut Oracle)")
branch = swap(branch, 'required");', 'required", loss_bytes);')
branch = swap(branch, "Some(mut closed) = detached(&frame.payload)",
              "Some(closed) = detached(&frame.payload, decode)")
if write.count("payload.as_mut_slice()") != 2 or write.count("&mut remaining, &closed)") != 2:
    raise SystemExit("Review the writer borrows")
write = write.replace("payload.as_mut_slice()", "Window::new(payload.as_mut_slice())")
write = write.replace("&mut remaining, &closed)", "&mut remaining, &closed, &mut payload, writer)")
Path("delivery.rs").write_text(
    """use proto::{FrameType, Header, ErrorMessage, Closed};
"""
    + frame + "impl Frame {\n" + new + """
    pub fn json<T>(&self) -> Result<T, Error> { unreachable!() }
}
pub mod attachment {
""" + keep + "}\n" + Path(__file__).with_name("observe_route.rs").read_text() + "\n"
    + ending + "fn detached(payload: &[u8], decode: &Decode) -> Option<Closed> {\n" + strict
    + loss + branch + """
    rewrite(loss, channel, closed, writer)
}

fn rewrite(loss: Frame, channel: u32, mut closed: Closed, writer: &mut Oracle) -> Frame {
""" + start + write + """
pub fn route(routes: &mut Routes, outgoing: &mut Outgoing, frame: Frame, trace: &mut Trace,
             decode: &Decode, loss_bytes: &Loss, writer: &mut Oracle) -> Result<(), Error> {
""" + channel + dispatch + """
    Ok(())
}
"""
)
