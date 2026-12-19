from hashlib import sha256
from pathlib import Path
import re

connection = Path("server-connection.rs").read_text()
attach = Path("attach.rs").read_text()
control = Path("control.rs").read_text()
client = Path("attachment.rs").read_text()
session = Path("session.rs").read_text()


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
    *omitted(connection, access, writable, request, request_id, rejection, permits, lookup,
             scope, channel, refusal, force, write),
    *omitted(attach, handle, state, observe, upgrade),
    sender,
    *omitted(client, keep),
]
digest = sha256("\0".join(context).encode()).hexdigest()
if digest != "9e88afad9c58ba88024baf0698c00779a818970a202fa4442177a6755818af76":
    raise SystemExit("Review caller order, handle writers, request and OPEN projections: " + digest)

Path("gate.rs").write_text(
    """use std::sync::{Arc, Weak, Mutex, atomic::{AtomicBool, Ordering}};
use std::collections::HashMap;
use proto::{ErrorCode, Open};
"""
    + one(connection, r"^use proto::catalog::[^\n]+\n")
    + one(session, r"^pub type Shared = [^\n]+\n")
    + "pub struct Session {\n" + one(session, r"^    pub id: String,\n") + "}\n"
    + access + writable + handle.replace(sender, "") + state
    + "impl Handle {\n" + observe + upgrade + "}\n"
    + one(connection, r"^struct Connection \{\n    access: Access,\n")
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
    + keep
)
