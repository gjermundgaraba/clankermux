from hashlib import sha256
from pathlib import Path
import re

source = Path("registry.rs").read_bytes()


def at(prefix: bytes) -> int:
    key = b"\n" + prefix
    if source.count(key) != 1:
        raise SystemExit(f"Expected one registry.rs line starting with {prefix!r}")
    return source.index(key) + 1


cap = at(b"const RETAINED_FRAMES:")
page = at(b"const PAGE_MARGIN:")
state = at(b"#[derive(Default)]\nstruct State {")
sessions = at(b"    sessions: BTreeMap<")
seq = at(b"    seq: u64,")
terminal = at(b"    fn terminal(&self, id:")
cursor = at(b"    fn cursor(")
registry = at(b"impl Registry {\n    pub fn new(")
bounds = at(b"        let (oldest, latest) = state.cursor();")
page_read = at(b"                let page = self.page_of(&mut state, None);")
response = at(b"        match result {")
loop = at(b"            for (_, bytes) in state.retained.iter().filter(")
register = at(b"        state.subscribers.push(")
page_of = at(b"    fn page_of(")
increment = at(b"        state.seq ")
encode = at(b"        let bytes = encode_json_frame(FrameType::Event,")
retain = at(b"        state.retained_bytes ")
batch = at(b"    pub fn emit_all(")
points = [cap, page, state, sessions, seq, terminal, cursor, registry, bounds, page_read,
          response, loop, register, page_of, increment, encode, retain, batch]
if points != sorted(set(points)):
    raise SystemExit("Review the order of registry.rs fields and event handling")
if source[page_of:source.index(b"\n    pub fn emit(", page_of)].count(b"state") != 2:
    raise SystemExit("Review page_of: a page may update terminal slots, not the journal")
after_page = source.index(b"\n", page_read) + 1
end_loop = register - len(b"        }\n")

control = Path("control.rs").read_bytes()
dispatch = control[control.index(b"\npub fn dispatch("):control.index(b"\nfn cancel(")]
call, = re.findall(rb"^            \*subscribed \|?= registry\.subscribe\(writer, id, p, !\*subscribed\);$", dispatch, re.M)
context = (source[:cap] + source[page:state] + source[sessions:seq] + source[terminal:cursor]
           + source[registry:increment]
           + source[encode:retain] + source[batch:] + dispatch.replace(call, b"", 1))
if sha256(context).hexdigest() != "ef75ed0454d1efbb9362ed5f342428aaf91cbdc6678ce0db1f7f41a80ffbdd12":
    raise SystemExit("Review registry.rs and control.rs, including selection, writer clones and replay returns")

selection, count = re.subn(rb'("[^"\n]*")\.into\(\)', rb'literal(\1)', source[after_page:response])
if count != 2:
    raise SystemExit("Review subscription diagnostic literals")

Path("journal.rs").write_bytes(
    b"""use std::collections::VecDeque;
use proto::{Subscribed, ErrorCode, Limits};
struct Config { limits: Limits }
struct Registry { config: Config, incarnation: String }
"""
    + source[cap:page]
    + source[state:sessions]
    + source[seq:terminal]
    + source[cursor:registry]
    + b"""fn literal(_s: &str) -> String { unreachable!() }
fn ahead(_after: u64, _latest: u64) -> String { unreachable!() }
fn init() -> State { State::default() }

impl Registry {
    fn emit(&self, state: &mut State, bytes: Vec<u8>) {
"""
    + source[increment:encode]
    + source[retain:batch]
    + b"""    fn select(&self, state: &State, first: bool, params: proto::SubscribeParams, page: proto::Page)
            -> (Result<Subscribed, (ErrorCode, String)>, Option<u64>, bool) {
"""
    + source[bounds:page_read] + selection.replace(
        b'format!("after {after} is above the latest event, {latest}")', b"ahead(after, latest)", 1)
    + b"""        (result, replay, first)
    }

    fn subscribe(&self, writer: &mut Writer, id: i64, params: proto::SubscribeParams, first: bool,
                 state: &State, page: proto::Page, subscribers: &mut Vec<Writer>) -> bool {
        let (result, replay, first) = self.select(state, first, params, page);
"""
    + source[response:loop]
    + b"""            if !replay_events(state, after, writer) {
                return false;
            }
"""
    + source[end_loop:register]
    + source[register:page_of].replace(b"state.subscribers", b"subscribers", 1)
    + b"""}

fn replay_events(state: &State, after: u64, writer: &mut Writer) -> bool {
"""
    + source[loop:end_loop]
    + b"""    true
}

enum Call {
    Reply(i64, Subscribed),
    Reject(i64, ErrorCode, String),
    Send(Vec<u8>),
}
struct Writer { id: u64, trace: VecDeque<Call>, remaining: VecDeque<()> }
impl Clone for Writer {
    fn clone(&self) -> Writer { unreachable!() }
}
impl Writer {
    fn reply(&mut self, _id: i64, _result: Subscribed) { unreachable!() }
    fn reject(&mut self, _id: i64, _fail: (ErrorCode, String)) { unreachable!() }
    fn send(&mut self, _bytes: Vec<u8>) -> bool { unreachable!() }
}

fn request(registry: &Registry, writer: &mut Writer, id: i64, p: proto::SubscribeParams,
           subscribed: &mut bool, state: &State, page: proto::Page, subscribers: &mut Vec<Writer>) {
"""
    + call.removesuffix(b");") + b", state, page, subscribers);\n}\n"
)
