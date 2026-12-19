from hashlib import sha256
from pathlib import Path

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
params = at(b"        let (result, replay) = match ")
paired = at(b"            (Some(after), Some(incarnation)) => {")
missing = at(b"            }\n            _ => {\n                let message = \"after and incarnation")
increment = at(b"        state.seq ")
encode = at(b"        let bytes = encode_json_frame(FrameType::Event,")
retain = at(b"        state.retained_bytes ")
batch = at(b"    pub fn emit_all(")
points = [cap, page, state, sessions, seq, terminal, cursor, registry, bounds, params,
          paired, missing, increment, encode, retain, batch]
if points != sorted(set(points)):
    raise SystemExit("Review the order of registry.rs fields and event handling")
decision = source.index(b"\n", paired) + 1
context = (source[:cap] + source[page:state] + source[sessions:seq] + source[terminal:cursor]
           + source[registry:bounds] + source[params:decision] + source[missing:increment]
           + source[encode:retain] + source[batch:])
if sha256(context).hexdigest() != "fcb906792021b9a32f2ae7d79eff858550c95a121fcf0f42eea0b3a90d2ef9a6":
    raise SystemExit("Review registry.rs around event retention and replay before updating the digest")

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
    + b"""fn init() -> State { State::default() }

impl Registry {
    fn emit(&self, state: &mut State, bytes: Vec<u8>) {
"""
    + source[increment:encode]
    + source[retain:batch]
    + b"""    fn subscribe(&self, state: &State, first: bool, after: u64, incarnation: String)
            -> (Result<Subscribed, (ErrorCode, String)>, Option<u64>) {
"""
    + source[bounds:params]
    + source[decision:missing]
    + b"""    }
}
"""
)
