from hashlib import sha256
from pathlib import Path

read = Path("server-read.rs").read_text()
session = Path("session.rs").read_text()
registry = Path("registry.rs").read_text()


def span(source, start, end):
    _, first, rest = source.partition(start)
    middle, last, _ = rest.partition(end)
    if not first or not last:
        raise SystemExit(f"Review the read driver boundary: {start} to {end}")
    return first + middle


context = (
    span(read, "use ", "pub const REPLY_MARGIN")
    + span(read, "fn json_len(", "struct Text")
    + span(read, "fn newest_lines(", "#[derive(PartialEq, Eq)]\npub(crate) struct ReadKey")
    + span(registry, "    pub fn get(&self, id: &str)", "    pub fn reply_page(")
    + span(registry, "pub fn internal(", "#[cfg(test)]")
    + span(session, "pub fn blocking<", "\n}\n")
    + span(session, "pub struct Live {", "    pub fn status(&self)")
)
if sha256(context.encode()).hexdigest() != "cd4229c3843364a6263379868918529b7bd0d8c47dd16726ee03a06ca85149d6":
    raise SystemExit("Review Registry::get, Session, blocking and terminal callback projections")

driver = span(read, "pub fn read(", "fn past_end(").rstrip() + "\n"
params = "    p: ReadParams,\n"
serialize = "serde_json::value::to_raw_value(&read)"
if driver.count(params) != 1 or driver.count(serialize) != 1:
    raise SystemExit("Review read parameters and encoding")
driver = driver.replace(params, params + """    last_command_bytes: impl Fn(&Session)->Result<(Vec<u8>,bool),Fail>,
    from_terminal: impl Fn(&Term,Rows,ReadFormat,usize)->Result<Text,Fail>,
    replay: impl Fn(&[u8],Size,ReadFormat,usize,usize)->Result<Text,Fail>,
    encode: impl Fn(&proto::Read)->Result<Box<serde_json::value::RawValue>,String>,
""").replace(serialize, "encode(&read)")
observer = """use std::{sync::{Arc,Mutex},path::PathBuf,os::unix::fs::MetadataExt};
use proto::{ReadParams,ReadFormat,ReadScope,ErrorCode,Status,Size,StreamCursor,Limits};
type Fail=(ErrorCode,String);

struct Recent<K,V>{ pub key: std::marker::PhantomData<K>, pub owner: std::marker::PhantomData<V> }
impl<K: Eq,V> Recent<K,V>{
 fn get(&self,_k:&K,_rev:u64)->Option<Arc<V>>{unreachable!()}
 fn insert(&self,_k:K,_r:u64,_v:V,_n:usize)->Arc<V>{unreachable!()}
}
mod serde_json { pub mod value { pub struct RawValue { pub raw: String }
 impl RawValue { pub fn get(&self)->&str { &self.raw } }
}}
struct Config{limits: Limits}
pub struct Registry{
 config:Config, reads: Recent<ReadKey,Box<serde_json::value::RawValue>>,
 id: String, observed: Option<Shared>,
}
impl Registry{fn get(&self,_s:&str)->Result<Shared,Fail>{unreachable!()}}
struct Term{ token:u64, columns:u16, lines:u16, pos:CursorPosition }
#[derive(Clone,Copy)]
struct CursorPosition{col:u16,row:u16}
impl Term {
 fn cols(&self)->u16{self.columns}
 fn rows(&self)->u16{self.lines}
 fn cursor(&self)->CursorPosition{self.pos}
}
struct Stream{bytes:u64, sequence:u64}
impl Stream{
 fn offset(&self)->u64{self.bytes}
 fn latest_seq(&self)->u64{self.sequence}
}
struct Live{term:Term,stream:Stream}
struct Parked{snapshot_path:PathBuf,cols:u16,rows:u16,offset:u64,marker:u64}
enum Body{Live(Box<Live>),Parked(Parked)}
struct Session{body:Body,exited_at:Option<String>,revision:u64}
type Shared=Arc<Mutex<Session>>;
impl Session{
"""
for start, end in [
    ("status", "running"),
    ("live", "live_mut"),
    ("cursor", "to_proto"),
    ("size", "record_viewport"),
]:
    observer += span(session, f"    pub fn {start}(&self)", f"    pub fn {end}(").rstrip() + "\n"
observer += """
}
fn blocking<T>(work: impl FnOnce()->T)->T{work()}
mod snapshot{
 use super::Term;
 pub fn decode_screen(_:std::fs::File)->Result<Term,String>{unreachable!()}
 pub fn decode(_:std::fs::File)->Result<Term,String>{unreachable!()}
}
"""
observer += span(registry, "pub fn internal(", "#[cfg(test)]").rstrip() + "\n"
observer += span(read, "pub const REPLY_MARGIN", "fn json_len(").rstrip() + "\n"
observer += span(read, "struct Text {", "fn newest_lines(")
observer += span(read, "#[derive(PartialEq, Eq)]\npub(crate) struct ReadKey", "pub fn read(")
Path("observe.rs").write_text(observer + driver.removeprefix("pub "))
