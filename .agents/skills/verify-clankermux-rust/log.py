from hashlib import sha256
from pathlib import Path

log = Path("log.rs").read_bytes().decode()
runner = Path("runner.rs").read_bytes().decode()
registry = Path("registry.rs").read_bytes().decode()


def section(source, start, stop):
    _, body = source.split(start)
    return start + body[:body.index(stop)]


fields = section(log, "#[derive(Clone, Serialize, Deserialize)]\npub struct Completion {", "pub fn create(")
progress = log[log.index("pub fn progress("):]
guard = section(runner, "        let max = p.max_bytes", "        let dir = self")
completed = section(log, "pub fn completed(", "pub fn progress(")
before = section(runner, "        let max = p.max_bytes", "        let live = match self")
after = section(runner, "        let completion = if let Some(mut done) = live {", "\n    }\n}")
wait = section(after, "            if let Some(ms)", "            let closed = done")
call = "log::progress(dir, &p.session,"
if after.count(call) != 1 or progress.count('open(&dir.join(format!("{id}.log")))') != 1:
    raise SystemExit("Review the call from follow to progress")
outside = runner.replace(before, "").replace(after, "")
blocking = section(Path("session.rs").read_text(), "pub fn blocking<T>", "\n}")
context = (log[:log.index(completed)], outside, wait, blocking,
           section(registry, "pub type Fail =", "\n"),
           section(registry, "pub fn internal(", "\n}"))
if sha256("\0".join(context).encode()).hexdigest() != "06e962e1353d5d452b96721d459eaad8e4316da8dafb69e5560a742f1823669f":
    raise SystemExit("Review the completion type, log access, internal error and follow caller")

projection = fields.replace(", Serialize, Deserialize", "")
completion = "\n".join(line for line in projection.splitlines() if not line.strip().startswith("#[serde("))
Path("follow.rs").write_text(
    """use std::fs::File;
use std::os::unix::fs::FileExt;
use std::path::Path;
use proto::{ErrorCode, Exit, Progress, FollowParams};
type Fail = (ErrorCode, String);
fn blocking<T>(f: impl FnOnce() -> T) -> T { f() }

fn open(_path: &Path) -> std::io::Result<File> { unreachable!() }
fn internal(_err: std::io::Error) -> Fail { unreachable!() }
mod base64 {
    pub mod engine {
        pub mod general_purpose {
            pub struct Engine;
            pub const STANDARD: Engine = Engine;
            impl Engine {
                pub fn encode(&self, _bytes: Vec<u8>) -> String { unreachable!() }
            }
        }
    }
}

"""
    + completion + "\n" + progress
    + """pub fn guard(p: FollowParams) -> Result<u64, Fail> {
"""
    + guard + """        Ok(max)
}
"""
)

read = Path("server-read.rs").read_bytes().decode()
record = section(read, "fn past_end()", "pub fn tail(")
margin = section(read, "pub const REPLY_MARGIN:", "\n")
log_path = 'format!("{id}.log")'
filter_call = "let ran = filter.run("
if completed.count(log_path) != 1 or record.count(filter_call) != 1:
    raise SystemExit("Review completed log path and record filter arguments")

with Path("follow.rs").open("a") as target:
    target.write("""
mod log {
    use crate::{Completion, ErrorCode, Fail, File, open};
    pub enum Marker { Missing, Invalid, Found(Completion) }
    pub struct Path {
        pub session: String,
        pub marker: Marker,
        pub file: std::path::PathBuf,
    }
    impl Path {
        fn join(&self, _id: &str) -> std::path::PathBuf { unreachable!() }
    }
    pub fn completion(_dir: &Path, _id: &str) -> Result<Completion, Fail> { unreachable!() }
    pub fn internal<T>(_err: T) -> Fail { unreachable!() }
"""
        + completed.replace(log_path, "id") + """
}
pub mod read {
    use crate::{ErrorCode, Fail, log::internal};
    use ::proto::TAIL_MAX_BYTES;
    use std::os::unix::fs::FileExt;

    pub struct Registry { pub config: Config }
    pub struct Config { pub log_dir: Option<Box<crate::log::Path>>, pub limits: Limits }
    pub struct Limits { pub max_frame: u64 }
    use crate::blocking;

    mod proto {
        pub use ::proto::{cap, RecordParams};
        pub struct Recorded { pub exit: ::proto::Exit, pub offset: u64, pub tail: Tail }
        pub struct Tail {
            pub text: super::Input,
            pub start_offset: u64,
            pub next_offset: u64,
            pub complete: bool,
            pub truncated: bool,
        }
    }
    pub struct Input {
        pub previous: Option<u8>, pub cut: bool, pub data: Vec<u8>,
        pub max: usize, pub budget: usize, pub complete: bool,
    }
    struct Filter { out: Input }
    pub struct Ran { pub consumed: usize }
    impl Filter {
        fn new(_previous: Option<u8>, _cut: bool) -> Self { unreachable!() }
        fn run(&mut self, _ran: Ran, _data: [&[u8]; 1], _max: usize, _budget: usize,
            _complete: bool) -> Ran { unreachable!() }
    }
"""
        + margin + "\n" + record.replace("p: &proto::RecordParams)", "p: &proto::RecordParams, ran: Ran)")
        .replace(filter_call, filter_call + "ran, ") + """
}
mod follow {
    use crate::{Completion, ErrorCode, Fail, FollowParams, Progress, blocking, log, log::internal, read::Registry};
    pub struct Done {
        pub changed: Result<bool, ()>,
        pub value: Option<Completion>,
    }
    impl Done {
        fn has_changed(&self) -> Result<bool, ()> { unreachable!() }
        fn borrow(&self) -> &Option<Completion> { unreachable!() }
    }
    impl Registry {
        pub fn follow(&self, p: FollowParams, live: Option<Done>) -> Result<Progress, Fail> {
"""
        + before + after.replace(wait, "").replace("Some(mut done)", "Some(done)")
        .replace(call, "crate::progress(&dir.file, &p.session,") + """
        }
    }
}
"""
    )
