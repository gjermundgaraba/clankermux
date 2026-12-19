from hashlib import sha256
from pathlib import Path

log = Path("log.rs").read_bytes().decode()
runner = Path("runner.rs").read_bytes().decode()
registry = Path("registry.rs").read_bytes().decode()


def section(source, start, stop):
    _, body = source.split(start)
    return start + body[:body.index(stop)]


fields = section(log, "pub struct Completion {", "pub fn create(")
progress = log[log.index("pub fn progress("):]
guard = section(runner, "        let max = p.max_bytes", "        let dir = self")
context = (log[:log.index(progress)], runner.replace(guard, ""),
           section(registry, "pub type Fail =", "\n"),
           section(registry, "pub fn internal(", "\n}"))
if sha256("\0".join(context).encode()).hexdigest() != "5eddf725cb4b88f74f450122f9f8771c6e24a85ee0ac42f0f5c224901b2b4ae8":
    raise SystemExit("Review the completion type, log access, internal error and follow caller")

completion = "\n".join(line for line in fields.splitlines() if not line.strip().startswith("#[serde("))
Path("follow.rs").write_text(
    """use std::fs::File;
use std::os::unix::fs::FileExt;
use std::path::Path;
use proto::{ErrorCode, Exit, Progress, FollowParams};
type Fail = (ErrorCode, String);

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
