from hashlib import sha256
from pathlib import Path

park = Path("park.rs").read_text()
sys = Path("ghostty-sys.rs").read_text()
build = Path("ghostty-build.rs").read_bytes()
lib = Path("ghostty-lib.rs").read_bytes()
if sha256(build).hexdigest() != "82a8122936b7ee4a6e74ddd5a9e6456d37eece242b9fe84f0bef846c20d62ca2":
    raise SystemExit("Review LIB_VERSION, GHOSTTY_VT_VERSION and Zig version arguments in ghostty-vt-sys/build.rs")
if sha256(lib).hexdigest() != "32c4e82373053a6e576ea78944a8325612d5c693508b7272da9d23d26ce6a8e8":
    raise SystemExit("Review the ENGINE re-export in ghostty-vt/src/lib.rs against the recovery projection")


def split(text, marker):
    if text.count(marker) != 1:
        raise SystemExit(f"Review recovery: expected one {marker!r}")
    return text.split(marker)


def replace(text, old, new):
    return new.join(split(text, old))


before, rest = split(park, "pub fn load(sessions: &Path)")
loop, rest = split(rest, "fn load_session(session_dir: &Path)")
selection, rest = split(rest, "fn complete(dir: &Path)")
checks, rest = split(rest, "fn read_generation(")
metadata, after = split(rest, "fn read_session_json(")
imports, fields = split(before, "pub const VERSION")
version, fields = split(fields, "#[derive(")
derives, fields = split(fields, "pub struct ParkFile {")
version_engine, fields = split(fields, "    pub parked_at:")
omitted, fields = split(fields, "pub struct Loaded {")
loaded, fields = split(fields, "const FILES:")
files, writers = split(fields, "fn sync_dir(")
array = split(files, " = ")[1].strip().removesuffix(";")
outer, turn = split(loop, "        match load_session(&session_dir) {")
turn, done = split(turn, "\n    }\n    out")
collect, pick = split(selection, "    entries.sort_unstable();")
err1, err2 = metadata.split("return Err(io::Error::new(")[1:]
err1 = err1.split("));")[0]
err2 = err2.split("));")[0]
sys_context, engine = split(sys, "pub const ENGINE")

context = (imports, derives, omitted, writers, after, err1, err2, sys_context)
if sha256("\0".join(context).encode()).hexdigest() != "9c00e493c38205f7b3f9942518cbfad3985c94d32be66828ec18a3bf58c3a257":
    raise SystemExit("Review recovery callers, file fields, error reporting, ENGINE context and I/O before updating the digest")

turn = replace(turn, "let _ = fs::remove_dir_all(&session_dir);", "attempts.push(session_dir.clone());")
turn = replace(turn, 'tracing::warn!(path = %session_dir.display(), error = %err, "park directory skipped");',
               "let _ = err; *warned = true;")
pick = replace(pick, "let _ = fs::remove_dir_all(other);", "attempts.push(other.clone());")
for err in [err1, err2]:
    metadata = replace(metadata, "io::Error::new(" + err + ")", "invalid()")
metadata = replace(metadata, "session_dir.file_name().and_then(|n| n.to_str())",
                   "utf8(session_dir.file_name())")
checks, guard = split(checks, "if matches!(")
guard, more = split(guard, ") => return Ok(false)")
checks += "if absent(err.kind()) => return Ok(false)" + more
checks = replace(checks, "for name in FILES", "for name in files")
guard = replace(guard, "err.kind()", "kind")
use, checks = split(checks, "    use io::ErrorKind::{NotADirectory, NotFound};")
checks = use + checks

Path("startup.rs").write_text(
    """use std::{fs, io, path::{Path, PathBuf}};
pub struct Session { pub id: String }
mod ghostty_vt {
pub const ENGINE""" + engine + """}
fn read_session_json(_: &Path) -> io::Result<ParkFile> { unreachable!() }
fn invalid() -> io::Error { unreachable!() }
fn utf8(_: Option<&std::ffi::OsStr>) -> Option<&str> { unreachable!() }
fn string(n: &std::ffi::OsStr) -> Option<&str> { n.to_str() }
pub const VERSION""" + version + "pub struct ParkFile {" + version_engine + """    pub session: Session,
}
pub struct Loaded {""" + loaded + """
fn absent(kind: io::ErrorKind) -> bool {
    use io::ErrorKind::{NotADirectory, NotFound};
    matches!(""" + guard + """)
}
fn complete(dir: &Path) -> io::Result<bool> {
    complete_files(dir, """ + array + """)
}
fn complete_files(dir: &Path, files: [&str; 2])""" + checks + "fn read_generation(" + metadata +
    "fn collect(session_dir: &Path)" + replace(collect, "Option<Loaded>", "Vec<(Option<u64>, PathBuf)>") +
    """    entries.sort_unstable();
    Ok(entries)
}
fn load_session(session_dir: &Path, attempts: &mut Vec<PathBuf>) -> io::Result<Option<Loaded>> {
    pick(session_dir, collect(session_dir)?, attempts)
}
fn pick(session_dir: &Path, entries: Vec<(Option<u64>, PathBuf)>, attempts: &mut Vec<PathBuf>)
    -> io::Result<Option<Loaded>> {""" + pick + """
fn one(session_dir: PathBuf, out: &mut Vec<Loaded>, attempts: &mut Vec<PathBuf>, warned: &mut bool) {
        match load_session(&session_dir, attempts) {""" + turn + """
}
pub fn load(sessions: &Path, reports: &mut Vec<(Vec<PathBuf>, bool)>)""" + outer + """
        let mut attempts = Vec::new();
        let mut warned = false;
        one(session_dir, &mut out, &mut attempts, &mut warned);
        reports.push((attempts, warned));
    }
    out""" + done
)
