from hashlib import sha256
from pathlib import Path

session = Path("session.rs").read_text()
lib = Path("server-lib.rs").read_text()
registry = Path("registry.rs").read_text()
park = Path("park.rs").read_text()


def section(source, start, stop="\n}"):
    _, body = source.split(start)
    return start + body[:body.index(stop)]


version = section(park, "pub const VERSION:", "\n")
fields_file = section(park, "pub struct ParkFile {") + "\n}"
capture = section(session, "    pub fn park_file(", "\n    }")
callback = section(registry, "let taken = snapshot_with_retry(self, session, SNAPSHOT_RETRY, |s, bytes| {", "\n        })")
callback = callback.split("|s, bytes| {")[1]
returns = section(Path("snapshot_capture.rs").read_text(), "fn cache_hit(", "fn normalized(")
root = section(lib, "pub fn state_dir()")
sessions = section(registry, "    fn sessions_dir(", "\n    }")
lock = section(registry, "        std::fs::DirBuilder::new()", "        let registry =")
unlock = section(registry, "        let _ = rustix::fs::flock(", "\n    }")
names = section(park, "const SESSION_JSON:", "const FILES:")
write = section(park, "fn sync_dir(", "pub fn load(")
rewrite = section(park, "    let dir = snapshot")
remove = section(park, "pub fn remove(")
context = [session.replace(capture, ""), lib.replace(root, ""), registry.replace(lock, "").replace(unlock, "").replace(sessions, ""),
           park.replace(names, "").replace(write, "").replace(rewrite, "").replace(remove, "")]
if sha256("\0".join(context).encode()).hexdigest() != "d6b1a930ac78561ec59fca77ad686f13e396698007c11e76a90878511869895a":
    raise SystemExit("Review state configuration, lock lifetime, park calls and file layout")


def replace(source, old, new):
    before, after = source.split(old)
    return before + new + after


def observe(source):
    return (source.replace("std::fs::", "").replace("rustix::fs::", "").replace("fs::", "")
            .replace("io::Result", "Result").replace(".create(&", ".create(sys, &")
            .replace(".open(&", ".open(sys, &").replace(".open(path)", ".open(sys, path)")
            .replace("remove_dir_all(", "remove_dir_all(sys, ")
            .replace("remove_file(", "remove_file(sys, ")
            .replace("rename(", "rename(sys, ").replace("sync_dir(", "sync_dir(sys, ")
            .replace("write_file(", "write_file(sys, ")
            .replace("file.sync_all()", "file.sync_all(sys)")
            .replace('format!(".{SESSION_JSON}")', "dot(SESSION_JSON)")
            .replace('format!(".{generation}")', "dot_number(generation)")
            .replace("write_file(sys, &temp.join(SESSION_JSON), &encode(sys, file)?)",
                     "let metadata = encode(sys, file)?;\n        write_file(sys, &temp.join(SESSION_JSON), &metadata)")
            .replace("write_file(sys, &temp, &encode(sys, &file)?)",
                     "let metadata = encode(sys, &file)?;\n    write_file(sys, &temp, &metadata)")
            .replace("generation.to_string()", "decimal(generation)"))


root = (root.replace("state_dir()", "state_dir(env: &Env)").replace("std::env::", "env.")
        .replace('PathBuf::from(".")', 'PathBuf::literal(".")'))
fields = section(registry, "pub struct Registry {")
storage = section(registry, "let registry = Arc::new(Registry {", "\n        });")
keep = (section(fields, "    pub config:", "\n") + "\n" + section(fields, "    lock:", "\n"))
stored = section(storage, "            config,", "\n") + "\n" + section(storage, "            lock,", "\n")
lock = replace(lock, "io::Error::new(\n                    io::ErrorKind::WouldBlock,\n"
               '                    format!("another server holds {}", lock_path.display()),\n'
               '                )', 'Error::Busy')
lock = (lock.replace("rustix::fs::flock(", "flock(sys, ").replace("rustix::io::Errno::", "Errno::")
        .replace("io::Error::from(err)", "from_errno(err)"))
unlock = unlock.replace("rustix::fs::flock(", "flock(sys, ")
write = (write.replace("    use io::Write as _;\n", "")
         .replace("File::open(dir)?.sync_all()", "File::open(sys, dir)?.sync_all(sys)")
         .replace("file.write_all(bytes)", "file.write_all(sys, bytes)")
         .replace("dir.is_dir()", "dir.is_dir(sys)")
         .replace("sessions.join(&file.session.id)", "sessions.join_id(&file.session.id)")
         .replace("serde_json::to_vec(file)", "encode(sys, file)"))
write = write.replace("fs::read_dir(", "fs::read_dir(sys, ")
write = (observe(write).replace("fn sync_dir(sys, ", "fn sync_dir(sys: &mut Sys, ")
         .replace("fn write_file(sys, ", "fn write_file(sys: &mut Sys, ")
         .replace("fn write(sessions:", "fn write(sys: &mut Sys, sessions:")
         .replace("dir.join(decimal(", "dir.join_string(decimal(")
         .replace("dir.join(dot_number(", "dir.join_string(dot_number(")
         .replace("rename(sys, &temp, dir", "rename(sys, &temp, &dir")
         .replace("remove_dir_all(sys, entry.path())", "remove_dir_all(sys, &entry.path())"))
write = replace(write, "let name = entry.file_name();\n        if name\n            .to_string_lossy()\n"
                "            .parse::<u64>()", "if entry.parsed()")
capture = replace(capture, "at: jiff::Timestamp", "at: String, engine: String")
capture = replace(capture, "crate::park::VERSION", "VERSION")
capture = replace(capture, "ghostty_vt::ENGINE.into()", "engine")
capture = replace(capture, "at.to_string()", "at")
capture = replace(capture, "self.to_proto(", "self.pages.to_proto(")
callback = replace(callback, "s.park_file(at)", "s.park_file(at, engine)")
returns = (returns.replace("s: &Session,", "s: &Session, at: String, engine: String,")
           .replace("Arc<Vec<u8>>", "Vec<u8>").replace("Option<Cut>, Error", "Option<(Vec<u8>, ParkFile)>")
           .replace("take(&s, bytes)", "take(&s, bytes, at, engine)"))
rewrite = replace(rewrite, "read_session_json(&path)", "read_session_json(sys, &path)")
rewrite = (observe(rewrite.replace("serde_json::to_vec(&file)", "encode(sys, &file)"))
           .replace('io::Error::other("no generation directory")', 'Error::Other')
           .replace("dir.join(dot(", "dir.join_string(dot("))
remove = (observe(remove).replace("fn remove(", "fn remove(sys: &mut Sys, ")
          .replace("remove_dir_all(sys, sessions", "remove_dir_all(sys, &sessions"))

Path("persist.rs").write_text(Path(__file__).with_name("Persist").joinpath("os.rs").read_text()
    + version + "\n" + fields_file + "\nimpl Session {\n" + capture + "\n    }\n}\n"
    + "fn take(s: &Session, bytes: Vec<u8>, at: String, engine: String) -> (Vec<u8>, ParkFile) {"
    + callback + "\n}\n"
    + returns + names + root + "\n}\nstruct Registry {\n" + keep + "\n}\n"
    + "impl Registry {\n" + sessions + "\n    }\n"
    + "    fn release(&self, sys: &mut Sys) {\n" + observe(unlock) + "\n    }\n}\n"
    + "fn acquire(sys: &mut Sys, config: Config) -> Result<Registry> {\n"
    + observe(lock) + "    Ok(Registry {\n" + stored + "\n    })\n}\n"
    + write + "fn rewrite(sys: &mut Sys, snapshot: &Path, label: String, records: Vec<proto::StatusRecord>) -> Result<()> {\n"
    + rewrite + "\n}\n" + remove + "\n}\n")
