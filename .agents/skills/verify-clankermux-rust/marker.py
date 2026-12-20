from hashlib import sha256
from pathlib import Path

log = Path("log.rs").read_bytes().decode()
registry = Path("registry.rs").read_bytes().decode()
start, stop = log.index("pub fn create("), log.index("pub fn completed(")
internal = registry[registry.index("pub fn internal("):]
internal = internal[:internal.index("\n}") + 2]
context = log[:start] + log[stop:] + internal.split("{")[0]
if sha256(context.encode()).hexdigest() != "8379ebad37a664570bc91fb9de5a8a654f63345e07fac5df1d9dcf51e2144dd2":
    raise SystemExit("Review completion fields, Serde attributes, imports and log callers")

body = log[start:stop]
for old, new, count in [
    ('format!("{id}.exit")', "id", 2),
    ("uuid::Uuid::try_parse(", "uuid::Uuid::try_parse(dir, ", 1),
    ("-> io::Result<()>", "-> io::Result<Receipt>", 1),
    ("let file = tempfile::NamedTempFile", "let mut file = tempfile::NamedTempFile", 1),
    ("to_writer(&file", "to_writer(&mut file", 1),
    ("file.persist_noclobber(", "let receipt = file.persist_noclobber(", 1),
    ("Ok(())", "Ok(receipt)", 1),
]:
    if body.count(old) != count:
        raise SystemExit(f"Review marker projection of {old!r}")
    body = body.replace(old, new)

Path("marker.rs").write_text(
    """use proto::ErrorCode;
use env::*;
use io::BufReader;
type Fail = (ErrorCode, String);

pub mod env {
    pub struct Completion;
    pub struct Path;
    impl Path {
        pub fn join(&self, _id: &str) -> Self { unreachable!() }
    }
    pub struct File;
    pub struct Options;
    pub struct Metadata;
    pub struct Reader;
    pub struct Receipt;

    pub mod uuid {
        pub struct Uuid;
        impl Uuid {
            pub fn try_parse(_dir: &super::Path, _id: &str) -> Result<(), ()> { unreachable!() }
        }
    }
    pub mod tempfile {
        use super::*;
        pub struct NamedTempFile;
        pub struct Builder;
        impl Builder {
            pub fn new() -> Self { unreachable!() }
            pub fn prefix(&mut self, _s: &str) -> &mut Self { unreachable!() }
            pub fn suffix(&mut self, _s: &str) -> &mut Self { unreachable!() }
            pub fn rand_bytes(&mut self, _n: usize) -> &mut Self { unreachable!() }
            pub fn tempfile_in(&self, _dir: &Path) -> io::Result<NamedTempFile> { unreachable!() }
        }
        impl NamedTempFile {
            pub fn new_in(_dir: &Path) -> io::Result<Self> { unreachable!() }
            pub fn persist_noclobber(self, _p: Path) -> io::Result<Receipt> { unreachable!() }
        }
    }
    pub mod io {
        pub use std::io::ErrorKind;
        pub type Result<T> = std::result::Result<T, Error>;
        pub struct Error;
        pub struct BufReader;
        impl Error {
            pub fn to_string(&self) -> String { unreachable!() }
            pub fn kind(&self) -> ErrorKind { unreachable!() }
            pub fn other(_s: &str) -> Self { unreachable!() }
        }
        impl BufReader {
            pub fn new(_reader: super::Reader) -> Self { unreachable!() }
        }
    }
    pub mod serde_json {
        use super::*;
        pub fn to_writer(_f: &mut tempfile::NamedTempFile, _c: &Completion) -> io::Result<()> { unreachable!() }
        pub fn from_reader(_r: io::BufReader) -> io::Result<Completion> { unreachable!() }
    }
    impl File {
        pub fn options() -> Options { unreachable!() }
        pub fn metadata(&self) -> io::Result<Metadata> { unreachable!() }
        pub fn take(self, _n: u64) -> Reader { unreachable!() }
    }
    impl Options {
        pub fn read(&mut self, _b: bool) -> &mut Self { unreachable!() }
        pub fn custom_flags(&mut self, _n: i32) -> &mut Self { unreachable!() }
        pub fn open(&self, _p: &Path) -> io::Result<File> { unreachable!() }
    }
    impl Metadata { pub fn is_file(&self) -> bool { unreachable!() } }
}
"""
    + internal.replace("impl std::fmt::Display", "io::Error") + "\n" + body
)
