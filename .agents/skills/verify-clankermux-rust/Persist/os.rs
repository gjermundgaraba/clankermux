use os::*;
type Result<T> = std::result::Result<T, Error>;
type PathBuf = Path;
pub enum Error { Busy, Other }
enum Errno { WOULDBLOCK, Other }
enum FlockOperation { NonBlockingLockExclusive, Unlock, NonBlockingLockShared }
struct Config { state_dir: Path }
use proto::{SizeInfo, SizePolicy};
struct Session {
    pages: Public,
    records: Records,
    commands: Commands,
    size_policy: SizePolicy,
}
type Sys = Device<ParkFile>;

mod os {
    use super::{Errno, FlockOperation, ParkFile, Result, Sys};

    pub struct Env;
    pub struct OsString;
    pub struct Path;
    pub struct Device<T>(std::marker::PhantomData<T>);
    pub struct Public;
    pub struct Records;
    pub struct Commands;
    impl Public {
        pub fn to_proto(&self, _: bool) -> proto::Session { unreachable!() }
    }
    impl Records {
        pub fn all(&self) -> Vec<proto::StatusRecord> { unreachable!() }
    }
    impl Commands {
        pub fn all(&self) -> Vec<proto::Command> { unreachable!() }
    }
    pub struct Entry;
    pub struct ReadDir;
    impl Iterator for ReadDir {
        type Item = Result<Entry>;
        fn next(&mut self) -> Option<Self::Item> { unreachable!() }
    }
    pub struct File;
    pub struct OpenOptions;
    pub struct DirBuilder;

    impl Env {
        pub fn var_os(&self, _: &str) -> Option<OsString> { unreachable!() }
    }
    impl OsString {
        pub fn is_empty(&self) -> bool { unreachable!() }
    }
    impl Path {
        pub fn from(_: OsString) -> Self { unreachable!() }
        pub fn literal(_: &str) -> Self { unreachable!() }
        pub fn join(&self, _: &str) -> Self { unreachable!() }
        pub fn join_id(&self, _: &String) -> Self { unreachable!() }
        pub fn join_string(&self, _: String) -> Self { unreachable!() }
        pub fn parent(&self) -> Option<&Self> { unreachable!() }
        pub fn is_dir(&self, _: &Sys) -> bool { unreachable!() }
    }
    impl Entry {
        pub fn parsed(&self) -> Result<u64> { unreachable!() }
        pub fn path(&self) -> Path { unreachable!() }
    }
    impl File {
        pub fn open(_: &mut Sys, _: &Path) -> Result<Self> { unreachable!() }
        pub fn write_all(&mut self, _: &mut Sys, _: &[u8]) -> Result<()> { unreachable!() }
        pub fn sync_all(&self, _: &mut Sys) -> Result<()> { unreachable!() }
    }
    impl OpenOptions {
        pub fn new() -> Self { unreachable!() }
        pub fn write(&mut self, _: bool) -> &mut Self { unreachable!() }
        pub fn create(&mut self, _: bool) -> &mut Self { unreachable!() }
        pub fn create_new(&mut self, _: bool) -> &mut Self { unreachable!() }
        pub fn truncate(&mut self, _: bool) -> &mut Self { unreachable!() }
        pub fn mode(&mut self, _: u32) -> &mut Self { unreachable!() }
        pub fn open(&self, _: &mut Sys, _: &Path) -> Result<File> { unreachable!() }
    }
    impl DirBuilder {
        pub fn new() -> Self { unreachable!() }
        pub fn recursive(&mut self, _: bool) -> &mut Self { unreachable!() }
        pub fn mode(&mut self, _: u32) -> &mut Self { unreachable!() }
        pub fn create(&self, _: &mut Sys, _: &Path) -> Result<()> { unreachable!() }
    }
    pub fn flock(_: &mut Sys, _: &File, _: FlockOperation) -> std::result::Result<(), Errno> { unreachable!() }
    pub fn from_errno(_: Errno) -> super::Error { unreachable!() }
    pub fn remove_dir_all(_: &mut Sys, _: &Path) -> Result<()> { unreachable!() }
    pub fn remove_file(_: &mut Sys, _: &Path) -> Result<()> { unreachable!() }
    pub fn rename(_: &mut Sys, _: &Path, _: &Path) -> Result<()> { unreachable!() }
    pub fn read_dir(_: &mut Sys, _: &Path) -> Result<ReadDir> { unreachable!() }
    pub fn read_session_json(_: &mut Sys, _: &Path) -> Result<ParkFile> { unreachable!() }
    pub fn encode(_: &mut Sys, _: &ParkFile) -> Result<Vec<u8>> { unreachable!() }
    pub fn dot(_: &str) -> String { unreachable!() }
    pub fn dot_number(_: u64) -> String { unreachable!() }
    pub fn decimal(_: u64) -> String { unreachable!() }
}
