from hashlib import sha256
from pathlib import Path
import re

import slots

registry = Path("registry.rs").read_text()
runner = Path("runner.rs").read_text()
log = Path("log.rs").read_text()
session = Path("session.rs").read_text()


def section(source, start, stop):
    _, body = source.split(start)
    return start + body[:body.index(stop)]


def project(source, changes):
    for old, new in changes:
        if source.count(old) != 1:
            raise SystemExit(f"Review output projection of {old!r}")
        source = source.replace(old, new)
    return source


budget = section(registry, "const PTY_READ_BUDGET", "\n")
read = section(registry, "async fn read_output(", "\nasync fn write_input")
timer = section(read, "    let deadline = async", "    let mut log =")
race = section(read, "        let ready = tokio::select!", "        let Ok(mut guard)")
syscall = section(read, "        match guard", "        {")

duration = section(timer, "Duration::", ").await;")
read = project(read, [
    ("async fn read_output(", "pub fn read_output(trace: &mut Trace,"),
    ("    registry: &Registry,\n", ""),
    ("    session: Option<&Shared>,", "    session: Option<Shared>,"),
    ("    source: &AsyncFd<OwnedFd>,", "    source: &Source,"),
    ("    use tokio::io::AsyncWriteExt;\n", ""),
    (timer, f"    let deadline = {duration};\n"),
    ("let mut log = log.map(tokio::fs::File::from_std);", "let mut log = log;"),
    ("vec![0u8; 64 * 1024]", "Buffer::new(64 * 1024)"),
    (race, """        let ready = if exited.expired(trace, deadline) {
            Err(io::Error::timeout())
        } else {
            source.readable(trace)
        };
"""),
    (syscall, "        match guard.try_io(&mut buf)\n"),
    ("]).await", "], trace)"),
    ("let mut s = session.lock().unwrap();", "let s = session;"),
    ("]);", "], trace);"),
    ("s.drain(session, None)", "s.take_events()"),
    ("events.publish(registry);", "trace.emit_all(events);"),
    ("file.flush().await", "file.flush(trace)"),
    ("tokio::task::yield_now().await", "trace.yield_now()"),
])
read = re.sub(r'^([ ]*)tracing::error!\([^\n]+\);\n', r'\1let _ = err;\n', read, flags=re.M)

foreign = """use env::*;
use std::time::Duration;

pub mod env {
    pub mod io {
        pub use std::io::ErrorKind;
        pub struct Error;
        impl Error {
            pub fn kind(&self) -> ErrorKind { unreachable!() }
            pub fn raw_os_error(&self) -> Option<i32> { unreachable!() }
            pub fn timeout() -> Self { unreachable!() }
        }
    }
    pub struct Trace;
    impl Trace {
        pub fn yield_now(&mut self) { unreachable!() }
        pub fn emit_all(&mut self, _events: ()) { unreachable!() }
    }
    pub struct Bytes;
    pub struct Buffer;
    impl Buffer {
        pub fn new(_len: usize) -> Self { unreachable!() }
    }
    impl std::ops::Index<std::ops::RangeTo<usize>> for Buffer {
        type Output = Bytes;
        fn index(&self, _n: std::ops::RangeTo<usize>) -> &Bytes { unreachable!() }
    }
    pub struct Source;
    pub struct Guard;
    impl Source {
        pub fn readable(&self, _t: &mut Trace) -> Result<Guard, io::Error> { unreachable!() }
    }
    impl Guard {
        pub fn try_io(&mut self, _buf: &mut Buffer) -> Result<Result<usize, io::Error>, ()> {
            unreachable!()
        }
    }
    #[derive(Clone, Copy)]
    pub struct Shared;
    impl Shared {
        pub fn take_events(&self) { unreachable!() }
        pub fn output(&self, _bytes: &Bytes, _t: &mut Trace) { unreachable!() }
    }
    pub struct File;
    impl File {
        pub fn write_all(&mut self, _bytes: &Bytes, _t: &mut Trace) -> Result<(), io::Error> { unreachable!() }
        pub fn flush(&mut self, _t: &mut Trace) -> Result<(), io::Error> { unreachable!() }
    }
    pub struct Notify;
    impl Notify {
        pub fn expired(&self, _t: &Trace, _deadline: std::time::Duration) -> bool { unreachable!() }
    }
"""

output = section(runner, "pub(super) enum Output", "async fn supervise")
output = project(output, [
    ("pub(super) enum Output", "pub enum Output"),
    ("Pipe(AsyncFd<OwnedFd>)", "Pipe(Source)"),
    ("pub(super) async fn wait(", "pub fn wait("),
    ("registry: &Registry,", "trace: &mut Trace, joined: &mut Joined,"),
    ("tokio::spawn(write_input(t.master.clone(), t.input_rx))", "joined.spawn(&t.master, t.input_rx)"),
    ("Arc::new(reader)", "reader"),
    ("let exited = Notify::new();", "let mut exited = Notify::new();"),
    ("let wait = async", "let wait ="),
    ("supervise(child, token).await", "supervise(child, token)"),
    ("child.wait().await.map_or", "child.wait().map_or"),
    ("session.lock().unwrap().live_mut().unwrap().pid = None;", "session.clear_pid(joined);"),
    ("let read = async", "let read ="),
    ("read_output(registry, session.as_ref(), &source, log, &exited).await",
     "read_output(trace, session, &source, log, &exited)"),
    ("writer.abort();", "writer.abort(joined);"),
    ("let _ = writer.await;", "writer.join(joined);"),
    ("tokio::join!(read, wait)", "(read, wait)"),
])

after = section(runner, "            let mut result = output.wait(", "\n        });")
created = section(registry, "            let result = runner::Output::Terminal(", "\n        });")
screen = section(runner, "        let (screen, initial) = match &output", "        self.insert_entry(")
managed = project(slots.screen(screen) + after, [
    ("term.session.lock().unwrap().managed = true;", "term.session.managed(joined);"),
    ("Some(term.session.clone())", "Some(term.session)"),
    ("output.wait(&registry, child, Some(log), Some(stop)).await",
     "output.wait(trace, joined, child, Some(log), Some(stop))"),
    ("let dir = registry.config.log_dir.as_deref().unwrap();", "let dir = &mut *history;"),
    ("blocking(|| log::publish(dir, &id, &result))", "log::publish(dir, id, &result)"),
    ('tracing::error!(session = id, %error, "could not save command result");', "let _ = error;"),
    ("done.send_replace(", "history.send_replace("),
    ("registry.ended(", "history.ended("),
    ("registry.retire(&id);", "history.retire(id);"),
])
standalone = project(created, [
    ("runner::Output::Terminal(terminal)", "Output::Terminal(terminal)"),
    (".wait(&registry, child, log, None)\n                .await", ".wait(trace, joined, child, log, None)"),
    ("&registry.config.log_dir", "history.directory()"),
    ("blocking(|| log::publish(dir, &id, &result))", "log::publish(dir, id, &result)"),
    ('tracing::error!(session = id, %error, "terminal exit status was not recorded");', "let _ = error;"),
    ("registry.ended(&shared,", "history.ended(&shared,"),
])
fields = section(log, "pub struct Completion {", "pub fn create(")
wait_start = section(runner, "                let exit = supervise(", "\n                exit\n")
run_context = section(runner, "    pub(crate) fn run(", "\n    pub(super) fn retire(")
create_context = section(registry, "    pub fn create(", "\n    fn prepare(")
context = (
    timer.replace(duration, "_"),
    race, syscall, fields, wait_start,
    run_context.replace(screen, "").replace(after, ""),
    create_context.replace(created, ""),
    section(registry, "fn keep_log(", "\n}"),
    section(session, "pub fn blocking<T>", "\n}"),
    *slots.storage(registry, runner),
    *slots.publication(session, registry),
)
digest = sha256("\0".join(context).encode()).hexdigest()
if digest != "ab21a485619af32c7bf1560653656d23de0303fbd929953f1bcf612ee3e4d0f8":
    raise SystemExit(f"Review async output boundaries, launch paths and marker fields {digest}")
completion = "\n".join(line for line in fields.splitlines() if not line.strip().startswith("#[serde("))
support = """
use proto::Exit;
pub struct Terminal {
    master: Source,
    session: Shared,
    input_rx: Input,
}
"""
operations = """
    use proto::Exit;
    pub struct Joined;
    pub struct Input;
    pub struct Writer;
    pub struct Child;
    pub struct Status;
    pub struct CancellationToken;
    pub struct History;
    impl Notify {
        pub fn new() -> Self { unreachable!() }
        pub fn notify_one(&mut self) { unreachable!() }
    }
    impl Joined {
        pub fn spawn(&mut self, _fd: &Source, _input: Input) -> Writer { unreachable!() }
    }
    impl Writer {
        pub fn abort(&self, _j: &mut Joined) { unreachable!() }
        pub fn join(self, _j: &mut Joined) { unreachable!() }
    }
    impl Shared {
        pub fn clear_pid(&self, _j: &mut Joined) { unreachable!() }
        pub fn managed(&self, _j: &mut Joined) { unreachable!() }
    }
    impl Child {
        pub fn wait(&mut self) -> Result<Status, ()> { unreachable!() }
    }
    pub fn supervise(_child: Child, _token: CancellationToken) -> Exit { unreachable!() }
    pub fn exit_of(_status: Status) -> Exit { unreachable!() }
    pub mod log {
        pub fn publish(_history: &mut super::History, _id: &str, _result: &crate::Completion)
            -> Result<(), ()> { unreachable!() }
    }
    impl History {
        pub fn directory(&mut self) -> Option<&mut Self> { unreachable!() }
        pub fn send_replace(&mut self, _result: Option<crate::Completion>) { unreachable!() }
        pub fn ended(&mut self, _screen: &Shared, _exit: Exit) { unreachable!() }
        pub fn retire(&mut self, _id: &str) { unreachable!() }
    }
"""
start_run = """
pub fn managed(output: Output, trace: &mut Trace, joined: &mut Joined, child: Child,
    log: File, stop: CancellationToken, history: &mut History, id: &str) {
"""
start_create = """
pub fn created(terminal: Terminal, trace: &mut Trace, joined: &mut Joined, child: Child,
    log: Option<File>, history: &mut History, id: &str) {
    let shared = terminal.session;
"""
Path("drain.rs").write_text(
    foreign + operations + "}\n" + support + completion + "\n" + budget + "\n"
    + read + output + start_run + managed + "\n}\n" + start_create + standalone + "\n}\n"
)
