from hashlib import sha256
from pathlib import Path

pty, control, registry, runner = (
    Path(name + ".rs").read_text() for name in ("server-pty", "control", "registry", "runner")
)


def section(source, start, stop):
    _, tail = source.split(start)
    return start + tail[:tail.index(stop)]


def replace(source, old, new, count=1):
    if source.count(old) != count:
        raise ValueError(f"Expected {count} occurrences of {old!r}")
    return source.replace(old, new)


def boundary(source, start, stop, digest):
    span = section(source, start, stop)
    if sha256(span.encode()).hexdigest() != digest:
        raise ValueError(f"Review the Darwin observation at {start!r}")
    return span


names = section(pty, "const SIGNALS:", "pub(crate) fn signal_command")
status = section(registry, "fn exit_of(", "pub fn internal(")
terminal = section(pty, "pub fn signal(", "const SIGNALS:")
command = section(pty, "pub(crate) fn signal_command", "mod holders")
adapter = """
use rustix::process::{Pid, Signal};
use proto::Exit;
mod os {
    use super::*;

    pub struct Registry;
    pub struct Session;
    impl Registry {
        pub fn get(&self, _: &str) -> Result<Session, Fail> { unreachable!() }
    }
    impl Session {
        pub fn running(&self) -> Result<&Live, Fail> { unreachable!() }
    }

    pub struct Child;
    pub fn wait(_: &mut Child) -> Reap { unreachable!() }
    pub fn timeout(_: Duration, _: &mut Child) -> Result<Reap, ()> { unreachable!() }
    pub fn command(_: &mut Child, _: Pid, _: Signal) { unreachable!() }

    pub struct View;
    pub struct Proc;
    pub struct Entries;
    pub struct Rows;
    pub struct Numbers;
    pub struct Entry;
    pub struct Path;
    pub struct Fds;
    pub struct Files;
    pub struct Descriptors;
    pub fn pid_size() -> usize { unreachable!() }
    pub fn fd_size() -> usize { unreachable!() }
    pub fn directory(_: Proc, _: &str) -> Entries { unreachable!() }
    impl Entries { pub fn flatten(self) -> Rows { unreachable!() } }
    impl Rows { pub fn filter_map(self, _: impl FnMut(Entry) -> Option<i32>) -> Numbers { unreachable!() } }
    impl Numbers { pub fn collect(self) -> Vec<i32> { unreachable!() } }
    impl Entry {
        pub fn file_name(self) -> Path { unreachable!() }
        pub fn path(self) -> Path { unreachable!() }
    }
    impl Path {
        pub fn to_str(&self) -> Option<&str> { unreachable!() }
        pub fn as_os_str(&self) -> &str { unreachable!() }
    }
    pub fn parse(_: &str) -> Result<i32, ()> { unreachable!() }
    pub fn fds(_: &View, _: i32) -> Result<Fds, ()> { unreachable!() }
    impl Fds { pub fn flatten(self) -> Files { unreachable!() } }
    impl Files { pub fn any(self, _: impl FnMut(Entry) -> bool) -> bool { unreachable!() } }
    pub fn read_link(_: Path) -> Result<Path, ()> { unreachable!() }
    pub fn fill(_: Vec<i32>, _: usize) -> Vec<i32> { unreachable!() }
    pub fn capacity(_: &View, _: i32) -> i32 { unreachable!() }
    pub fn load(_: &View, _: i32, _: usize) -> (Descriptors, i32) { unreachable!() }
    pub fn inspect(_: &View, _: i32, _: i32, _: i32) -> (i32, Path) { unreachable!() }
    impl Descriptors {
        pub fn truncate(&mut self, _: usize) { unreachable!() }
        pub fn iter(&self) -> Descriptors { unreachable!() }
        pub fn filter(self, _: impl FnMut(&Fd) -> bool) -> Vec<Fd> { unreachable!() }
    }
    pub struct Trace(pub u32);
    pub fn strip<'a>(_: &'a str, _: &str) -> Option<&'a str> { unreachable!() }
    pub fn find(_: &[(&'static str, i32)], _: impl FnMut(&(&str, i32)) -> bool) -> Option<(&'static str, i32)> { unreachable!() }
    pub fn holders(_: &Trace, _: &str) -> Vec<u32> { unreachable!() }
    pub fn pids(_: &Trace) -> Vec<i32> { unreachable!() }
    pub struct Pending;
    pub struct Effect;
    impl Pending {
        pub fn is_ok(self) -> Effect { unreachable!() }
    }
    pub fn is_some_and(_: &mut Trace, _: Option<Pid>, _: impl FnOnce(Pid) -> Effect) -> bool { unreachable!() }
    pub fn group(_: Pid, _: Signal) -> Pending { unreachable!() }
    pub fn process(_: Pid, _: Signal) -> Pending { unreachable!() }
    pub fn decimal(_: i32) -> String { unreachable!() }
    pub fn owned(_: &str) -> String { unreachable!() }
    pub fn kill_process_group(_: &mut Trace, _: Pid, _: Signal) -> Result<(), ()> { unreachable!() }
    pub fn getsid(_: &Trace, _: i32) -> i32 { unreachable!() }
    pub fn getpgid(_: &Trace, _: Option<Pid>) -> Result<Pid, ()> { unreachable!() }
}

use proto::ErrorCode;
use std::time::Duration;
use std::process::ExitStatus;
type Fail = (ErrorCode, String);
type Reap = Result<ExitStatus, ()>;
type Table<'a> = &'a [(&'static str, i32)];
pub struct Live { pgid: u32, slave_path: String }
pub enum Call { End(String), Signal(String, String) }
"""

lookup = replace(names, "name.strip_prefix(", "os::strip(name, ")
lookup = replace(lookup, "SIGNALS.iter().find(", "os::find(SIGNALS, ")
lookup = replace(lookup, "SIGNALS\n        .iter()\n        .find(", "os::find(SIGNALS, ")
lookup = replace(lookup, "from_named_raw(*number)", "from_named_raw(number)")
exiting = replace(status, "pty::signal_name(", "signal_name(")

lookup = replace(lookup, "os::find(SIGNALS,", "os::find(table,", 2)
lookup = replace(lookup, "fn signal_by_name(", "fn signal_by_name(table: Table, ")
lookup = replace(lookup, "fn signal_name(", "fn signal_name(table: Table, ")
exiting = replace(exiting, "fn exit_of(", "fn exit_of(table: Table, ")
exiting = replace(exiting, "signal_name(", "signal_name(table, ")
lookup = replace(lookup, "number.to_string()", "os::decimal(number)")
lookup = replace(lookup, "name.to_string()", "os::owned(name)")

record = replace(terminal, "fn signal(", "fn signal(trace: &mut os::Trace, ")
record = replace(record, "group: bool|", "group: bool, trace: &mut os::Trace|")
record = replace(record, "rustix::process::kill_process_group(", "os::group(")
record = replace(record, "rustix::process::kill_process(", "os::process(")
record = replace(record, "kill(pgid, true)", "kill(pgid, true, trace)")
record = replace(record, "kill(pid, false)", "kill(pid, false, trace)")
record = replace(record, "holders::holders(", "os::holders(trace, ")

record = replace(record, "i32::try_from", "os::is_some_and(trace, i32::try_from")
record = replace(record, ".is_some_and(", ", ")

groups = replace(command, "fn signal_command(", "fn signal_command(trace: &mut os::Trace, ")
groups = replace(groups, "kill_process_group(", "os::kill_process_group(trace, ", 2)
groups = replace(groups, "holders::pids()", "os::pids(trace)")
groups = replace(groups, "unsafe { libc::getsid(raw) }", "os::getsid(trace, raw)")
groups = replace(groups, "getpgid(", "os::getpgid(trace, ")
request = section(control, "        Call::End(", "        Call::Remove(")
send = section(control, "fn send_signal(", "fn ack(")
dispatch = replace(request, "Call::Signal(p)", "Call::Signal(session, name)")
dispatch = replace(dispatch, "Call::End(p)", "Call::End(session)")
dispatch = replace(dispatch, "writer.reply(id, send_signal(registry, &p.session,",
                   "send_signal(trace, registry, &session,", 2)
dispatch = replace(dispatch, ")?),", "),")
dispatch = replace(dispatch, ")?);", ")")
dispatch = replace(dispatch, "pty::signal_by_name(&p.signal)", "signal_by_name(table, &name)")
dispatch = replace(dispatch, 'format!("unknown signal {}", p.signal)', '"unknown signal".into()')
dispatch = """
pub fn dispatch(table: Table, trace: &mut os::Trace, registry: &os::Registry, call: Call) -> Result<proto::Empty, Fail> {
    match call {
""" + dispatch + "    }\n}\n"
sending = replace(send, "fn send_signal(registry: &Registry", "fn send_signal(trace: &mut os::Trace, registry: &os::Registry")
sending = replace(sending, "session.lock().unwrap()", "session")
sending = replace(sending, "pty::signal(", "self::signal(trace, ")
_, body = runner.split("async fn supervise(mut child: Child, stop: CancellationToken) -> Exit {\n")
leader, body = body.split("\n", 1)
if not leader.startswith("    let leader = Pid::from_raw("):
    raise ValueError("Check the supervisor leader extracted by child.py")
deadline = section(runner, "const STOP_AFTER:", "\n")

super_types = """
pub enum First { Ready(Reap), Stopped }
"""
body = replace(body, "tokio::select! {", "match first {")
body = replace(body, "status = child.wait()", "First::Ready(status)")
body = replace(body, "() = stop.cancelled()", "First::Stopped")
body = replace(body, "blocking(|| pty::signal_command(leader, ", "os::command(child, leader, ", 3)
body = replace(body, "));", ");", 3)
body = replace(body, "tokio::time::timeout(STOP_AFTER, child.wait()).await", "os::timeout(STOP_AFTER, child)")
body = replace(body, "child.wait().await", "os::wait(child)")
body = replace(body, "status.map_or(", "status\n}\npub fn resolve(status: Reap, exit_of: impl FnOnce(ExitStatus) -> Exit) -> Exit {\n    status.map_or(")
body = """
pub fn supervise(child: &mut os::Child, leader: Pid, first: First) -> Reap {
""" + body

observers = section(pty, "mod holders {", "\n}\n\n#[cfg(test)]")
linux, apple = observers.split('#[cfg(target_os = "macos")]', 1)
_, linux = linux.split("""mod holders {
    #[cfg(target_os = "linux")]
    """)
linux = replace(linux, '#[cfg(target_os = "linux")]', "")
linux = replace(linux, "pub(super) fn pids()", "pub fn linux_pids(proc: os::Proc)")
linux = replace(linux, 'std::fs::read_dir("/proc")\n            .into_iter()\n            .flatten()', 'os::directory(proc, "/proc")')
linux = replace(linux, "pub fn holders(", "pub fn linux_holders(view: &os::View, pids: Vec<i32>, ")
linux = replace(linux, "in pids()", "in pids")
linux = replace(linux, 'std::fs::read_dir(format!("/proc/{pid}/fd"))', "os::fds(view, pid)")
linux = replace(linux, "std::fs::read_link(", "os::read_link(")
linux = replace(linux, "entry.file_name().to_str()?.parse()", "os::parse(entry.file_name().to_str()?)")
apple_pids, apple = apple.split('#[cfg(target_os = "macos")]')
prefix = boundary(apple_pids, "pub(super) fn pids", "let Ok(capacity",
                  "73e7d2a2f79374de32e33a8651a1dc2fac4f38e25090a6fc9d495f3141d0195a")
apple_pids = replace(apple_pids, prefix, "")
apple_pids = replace(apple_pids, "let mut pids = vec![0i32; capacity / size_of::<i32>()];", "let mut pids = os::fill(buffer, capacity / size_of::<i32>());")
apple_pids = replace(apple_pids, "unsafe { libc::proc_listpids(PROC_ALL_PIDS, 0, pids.as_mut_ptr().cast(), bytes) }", "got")
apple_pids = replace(apple_pids, "size_of::<i32>()", "os::pid_size()", 2)
apple_pids = "pub fn darwin_pids(bytes: i32, buffer: Vec<i32>, got: i32) -> Vec<i32> {" + apple_pids

prefix = boundary(apple, "pub fn holders", "let mut out",
                  "63c30559ae99d918c82b88dc1e141147e449f3f921fa39eb0207e61f1940c58d")
apple = replace(apple, prefix, "")
apple = replace(apple, "in pids()", "in pids")
capacity = boundary(apple.split("let mut fds")[0], "let size = unsafe", "let Ok(capacity",
                    "1af98eee77ef694187129cb6007fab072b8b37cb0e6eed4cf4c9a72372cfa058")
apple = replace(apple, capacity, "let size = os::capacity(view, pid);\n            ")
load = section(apple, "let mut fds", "fds.truncate")
count = section(load, "capacity /", "\n")
shell = replace(load, count, "")
if sha256(shell.encode()).hexdigest() != "bd85099d152f731a21a9e99f3470b0eacf4e65a77fd44fd512db823bc8efd8b1":
    raise ValueError("Review the Darwin descriptor vector and load")
apple = replace(apple, load, f"let (mut fds, size) = os::load(view, pid, {count});\n            ")
apple = replace(apple, "size_of::<libc::proc_fdinfo>()", "os::fd_size()", 2)
apple = replace(apple, "libc::PROX_FDTYPE_VNODE as u32", "vnode")
inspect = boundary(apple, "let mut info:", "if got ",
                   "fbae492ca99650f0cccc1a2343b9768a18a81eddbb9a72c3307680221d54a115")
apple = replace(apple, inspect, "let (got, info) = os::inspect(view, pid, fd.proc_fd, len);\n                ")
apple = replace(apple, "unsafe { CStr::from_ptr(info.pvip.vip_path.as_ptr().cast()) }", "info")
apple = replace(apple, "open_path.to_bytes() == path.as_bytes()", "open_path.as_os_str() == path")
apple = "pub fn darwin_holders(view: &os::View, pids: Vec<i32>, path: &str, vnode: u32, len: i32) -> Vec<u32> {\n" + apple + "\n"
fd = "struct Fd { proc_fd: i32, proc_fdtype: u32 }\n"
Path("signals.rs").write_text(
    adapter + lookup + exiting + record + groups + sending + dispatch +
    super_types + deadline + body + fd + linux + apple_pids + apple
)
