from hashlib import sha256
from pathlib import Path


def replace(source, old, new):
    left, right = source.split(old)
    return left + new + right


registry, runner = [Path(name + ".rs").read_bytes().decode() for name in ("registry", "runner")]


def item(source, start, stop):
    _, after = source.split(start)
    return start + after[:after.index(stop)]


stop = item(registry, "    pub async fn stop(self:", "\n    }")
commands = item(runner, "    pub(super) async fn wait_for_commands(", "\n    }")
duration = item(registry, "const STOP_GRACE:", ";") + ";\n" + item(runner, "const STOP_AFTER:", ";") + ";"

snapshot = item(registry, "    fn sessions(&self)", "\n    }")
selector = item(snapshot, ".filter_map(", ")").removeprefix(".filter_map(")
entry = item(runner, "pub(super) enum Entry {", "impl Registry {")
choose = item(commands, "match entry {", ")\n            .collect();")
predicate = item(commands, "done.wait_for(", ").await;").removeprefix("done.wait_for(")
timeout = item(commands, "tokio::time::timeout(", ", async {")
gate = item(registry, "    pub(crate) fn is_stopping(", "\n    }")
routine_source = item(registry, "    async fn park_if(", "\n    }")
routine = routine_source.split("        let _one_at_a_time = park_lock.lock().await;")[1]
routine = replace(routine, "session.lock().unwrap().unparked.is_some()", "dirty")
routine = replace(routine, "self.park_locked(session).await;", "return true;")
child = item(runner, "        let stop = self.", ";")
worker = item(stop, "            let registry = self.clone();", "\n        }")
gone = item(worker, "(s.id.clone(), ", ")\n").removeprefix("(s.id.clone(), ")
decision = worker.split("                };\n")[1].split("\n            });")[0]
park = decision
park = replace(park, "park::remove(&registry.sessions_dir(), &id);", "Action::Remove")
park = replace(park, "registry.park_locked(&session).await;", "Action::Park")
ending_loop = item(stop, "            let s = session.lock().unwrap();\n            s.close_attachments(", "\n        }")
ending = ending_loop.split("\n", 1)[1]
ending = replace(ending, "s.close_attachments(", "let reason = s.close_attachments(")
ending = replace(ending, "pty::signal(live.pgid, &live.slave_path, ", "return (reason, Some((live.pgid, live.slave_path, ")
ending = replace(ending, ");\n            }", ")));\n            }")
schedule = stop.split("{\n",1)[1]
schedule = replace(schedule, "        let mut parks = tokio::task::JoinSet::new();\n", "")
schedule = replace(schedule, "for session in self.sessions() {\n" + worker + "\n        }", "self.sessions().spawn();")
schedule = replace(schedule, "for session in self.sessions() {\n" + ending_loop + "\n        }", "self.sessions().close_all();")
join = item(schedule, "while parks.join_next().await.", " {}")
again = join.removeprefix("while parks.join_next().await.")
schedule = replace(schedule, join + " {}", "parks.join_next();")
schedule = replace(schedule, "rustix::fs::flock(&self.lock, rustix::fs::FlockOperation::", "flock(self.lock, FlockOperation::")
calls = []
for line in schedule.splitlines():
    call = line.strip().removeprefix("let _ = ").removesuffix(";")
    if call.startswith(("tokio::time::timeout(", "self.wait_for_commands(", "self.launches.wait(")):
        if not call.endswith(".await"):
            raise SystemExit("Expected shutdown await: " + call)
        call = call.removesuffix(".await")
    if call == "self.launches.wait()":
        call = "Call::Wait(" + call + ")"
    calls.append("        out.push_back(" + call.replace("tokio::time::", "") + ");")
program = """
use std::collections::LinkedList;
use proto::ClosedReason;
use std::time::Duration;
""" + duration + """

#[derive(Clone,Copy)]
enum Target { Launches, Commands, Attachments, Server, Connections, Lock }
enum FlockOperation { Unlock, NonBlockingLockExclusive }
enum Call {
    Close(Target), Cancel(Target), Wait(Target), Timeout(Duration,Target),
    Spawn, Join, CloseAll, Flock(Target,FlockOperation),
}
struct Tracker { target: Target, closed: bool }
impl Tracker {
    fn close(&self) -> Call { Call::Close(self.target) }
    fn is_closed(&self) -> bool { self.closed }
    fn wait(&self) -> Target { self.target }
}
struct Token { target: Target, cancelled: bool }
impl Token {
    fn cancel(&self) -> Call { Call::Cancel(self.target) }
    fn child_token(&self) -> bool { self.cancelled }
}
struct JoinSet;
impl JoinSet {
    fn join_next(&self) -> Call { Call::Join }
}
struct Snapshot;
impl Snapshot {
    fn spawn(&self) -> Call { Call::Spawn }
    fn close_all(&self) -> Call { Call::CloseAll }
}
fn timeout(duration:Duration, target:Target) -> Call { Call::Timeout(duration,target) }
fn flock(target:Target, operation:FlockOperation) -> Call { Call::Flock(target,operation) }
struct Registry {
    launches: Tracker,
    stop_commands: Token,
    attachments: Tracker,
    shutdown: Token,
    connections: Tracker,
    lock: Target,
}
impl Registry {
    fn sessions(&self) -> Snapshot { Snapshot }
    fn wait_for_commands(&self) -> Call {
        """ + timeout.replace("tokio::time::", "").replace("super::", "") + """, Target::Commands)
    }
    fn stop(&self, out: &mut LinkedList<Call>) {
        let parks = JoinSet;
""" + "\n".join(calls) + """
    }
""" + gate + """
    }
    fn routine(&self, changed:bool, dirty:bool) -> bool {
""" + routine + """
        false
    }
    fn child(&self) -> bool {
""" + child + """;
        stop
    }
}
type Shared = u64;
type Completion = ();
type CancellationToken = ();
mod watch { pub struct Receiver<T> { pub key:u64, pub at:T }
    impl<T> Receiver<T> {
        pub fn clone(&self) -> u64 { self.key }
    }
}
mod runner {
    use super::{Shared,Completion,CancellationToken,watch};
""" + entry + """
}
use runner::Entry;
fn watch_key(entry: &Entry) -> Option<u64> {
    """ + choose + """
}
fn screen_key(entry: &Entry) -> Option<u64> {
    """ + selector + """(entry).cloned()
}
fn matches(value: &Option<Completion>) -> bool { """ + predicate + """(value) }
fn again(next: Option<Result<(),()>>) -> bool { next.""" + again + """ }
struct Session;
struct Live { pgid:u64, slave_path:u64 }
impl Session {
    fn gone(&self) -> bool { unreachable!() }
    fn running(&self) -> Result<Live,()> { unreachable!() }
    fn close_attachments(&self, reason:ClosedReason) -> ClosedReason { reason }
}
enum Action { Remove, Park }
fn worker(s:&Session) -> Action {
    let gone = """ + gone + """;
""" + park + """
}
enum Signal { HUP, TERM, KILL }
fn ending(s:&Session) -> (ClosedReason,Option<(u64,u64,Signal)>) {
""" + ending + """
    (reason, None)
}
"""
context = "\0".join((
    replace(snapshot, selector, "@project"),
    replace(replace(replace(commands, choose, "@select"), predicate, "@ready"), timeout, "@timeout"),
    replace(replace(worker, decision, "@work"), gone, "@gone"),
    item(registry, "    fn prepare(", "    fn terminal("),
    item(registry, "    pub fn create(", "    fn prepare("),
    replace(item(runner, "    pub(crate) fn run(", "    pub(super) fn retire("), child, "@token"),
    item(registry, "        let registry = Arc::new(Registry {", "        for loaded in"),
))
digest = sha256(context.encode()).hexdigest()
if digest != "85a1ca597a173e02cfb566cd5ac1afb177507b4d1af2aa0cb09b4ba811da24be":
    raise SystemExit("Review shutdown locks, snapshots, task and timeout scopes: " + digest)
Path("shutdown.rs").write_text(program)
