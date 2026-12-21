from hashlib import sha256
from pathlib import Path
import re

control = Path("control.rs").read_text()
registry = Path("registry.rs").read_text()


def one(pattern):
    part, = re.findall(pattern, control, re.M | re.S)
    return part


connection = Path("server-connection.rs").read_text()
session = Path("session.rs").read_text()
disconnect, = re.findall(r"^(    state\.pending\.lock\(\)\.unwrap\(\)\..*?)\n    drop\(state\);", connection, re.M)
initial, = re.findall(r"^            send_chain: (.*?),$", session, re.M)
context = [
    disconnect, initial,
    one(r"^use .*?^pub type Pending = .*?^}\n\nstruct Claim .*?^}\n"),
    one(r"^fn finish\(.*?^fn cancel\(.*?^}\n"),
    one(r"^fn send\(.*?^fn wait\(.*?^}\n"),
]
digest = sha256("\0".join(context).encode()).hexdigest()
if digest != "a8808176cbb1efdebcb743f41d23645df9f1d2ae8d30be5259ce367833a9b28d":
    raise SystemExit("Review pending locks, dispatch, registration, PTY and wait projections: " + digest)


def locked(name):
    return one(r"^fn " + name + r"\(.*?^    let mut pending = pending\.lock\(\)\.unwrap\(\);\n(.*?)^}\n")


alias, = re.findall(r"^pub type Fail = .*?;$", registry, re.M)
if alias != "pub type Fail = (ErrorCode, String);":
    raise SystemExit("Review the pending failure payload: " + alias)

types = one(r"^#\[derive\(Default\)\]\npub struct PendingMap \{.*?^struct Claim \{.*?^}\n")
register = locked("register")
finish = locked("finish").replace("match outcome {", "return Some(match outcome {")
finish = re.sub(r"writer\.reply\((.*?), ([a-z]+)\)", r"(\1, Ok(\2))", finish)
finish = re.sub(r"writer\.reject\((.*?), ([a-z]+)\)", r"(\1, Err(\2))", finish)
finish = finish.replace("        }\n    }\n", "        });\n    }\n    None\n")
cancel = re.sub(
    r"if cancelled \{\n        writer\.reject\(\n            (.*?),\n"
    r"            \((ErrorCode::\w+), format!\([^\n]+\n        \);\n    }\n    (proto::Cancelled \{.*?\})",
    r"let rejection = if cancelled { Some((\1, \2)) } else { None };\n    (rejection, \3)",
    locked("cancel"),
)
caller = one(r"^        Call::Cancel\(p\) => writer\.reply\((.*?), cancel\(writer, pending, id, &p\)\),")
follow_id = one(r"^            spawn_wait\(pending, writer, register\(pending, (.*?)\), async move \{")
wait_id = one(r"^    let claim = register\(pending, (.*?)\);")

facts = one(r"^    (let facts = match p\.wait \{.*?^    };)")
facts = facts.replace("p.wait", "wait").replace("Facts::new(w.until)", "w.until")
armed = one(r"^    (let armed = facts\.map\(.*?^    \}\);)")
armed = armed.replace("Waiter::for_send(facts, &s)", "facts")
armed = armed.replace("timeout.map(Duration::from_millis)", "timeout.map(|n| Duration::from_millis(n))")
answer = one(r"^        (let answer = move \|waited\| Sent \{.*?^        };)")
admit, target = one(
    r"^(    s\.queue_input\(bytes, Some\(done\)\)\?;\n"
    r"    let claim = armed\.as_ref\(\)\.map\(\|_\| register\(pending, ([^)]+)\)\);\n)")
admit = admit.replace("s.queue_input(bytes, Some(done))", "queued")
admit = admit.replace("register(pending, " + target + ")", target)
written = one(
    r"^(        if written\.await\.is_err\(\) \{.*?        spawn_wait\(&pending, &writer, claim, async move \{\n"
    r"            wait::run\(&shared, waiter, timeout\)\.await\.map\(answer\)\n        }\);)\n")
internal, = re.findall(r"pub fn internal\(.*?\n    \((ErrorCode::\w+), err\.to_string\(\)\)", registry)
written = written.replace("written.await", "written").replace('internal("the PTY refused the bytes")', internal)
written = written.replace("match claim {", "return match claim {")
written = written.replace("finish(&pending, &writer, &claim, Err::<Sent, _>(fail))", "Progress::Finish(claim, fail)")
written = written.replace("writer.reject(id, fail)", "Progress::Reject(id, fail)")
written = written.replace("            }\n            return;", "            };")
written = written.replace("writer.reply(id, Sent { at, wait: None });\n            return;", "return Progress::Reply(id, at);")
written = re.sub(
    r"let answer = move .*?spawn_wait\(&pending, &writer, (.*?), async move \{\n"
    r"            wait::run\(&shared, (.*?), (.*?)\)\.await\.map\(answer\)\n        }\);",
    r"Progress::Spawn(\1, \2, \3, at)", written, flags=re.S)

take = one(r"^(    let previous = s\.send_chain\.take\(\);)")
store = one(r"^(    s\.send_chain = Some\()tokio::spawn\(async move \{")
pred = one(r"^(        if let Some\(previous\) = previous \{\n            let _ = previous.await;\n        \})")
pred = pred.replace("let _ = previous.await;", "return Some(previous);")
inspect = one(
    r"^        Call::Inspect\(p\) => \{\n            let session = registry.get\(&p.session\)\?;\n"
    r"            let out = session.lock\(\).unwrap\(\).to_proto\(true\);\n            writer.reply\(([^\n]+)\);")
disconnect = disconnect.replace("state.pending.lock().unwrap()", "pending")

pending_init, = re.findall(r"^        pending: (.*?),$", connection, re.M)
blank = pending_init.replace("control::Pending", "PendingMap")

gate = Path("gate.rs")
gate.write_text(gate.read_text() + f"""
use tokio::sync::oneshot;

{types}
fn fresh() -> PendingMap {{ {blank} }}

fn disconnect(pending: &mut PendingMap) {{
{disconnect}
}}

struct Chain<T> {{ send_chain: Option<T> }}

fn first<T>() -> Chain<T> {{ Chain {{ send_chain: {initial} }} }}

fn schedule<T>(s: &mut Chain<T>, task: T) -> Option<T> {{
{take}
{store}task);
{pred}
    None
}}

fn inspected<T>(id:i64, out:T)->(i64,T) {{
    ({inspect})
}}

fn register(pending: &mut PendingMap, id: i64, stop_tx: oneshot::Sender<()>, stop: oneshot::Receiver<()>) -> (Claim, oneshot::Receiver<()>) {{
{register}}}

fn follow_ticket(pending: &mut PendingMap, id: i64, tx: oneshot::Sender<()>, stop: oneshot::Receiver<()>) -> (Claim, oneshot::Receiver<()>) {{
    register(pending, {follow_id}, tx, stop)
}}

fn wait_ticket(pending: &mut PendingMap, id: i64, tx: oneshot::Sender<()>, stop: oneshot::Receiver<()>) -> (Claim, oneshot::Receiver<()>) {{
    register(pending, {wait_id}, tx, stop)
}}

{alias}

fn finish_detail<T, E>(pending: &mut PendingMap, claim: &Claim, outcome: Result<T, E>)
    -> Option<(i64, Result<T, E>)> {{
{finish}}}

fn finish<T>(pending: &mut PendingMap, claim: &Claim, outcome: Result<T, ErrorCode>)
    -> Option<(i64, Result<T, ErrorCode>)> {{
    finish_detail(pending, claim, outcome)
}}

fn finished<T>(pending: &mut PendingMap, claim: &Claim, outcome: Result<T, Fail>)
    -> Option<(i64, Result<T, Fail>)> {{
    finish_detail(pending, claim, outcome)
}}

fn cancel(pending: &mut PendingMap, p: &proto::CancelParams)
    -> (Option<(i64, ErrorCode)>, proto::Cancelled) {{
{cancel}}}

fn cancelling(pending: &mut PendingMap, id: i64, p: proto::CancelParams)
    -> (i64, (Option<(i64, ErrorCode)>, proto::Cancelled)) {{
    ({caller}, cancel(pending, &p))
}}

struct Required<T> {{ until: Result<T, ErrorCode>, timeout_ms: Option<u64> }}

fn arm_send<T>(wait: Option<Required<T>>) -> Result<Option<(T, Option<Duration>)>, ErrorCode> {{
    {facts}
    {armed}
    Ok(armed)
}}

fn after_queue<T>(id: i64, armed: Option<T>, queued: Result<(), ErrorCode>) -> Result<Option<i64>, ErrorCode> {{
{admit}    Ok(claim)
}}

enum Progress<W, T, C> {{
    Finish(Claim, ErrorCode),
    Reject(i64, ErrorCode),
    Reply(i64, C),
    Spawn((Claim, oneshot::Receiver<()>), W, T, C),
}}

fn after_write<W, T, C>(id: i64, at: C, armed: Option<(W, T)>, claim: Option<(Claim, oneshot::Receiver<()>)>,
                       written: Result<(), ()>) -> Progress<W, T, C> {{
{written}
}}

struct Sent<C, T> {{ at: C, wait: Option<T> }}

fn sent<C, T>(at: C, out: Result<T, ErrorCode>) -> Result<Sent<C, T>, ErrorCode> {{
        {answer}
        out.map(answer)
}}
""")

pending_type = one(r"^pub type Pending = (.*?);$").replace("PendingMap", "u64")
dispatch_ref, = re.findall(
    r"control::dispatch\(\n            &self.registry,\n            &self.writer,\n"
    r"            (.*?),\n", connection)
clear_lock, = re.findall(r"^    (state\..*?\.lock\(\)\.unwrap\(\))\.clear\(\);$", connection, re.M)
register_lock, finish_lock, cancel_lock = (
    one(r"^fn " + name + r"\(.*?^    let mut pending = ([^;]+);$")
    for name in ("register", "finish", "cancel")
)
wait_ref = one(r"Call::Wait\(p\) => wait\(registry, writer, ([^,]+), id, p\)")
send_ref = one(r"Call::Send\(p\) => send\(registry, writer, ([^,]+), id, p\)")
cancel_ref = one(r"cancel\(writer, ([^,]+), id, &p\)")
follow_spawn, follow_register = one(r"^            spawn_wait\(([^,]+), writer, register\(([^,]+), id\)")
wait_register, wait_spawn = one(r"^    let claim = register\(([^,]+), id\);\n    spawn_wait\(([^,]+), writer, claim,")
worker_clone = one(r"^    let \(pending, writer\) = \((.*?), writer.clone\(\)\);")
worker_finish = one(r"^        finish\(([^,]+), &writer, &claim, outcome\);")
send_register = one(r"^    let claim = armed\.as_ref\(\)\.map\(\|_\| register\(([^,]+), id\)\);")
send_clone = one(r"^    let \(writer, pending\) = \(writer.clone\(\), (.*?)\);")
send_finish = one(r"Some\(\(claim, _\)\) => finish\(([^,]+), &writer, &claim,")
send_spawn = one(r"^        spawn_wait\(([^,]+), &writer, claim,")

gate.write_text(gate.read_text() + f"""
mod owners {{
    use std::sync::{{Arc, Mutex}};
    type Pending = {pending_type};

    pub struct Endpoint {{ pending: Pending }}

    fn register(pending: &Pending) -> u64 {{ *{register_lock} }}
    fn finish(pending: &Pending) -> u64 {{ *{finish_lock} }}
    fn cancel(pending: &Pending) -> u64 {{ *{cancel_lock} }}

    fn spawn_wait(pending: &Pending) -> u64 {{
        let pending = {worker_clone};
        finish({worker_finish})
    }}

    fn wait(pending: &Pending) -> (u64, u64) {{
        let claim = register({wait_register});
        (claim, spawn_wait({wait_spawn}))
    }}

    fn send(pending: &Pending) -> (u64, u64, u64) {{
        let claim = register({send_register});
        let pending = {send_clone};
        (claim, finish({send_finish}), spawn_wait({send_spawn}))
    }}

    pub fn disconnect(state: &Endpoint) -> u64 {{ *{clear_lock} }}

    impl Endpoint {{
        pub fn readers(&self) -> ((u64, u64), (u64, u64)) {{
            let pending = {dispatch_ref};
            (wait({wait_ref}), (register({follow_register}), spawn_wait({follow_spawn})))
        }}

        pub fn armed(&self) -> (u64, u64, u64) {{
            let pending = {dispatch_ref};
            send({send_ref})
        }}

        pub fn cancel(&self) -> u64 {{
            let pending = {dispatch_ref};
            cancel({cancel_ref})
        }}
    }}
}}
""")
