from hashlib import sha256
from pathlib import Path
import re

import park_if


sources = tuple(
    Path(f"{name}.rs").read_text() for name in ("registry", "session", "attach", "control")
)
registry, session, _, control = sources
regions = {src: [] for src in sources}


def span(src, pattern, *projections):
    match, = re.finditer(pattern, src, re.M | re.S)
    index = match.lastindex or 0
    regions[src].append(match.span(index))
    part = match[index]
    for old, new in projections:
        if part.count(old) != 1:
            raise SystemExit(f"Review parking observation at {old!r}")
        part = part.replace(old, new)
    return part


timing = span(registry, r"^pub struct ParkTiming .*?^impl ParkTiming \{.*?^\}")
changes = span(session, r"^pub struct Unparked .*?^impl Unparked \{.*?^\}")
fields = span(session, r"^    pub unparked: .*?^    pub parked_at: [^\n]+")
initial = span(session, r"^            unparked: .*?^            parked_at: [^\n]+")
creation = span(registry, r"^            unparked: [^\n]+")
touch = span(session, r"^    pub fn touch\(.*?^    \}",
             ("(&mut self) {\n        let now = Instant::now();", "(&mut self, now: Instant) -> bool {"),
             ("self.park_due.notify_one();", "return true;"),
             ("\n    }", "\n        false\n    }"))
poll = span(registry, r"^                if s.status\(\) [!=]= Status::Running \{.*?^            drop\(\(registry, shared\)\);",
            ("s.status()", "status"),
            ("return;", "return Poll::Stop;"),
            ("registry.config.park", "timing"),
            ("None => break,", "None => return Poll::Wait,"),
            ("Instant::now()", "now"),
            ("registry.park_if(&shared, ", "return Poll::Request("),
            (").await;\n                break;", ");"),
            ("drop((registry, shared));", "Poll::Sleep(deadline)"))
interval = span(registry, r"^        let period = registry.config.park[^\n]+",
                ("registry.config.park", "p"))
changed_only = span(registry, r"^        self.park_if\(session, ([^\n]+)\).await;")
period = span(registry, r"^                    let running = session.lock.*?^                    \}",
              ("session.lock().unwrap().status()", "status"),
              ("registry.park(&session).await;", "return true;"))
routine = span(registry, r"^    async fn park_if\(.*?\n(?=    \})")
recheck, gate = park_if.project(routine, "stopping", "s.unparked.is_none()")
label = span(control, r"^        s.label = p.label;\n        \(\(\), ([^,\n]+), Some\(s.to_proto\(false\)\)\)")
ack = span(control, r"^        let changed = !?ids[^\n]+")
edit = span(registry, r"^    pub\(crate\) fn edit_metadata.*?^        let mut s = session.lock\(\).unwrap\(\);\n(.*?^        let park_now = [^\n]+)",
            ("self.is_stopping()", "stopping"),
            ('return Err(internal("server stopping"));', "return (invoked, None);"),
            ("let (result, changed, summary) = edit(&mut s);", "invoked = true;\n        let (result, changed) = callback;"),
            ("s.gone()", "gone"), ("s.touch()", "s.touch(now)"), ("s.status()", "status"))
dispatch = span(registry, r"^            if park_now \{.*?^            \}",
                ("let session = session.clone();", ""),
                ("let registry = self.clone();", ""),
                ("tokio::spawn(async move { registry.park_if(&session, ", "return (invoked, Some((result, Some("),
                (").await });", "))));"))
rewrite_pattern = r"^                    if let (?:Err|Ok)\(error\) = blocking\(\|\| park::rewrite_metadata.*?^                    \}"
rewrite_call = span(registry, rewrite_pattern)
begin = span(registry, r"^            let changed = s.unparked.*?^            s.id.clone\(\)",
             ("s.managed", "managed"), ("s.parked()", "snapshot_path"),
             ("parked.snapshot_path.clone()", "parked.clone()"),
             ("s.label.clone()", "label.clone()"), ("s.records.all()", "records"),
             ("drop(s);\n" + rewrite_call, "return Plan::Rewrite(path, label, records);"),
             ("return;\n            }\n            if let", "return Plan::Skip;\n            }\n            if let"),
             ("return;", "return Plan::Skip;"), ("Instant::now()", "now"), ("s.id.clone()", "Plan::Capture(id.clone())"))
rewrite = span(registry, rewrite_pattern,
               ("blocking(|| park::rewrite_metadata(&path, label, records))", "result"),
               ("session.lock().unwrap().touch()", "s.touch(now)"),
               ('tracing::warn!(path = %path.display(), %error, "metadata not saved");', "return true;"))
capture = span(registry, r"^        let result = match taken \{.*?^        \};\n        if !?session.lock.*?^        \} else if.*?^        \}",
               ("Ok(None) => return,", "Ok(None) => return Finish::Skip,"),
               ("let mut s = session.lock().unwrap();", ""),
               ("at.as_millisecond()", "millis"),
               ("blocking(|| park::write(&self.sessions_dir(), &file, generation, &bytes))\n                    .map_err(|e| e.to_string())",
                "requests = Some((file, generation, bytes));\n                write"),
               ("Err(err) => Err(err.to_string())", "Err(err) => Err(err)"),
               ("session.lock().unwrap().gone()", "gone"),
               ("park::remove(&self.sessions_dir(), &id);", "return Finish::Remove(requests);"),
               ('tracing::warn!(session = id, error, "park failed; previous files kept");',
                "return Finish::Warn(requests, error);"))
generation = span(session, r"^    pub last_generation: [^\n]+")
start_generation = span(session, r"^            last_generation: [^\n]+")

context = sha256()
for src, slices in regions.items():
    end = 0
    for start, stop in sorted(slices):
        if start >= end:
            context.update(src[end:start].encode() + b"\0")
            end = stop
    context.update(src[end:].encode() + b"\0")
if context.hexdigest() != "3def4236357acd95a38af904b0e9f07f8b7b380989bcc8a29bf263abcef247fc":
    raise SystemExit("Review save timing, capture and metadata callers and projections: " + context.hexdigest())

Path("parking.rs").write_text(f"""
use std::time::Duration;
use tokio::time::Instant;
use proto::Status;

{timing}
#[derive(Clone, Copy)]
{changes}

struct Session {{
{fields}
}}

impl Session {{
    fn blank() -> Self {{
        Self {{
{initial}
        }}
    }}

    fn created(created: Instant) -> Self {{
        Self {{
{creation}
            ..Self::blank()
        }}
    }}

{touch}
}}

enum Poll {{ Stop, Wait, Sleep(Instant), Request(bool) }}

fn poll(s: &Session, status: Status, timing: ParkTiming, now: Instant) -> Poll {{
    let deadline = {{
{poll}
}}

fn interval(p: ParkTiming) -> Duration {{
{interval}
    period
}}

fn changed_only() -> bool {{ {changed_only} }}

fn periodic(status: Status) -> bool {{
{period}
    false
}}

fn admit(s: &Session, stopping: bool, changed: bool) -> bool {{
{recheck}
    true
}}

{park_if.identity}
fn park_if(s: &Session, stopping: bool, changed: bool, marked: bool, key: String,
    session: &u64, lookup: impl FnOnce(&String) -> Result<u64, ()>) -> Option<u64> {{
{gate}
}}

fn label_changed() -> bool {{ {label} }}
fn ack_changed(ids: &[String]) -> bool {{
{ack}
    changed
}}

fn edit<T>(s: &mut Session, stopping: bool, callback: (T, bool), gone: bool, status: Status,
    now: Instant) -> (bool, Option<(T, Option<bool>)>) {{
    let mut invoked = false;
{edit}
{dispatch}
    (invoked, Some((result, None)))
}}

enum Plan<R> {{ Skip, Rewrite(std::path::PathBuf, String, R), Capture(String) }}

fn begin<R>(s: &mut Session, managed: bool, snapshot_path: Option<std::path::PathBuf>, label: String,
    records: R, id: String, now: Instant) -> Plan<R> {{
{begin}
}}

fn rewritten(s: &mut Session, result: Result<(), ()>, now: Instant) -> bool {{
{rewrite.replace("(error)", "(_)")}
    false
}}

struct Generation {{
{generation}
}}

fn initial() -> Generation {{
    Generation {{
{start_generation}
    }}
}}

type Write<B,F> = Option<(F, u64, B)>;
enum Finish<B,F> {{ Skip, Remove(Write<B,F>), Warn(Write<B,F>, u64), Done(Write<B,F>) }}

fn captured<B,F>(s: &mut Generation, taken: Result<Option<(B, F)>, u64>,
    millis: i64, write: Result<(), u64>, gone: bool) -> Finish<B,F> {{
    let mut requests = None;
{capture}
    Finish::Done(requests)
}}
""")