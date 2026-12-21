from hashlib import sha256
from pathlib import Path
import re

source = Path("server-connection.rs").read_text()
context = source


def take(pattern):
    global context
    match, = re.finditer(pattern, source, re.M | re.S)
    part = match.group()
    context = context.replace(part, "", 1)
    return match.group(1) if match.lastindex else part


water = take(r"^pub const HIGH_WATER: .*?;$")
outgoing = take(r"^struct Outgoing \{.*?^}$")
maximum = take(r"^    max_frame: usize,$")
queued = take(r"^        queued: Arc::new\(AtomicUsize::new\((.*?)\)\),$")
initial = take(r"^        max_frame: proto::cap\([^\n]+\),$")
closing = take(r"^        closing: Arc::new\(AtomicBool::new\((.*?)\)\),$")
send = take(r"^    pub fn send\(&self, frame: .*?^    }$")
last = take(r"^    pub fn send_last\(&self, frame: .*?^    }$")
closed = take(r"^    pub fn is_closed\(&self\).*?^    }$")
paused = take(r"^    pub fn over_high_water\(&self\).*?^    }$")
recheck = take(r"^            if [^\n]*self\.over_high_water\(\) \{.*?^            }$")
receive = take(r"^            next = rx\.recv\(\) => match next \{(.*?)^            },$")
flush = take(r"^    let mut flush = .*?;$")
overflow = take(r"^                flush = .*?;$")
shutdown = take(r"^    if flush \{.*?^    write_task\.abort\(\);$")
write = take(r"^        let len = frame\.len\(\);.*?^        }(?=\n    }\n    let _ = socket.finish)")
if sha256(context.encode()).hexdigest() != "d0b037f28704e2bcce409179b5963ac2adf7cbd68ebe3da2b653d4bd9f23259d":
    raise SystemExit("Review server connection and writer callers outside the observed decisions")


def observe(text, changes):
    end = 0
    parts = []
    for pattern, replacement in changes:
        match, = re.finditer(pattern, text)
        if match.start() < end:
            raise SystemExit(f"Review Writer effect order: {pattern}")
        parts.extend((text[end:match.start()], match.expand(replacement)))
        end = match.end()
    return "".join(parts) + text[end:]


load = (r"self\.closing\.load\(Ordering::Acquire\)", "closing")
submit = (r"self\.tx\.send\((Outgoing \{ .*? \})\)", r"{ trace.attempt = Some(\1); result }")
sending = (r"&self, frame: Vec<u8>", "&self, frame: Vec<u8>, closing: bool, result: Result<(), ()>, trace: &mut Offer")
send = observe(send, [
    sending, load,
    (r"self\.queued\.fetch_add\((.*?), Ordering::AcqRel\)", r"{ trace.debit = Some(\1); self.queued }"),
    (r"self\.closing\.store\((.*?), Ordering::Release\)", r"trace.close = Some(\1)"),
    (r"self\.overflow\.notify_one\(\)", "trace.notify = true"),
    submit,
])
last = observe(last, [
    sending,
    (r"self\.closing\.swap\((.*?), Ordering::AcqRel\)", r"{ trace.close = Some(\1); closing }"),
    submit,
])
closed = observe(closed, [
    (r"&self", "&self, closing: bool, tx_closed: bool"), load,
    (r"self\.tx\.is_closed\(\)", "tx_closed"),
])
paused = observe(paused, [(r"self\.queued\.load\(Ordering::Acquire\)", "self.queued")])
write = observe(write, [
    (r"socket\.send_frame\((.*?)\)\.await", r"{ trace.frame = Some(\1); result }"),
    (r"queued\.fetch_sub\((.*?), Ordering::AcqRel\)", r"{ trace.credit = Some(\1); before }"),
    (r"drained\.notify_waiters\(\)", "trace.wake = true"),
])
shutdown = observe(shutdown, [
    (r"let _ = close_tx\.send\(\(\)\)", "trace.close = true"),
    (r"tokio::time::timeout\(FLUSH_TIMEOUT, &mut write_task\)\s*\.await", "join"),
    (r"write_task\.abort\(\)", "trace.abort = true"),
])

Path("writer.rs").write_text(f"""
{water}
{outgoing}

struct Writer {{
{maximum}
    queued: usize,
}}

fn init(limits: proto::Limits) -> (Writer, bool) {{
    (Writer {{
{initial}
        queued: {queued},
    }}, {closing})
}}

struct Offer {{
    attempt: Option<Outgoing>,
    debit: Option<usize>,
    close: Option<bool>,
    notify: bool,
}}

impl Writer {{
{send}
{last}
{closed}
{paused}
    fn recheck(&self, wait: &mut bool) {{
{recheck}
        *wait = true;
    }}
}}

struct Drain {{
    frame: Option<Vec<u8>>,
    credit: Option<usize>,
    wake: bool,
    more: bool,
    finish: bool,
}}

fn write_queued(before: usize, next: Option<Outgoing>, result: Result<(), ()>, trace: &mut Drain) {{
    loop {{
        let Outgoing {{ frame, last }} = match next {{{receive}        }};
{write}
        trace.more = true;
        return;
    }}
    trace.finish = true;
}}

struct Disconnect {{ close: bool, abort: bool }}

fn disconnect(overflow_selected: bool, join: Result<(), ()>, trace: &mut Disconnect) {{
{flush}
    if overflow_selected {{
{overflow}
    }}
{shutdown}
}}
""")
