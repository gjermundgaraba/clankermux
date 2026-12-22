from hashlib import sha256
from pathlib import Path
import re


def one(source, pattern):
    part, = re.findall(pattern, source, re.M | re.S)
    return part


def cut(source, old, new):
    if source.count(old) != 1:
        raise SystemExit(f"Review batch projection: {old}")
    return source.replace(old, new)


source = Path("attach.rs").read_text()
budget, = re.findall(r"^const PULL_BUDGET: .*;$", source, re.M)
pull, = re.findall(r"^    fn pull\(&mut self\) -> Pull \{\n.*?^    }$", source, re.M | re.S)
setup, = re.findall(r"^            let end = [^;\n]+;\n            let chunk = [^;\n]+;\n", pull, re.M)
loop, body = one(pull, r"^(            loop \{\n(.*?)^            })$")
gap, = re.findall(r"^            let stream = &live\.stream;\n.*?^            }$", pull, re.M | re.S)
context = pull.replace(gap, "", 1).replace(setup, "", 1).replace(body, "", 1)
if sha256(context.encode()).hexdigest() != "75cce10f5df6bb974ba15ad7f246e84eb17c310f8f1ba66800e75f80322b59b5":
    raise SystemExit("Review Task::pull setup, loop boundaries and return path")

Path("budget.rs").write_text(budget + "\n")
Path("turn.rs").write_text(
    "{\n" + setup + "loop {\n{\n" + body
    + "}\nreturn (true, frames, budget, markers);\n}\n(false, frames, budget, markers)\n}\n"
)

projection, = re.findall(r"^    let resume = open\n.*?^        }\);$", source, re.M | re.S)
guard, = re.findall(r"^        if resume\.is_some_and\(.*?^        }$", source, re.M | re.S)
retained, = re.findall(r"^        let retained = .*?;$", source, re.M | re.S)
context = (source.replace(budget, "", 1).replace(pull, "", 1)
           .replace(projection, "", 1).replace(guard, "", 1).replace(retained, "", 1))
if sha256(context.encode()).hexdigest() != "f87a6f6b5e13cb6c28043f11ab70eb2705f963a4e8d24cf9bae6fe84177d6f97":
    raise SystemExit("Review attach.rs outside the budget, OPEN, resume_session and pull projections")
Path("reconnect.rs").write_text(
    """use crate::{Stream, Task};
use proto::{ErrorCode, Open, StreamCursor};

struct Registry {
    incarnation: String,
}

struct Live {
    stream: Stream,
}

struct Session {
    live: Live,
}

impl Session {
    fn cursor(&self) -> StreamCursor {
        let live = &self.live;
        """ + Path("cursor.rs").read_text() + """
    }
}

fn open(registry: &Registry, open: Open, s: &Session) -> Result<Option<StreamCursor>, (ErrorCode, String)> {
""" + projection + "\n" + guard + """
    Ok(resume)
}

fn resume_session(live: &Live, resume: StreamCursor) -> bool {
""" + retained + """
    retained
}

enum Pull { Gap, Continue }

impl Task {
    fn gap(&self, live: &Live) -> Pull {
""" + gap + """
        Pull::Continue
    }
}
"""
)

entry = Path(__file__).with_name("entry.rs").read_text()
header = one(entry, r"^    pub fn pull<.*?^        let stream = source;\n")
header = cut(header, "pub fn pull<", "pub fn batch<")
header = cut(header, "(bool, Vec<Trace>", "(Vec<Trace>")
header = cut(header, "        let stream = source;\n", "")
batch_setup = cut(setup, "stream.offset()", "source.offset()")
peek = """markers
                    .peek()
                    .map_or(end, |m| m.offset)"""
read = """stream
                    .read_slices(self.cursor.offset, limit)
                    .expect("offset within the retained stream")"""
lifted = cut(loop, peek, "batch_next(&mut markers, end)")
lifted = cut(lifted, read, "self.batch_read(source, limit)")
read = cut(read, "stream\n", "source\n")
frames = one(pull, r"^        let mut frames = Vec::new\(\);$")
markers = one(pull, r"^            let mut markers = stream\.markers_after\(self.cursor.marker\)\.peekable\(\);$")
limit = one(pull, r"^            let mut budget = PULL_BUDGET;$")
peeked = one(pull, r"^                (markers.peek\(\).is_some\(\))$")

drive = cut(header, "pub fn batch<", "fn drive<")
drive = cut(drive, "        mut budget: usize,", "        mut budget: usize,\n        end: u64,\n        chunk: usize,")
batch = header.replace("        mut ", "        ")
Path("lifted.rs").write_text(f"""
fn batch_next<'a, I: Iterator<Item = &'a stream::Marker>>(markers: &mut std::iter::Peekable<I>, end: u64) -> u64 {{
    {peek}
}}

impl Task {{
    fn batch_read<'s>(&self, source: &'s Stream, limit: u64) -> (&'s [u8], &'s [u8]) {{
        {read}
    }}

{drive}{lifted}
        (frames, budget, markers)
    }}

{batch}{batch_setup}        self.drive(source, frames, markers, budget, end, chunk)
    }}

    pub fn fresh(&mut self, source: &Stream) -> (Vec<Trace>, usize) {{
{frames.replace("let mut ", "let ")}
        let stream = source;
{batch_setup}{markers}
        let _ = {peeked};
{limit.replace("let mut ", "let ")}
        let (frames, budget, _) = self.drive(stream, frames, markers, budget, end, chunk);
        (frames, budget)
    }}
}}
""")
