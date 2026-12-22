from hashlib import sha256
from pathlib import Path
import re


def span(text, pattern):
    part, = re.findall("^" + pattern + "\n", text, re.M | re.S)
    return part


session = Path("session.rs").read_text()
registry = Path("registry.rs").read_text()


def field(pattern):
    return span(session, r"    pub " + pattern)


blank = field(r"fn blank\(.*?^    }")
output = field(r"fn output\(.*?^    }")
terminal = span(registry, r"    fn terminal\(\n.*?^    }")
context = terminal, blank, output
if sha256("\0".join(context).encode()).hexdigest() != "f951af9ae0a56e9226ee4a4a59fb1064e1c4543705c6f54ba73c924455a47f75":
    raise SystemExit("Review live stream initialization, output control flow and omitted terminal effects")

Path("source.rs").write_text(
    """use crate::stream::Stream;
use proto::{Exit, Limits};
pub struct Parked;
pub struct Live {
"""
    + field(r"stream: Stream,")
    + "}\n"
    + span(session, r"pub enum Body \{.*?^}")
    + "struct Session {\n"
    + field(r"exited_at: [^\n]+")
    + field(r"exit: [^\n]+")
    + field(r"body: Body,")
    + """}
fn create(limits: &Limits) -> Session {
"""
    + span(terminal, r"        let body = Body::Live\(Box::new\(Live \{")
    + span(terminal, r"            stream: [^\n]+")
    + """        }));
        Session {
"""
    + span(terminal, r"            \.\.Session::blank\(limits, body\)")
    + """        }
}
impl Session {
    fn blank(_: &Limits, body: Body) -> Session {
        Session {
"""
    + span(blank, r"            exited_at: [^\n]+")
    + span(blank, r"            exit: [^\n]+")
    + span(blank, r"            body,")
    + """        }
    }
"""
    + span(output, r"    pub fn output\(.*?^        };")
    + span(output, r"        live\.stream\.[^\n]+")
    + """    }
}
"""
)
