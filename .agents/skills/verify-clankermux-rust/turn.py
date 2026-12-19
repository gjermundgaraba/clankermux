from hashlib import sha256
from pathlib import Path
import re

source = Path("attach.rs").read_text()
budget, = re.findall(r"^const PULL_BUDGET: .*;$", source, re.M)
pull, = re.findall(r"^    fn pull\(&mut self\) -> Pull \{\n.*?^    }$", source, re.M | re.S)
setup, = re.findall(r"^            let end = [^;\n]+;\n            let chunk = [^;\n]+;\n", pull, re.M)
body, = re.findall(r"^            loop \{\n(.*?)^            }$", pull, re.M | re.S)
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
if sha256(context.encode()).hexdigest() != "b05394f76792e662eec10c457e3f9a96ea249a5fbb9f612ae984d22aa321cfd9":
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
