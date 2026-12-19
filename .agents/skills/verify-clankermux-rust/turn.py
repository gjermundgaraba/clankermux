from hashlib import sha256
from pathlib import Path
import re

source = Path("attach.rs").read_text()
budget, = re.findall(r"^const PULL_BUDGET: .*;$", source, re.M)
pull, = re.findall(r"^    fn pull\(&mut self\) -> Pull \{\n.*?^    }$", source, re.M | re.S)
setup, = re.findall(r"^            let end = [^;\n]+;\n            let chunk = [^;\n]+;\n", pull, re.M)
body, = re.findall(r"^            loop \{\n(.*?)^            }$", pull, re.M | re.S)
context = pull.replace(setup, "", 1).replace(body, "", 1)
if sha256(context.encode()).hexdigest() != "631bb07c4e6f975cd192bff29a0bc9d7522ef605754012ddb6081b41f729ee15":
    raise SystemExit("Review Task::pull setup, loop boundaries and return path")

Path("budget.rs").write_text(budget + "\n")
Path("turn.rs").write_text(
    "{\n" + setup + "loop {\n{\n" + body
    + "}\nreturn (true, frames, budget, markers);\n}\n(false, frames, budget, markers)\n}\n"
)
