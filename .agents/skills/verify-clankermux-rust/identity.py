from hashlib import sha256
from pathlib import Path

source = Path("registry.rs").read_bytes()
if sha256(source).hexdigest() != "080a46c1761c7cadb7eddfe8e205edda90f3854c583bf323f0c8b12965d4c645":
    raise SystemExit("Review both UUID sources, terminal construction and restored session insertion")

registry = source.decode()


def span(start, stop):
    _, tail = registry.split(start)
    return start + tail[:tail.index(stop)]


def draw(field):
    return field.replace("uuid::Uuid::new_v4().to_string()", "supplied")


epoch = span("let registry = Arc::new(Registry {", "            state:")
epoch = draw(epoch.removeprefix("let registry = Arc::new(").replace("            config,\n", ""))
launch = draw(span("            Launch {", "                argv,"))
terminal = span("        let session = Session {", "            label,")
bind = span("        let Launch {", "            argv,")
shared = span("            Terminal {", "                master,")
load = span("        let mut session = Session {", "            label:")
restore = span("    fn restore(", "    pub async fn park(")
insert = restore[restore.index("        self.state.lock().unwrap().sessions.insert("):restore.index("        if !dropped")]
insert = insert.replace("self.state.lock().unwrap().sessions", "sessions")
info = span("        let info = file.session;", "\n")
store = "Arc::new(Mutex::new(session))"
Path("identity.rs").write_text("""
use std::collections::BTreeMap;

struct Registry { incarnation: String }
struct Launch { id: String }
struct Session { id: String }
struct Terminal { session: Session }
struct ParkFile { session: Session }
mod runner {
    pub enum Entry { Standalone(super::Session) }
}

fn boot(supplied: String) -> Registry {
    """ + epoch + """    }
}

fn issue(supplied: String) -> Launch {
""" + launch + """    }
}

fn terminal(launch: Launch) -> Terminal {
""" + bind + """        } = launch;
""" + terminal + """        };
""" + shared.replace(store, "session") + """        }
}

fn install(file: ParkFile, sessions: &mut BTreeMap<String, runner::Entry>) {
""" + info + "\n" + load.replace("let mut session", "let session") + """        };
""" + insert.replace("Slot::new(" + store + ")", "session") + """}
""")
