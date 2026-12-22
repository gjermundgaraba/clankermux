from hashlib import sha256
from pathlib import Path


def between(text, start, stop):
    _, after = text.split(start)
    return start + after[:after.index(stop)]


def change(text, old, new):
    left, right = text.split(old)
    return left + new + right


session, registry, runner = (
    Path(name + ".rs").read_bytes().decode() for name in ("session", "registry", "runner")
)
clock = between(session, "pub fn now()", "\n}") + "\n}"
blank = between(session, "    pub fn blank(", "\n    }")
end = between(session, "    pub(crate) fn end(", "\n    }")
terminal = between(registry, "    fn terminal(\n", "\n    }")
wait = between(runner, "    pub(super) async fn wait(", "\n    }")
digest = sha256("\0".join((clock, blank, end, terminal, wait)).encode()).hexdigest()
if digest != "be371580af0b048045eb7485c998a0f0d461d01fa0b5ab34016f74b78c808b3d":
    raise SystemExit(f"Review terminal, blank, end, now and Output::wait: {digest}")

Path("observed.rs").write_text(clock + "\n")
clock = change(clock, "fn now()", "fn now(wall: jiff::Timestamp)")
clock = change(clock, "jiff::Timestamp::now()", "wall")
Path("sample.rs").write_text(clock + "\n")
leader = between(runner, "    let leader = Pid::from_raw(", "\n")
pid = between(terminal, "let pid = child.id()", "\n")
active = between(terminal, "pid: Some(", "            term,")
create = between(terminal, "created_at:", "\n")
empty = between(blank, "exited_at:", "            wake:").replace("            ", "        ")
empty = change(empty, "        exit_publication: None,\n", "")
clear = between(wait, "session.lock().unwrap().live_mut().unwrap().pid", "\n")
clear = change(clear, "session.lock().unwrap().live_mut().unwrap()", "live")
finish = between(end, "self.exited_at =", "        let live =")
Path("child.rs").write_text("""use proto::Exit;
use rustix::process::Pid;
use tokio::process::Child;

pub fn leader(child: &Child) -> Pid {
""" + leader + """
    leader
}

""" + clock + """

pub struct Live {
    pub pid: Option<u32>,
    pub pgid: u32,
}

pub struct Session {
    pub live: Live,
    pub created_at: String,
    pub exited_at: Option<String>,
    pub exit: Option<Exit>,
}

pub fn start(child: &Child, wall: jiff::Timestamp) -> Session {
    """ + pid + """
    Session {
        live: Live {
            """ + active + """        },
        """ + change(create, "now()", "now(wall)") + """
        """ + empty + """    }
}

pub fn clear(live: &mut Live) {
    """ + clear + """
}

impl Session {
    pub fn finish(&mut self, exit: Exit, wall: jiff::Timestamp) {
        """ + change(finish, "now()", "now(wall)") + """    }
}
""")
