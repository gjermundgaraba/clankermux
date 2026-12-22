from hashlib import sha256
from pathlib import Path


def source(name, digest):
    data = Path(name + ".rs").read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"Review {name}.rs closing decisions and callers before updating its digest")
    return data.decode()


def between(text, start, end):
    if text.count(start) != 1:
        raise SystemExit(f"Review ending extraction at {start!r}")
    return text[text.index(start):text.index(end, text.index(start))]


def require(text, expected, context):
    if text.count(expected) != 1:
        raise SystemExit(f"Review {context}: expected exactly one {expected!r}")


s = source("session", "5938ed27660b6323b08f4ac7f937b884c21985370faf6997b301cc69bef96d96")
r = source("registry", "420ac205c7fc3d28a82809cde3a3193a1463193ffbf79efbbb59b23a5234c6cb")
a = source("attach", "8533083d92b0ff0fab390debe6f3a1300248baf7d9193c50801f874376ea8f74")
c = source("control", "bc20b0839d5f95740a0cb590ebf0a267d91644177d63fba29f99a55146a61263")

selectors = between(s, "    pub fn attachments_finished", "\n}\n\npub fn report_coalesced")
selectors = (selectors
             .replace("reason: ClosedReason)", "reason: ClosedReason) -> Vec<Attempt>")
             .replace(");\n    }", ")\n    }")
             .replace("-> bool) {", "-> bool) -> Vec<Attempt> {\n        let mut attempts = Vec::new();")
             .replace("let _ = close.send(", "attempts.push((a.id, close, ")
             .replace("}));", "})));"))

require(s, "pub type Shared = Arc<Mutex<Session>>;", "session guard")
require(s, "pub(crate) exit_publication: Option<Arc<Mutex<()>>>,", "publication handle")
require(s, "exit_publication: None,", "publication initialization")
require(r, "s.exit_publication = Some(publication.clone());", "publication installation")
require(r, "self.remove_after_grace(id, None);", "automatic grace")
require(r, """    pub(crate) fn is_stopping(&self) -> bool {
        self.launches.is_closed()
    }""", "removal admission tracker")
require(r, """    pub fn get(&self, id: &str) -> Result<Shared, Fail> {
        self.state
            .lock()
            .unwrap()
            .terminal(id)
            .cloned()
            .ok_or_else(|| (ErrorCode::NoSuchSession, format!("no session {id}")))
    }""", "removal lookup and state guard release")
require(c, """        Call::Remove(p) => {
            registry.remove(&p.session)?;
            writer.reply(id, proto::Empty {});
        }""", "explicit removal dispatch")

grace = between(r, "    fn remove_after_grace(", "    pub fn remove(")
if grace != """    fn remove_after_grace(self: &Arc<Self>, id: String, publication: Option<Arc<Mutex<()>>>) {
        let registry = self.clone();
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(registry.config.limits.remove_grace)).await;
            let _admission = registry.launches.token();
            if !registry.is_stopping() {
                registry.remove_now(&id, publication);
            }
        });
    }

""":
    raise SystemExit("Review grace: sleep before admission, then stopping check and one same-gate removal")
timeout = between(grace, "tokio::time::sleep(", ").await").removeprefix("tokio::time::sleep(")
delay = between(grace, "            if ", "        });")
delay = (delay.replace("registry.is_stopping()", "stopping")
         .replace("registry.remove_now(&", "return Some(When::Now(").replace(");", "));"))

remove = between(r, "    pub fn remove(self:", "    fn remove_now(")
if remove != """    pub fn remove(self: &Arc<Self>, id: &str) -> Result<(), Fail> {
        let _admission = self.launches.token();
        if self.is_stopping() {
            return Err((ErrorCode::Internal, "server stopping".into()));
        }
        let session = self.get(id)?;
        let (all_finished, publication) = {
            let mut s = session.lock().unwrap();
            if s.status() == Status::Running {
                return Err((ErrorCode::Running, "session is running".into()));
            }
            let all_finished = s.attachments_finished();
            if !all_finished {
                s.removed = true;
                s.close_finished_attachments(ClosedReason::Removed);
            }
            (all_finished, s.exit_publication.clone())
        };
        if all_finished {
            self.remove_now(id, publication);
        } else {
            self.remove_after_grace(id.to_string(), publication);
        }
        Ok(())
    }

""":
    raise SystemExit("Review explicit removal: admission before stopping, lookup, locked status and "
                     "publication clone, release before either same-gate handoff")
for name, count in (("remove_now", 3), ("remove_after_grace", 3), ("exit_publication", 4),
                    ("Call::Remove", 1), ("registry.remove(", 1)):
    if sum(text.count(name) for text in (s, r, a, c)) != count:
        raise SystemExit(f"Review removal callers and gate accesses: expected {count} sites for {name}")
gate = between(remove, "        if self.is_stopping()", "        let session = self.get")
check = between(remove, "        let (all_finished, publication)", "        if all_finished {")
check = (check.replace("            let mut s = session.lock().unwrap();\n", "")
         .replace("s.status()", "s.session.status()")
         .replace("s.attachments_finished()", "s.session.attachments_finished()")
         .replace("s.removed", "s.session.removed")
         .replace("s.close_finished_", "attempts = sweep.close_finished_"))
handoff = between(remove, "        if all_finished {", "        Ok(())")
handoff = (handoff.replace("if all_finished {", "let when = if all_finished {")
           .replace("self.remove_now(id,", "When::Now(id.to_string(),")
           .replace("self.remove_after_grace", "When::AfterGrace")
           .replace(");", ")"))

closed = between(a, "        let _ = self.close.send(", "\n    }")
error = between(a, "            .send(Ending::Error(", "\n            .map_err")
choice = between(a, "        let removed = matches!", "        let session = self.session.clone();")
first = between(a, "            if let End::Frame(ending) = end {", "            self.close.close();")
pending = between(a, "                if let Ending::", "            }\n            self.registry.emit(")
stop = between(between(r, "    pub async fn stop(self:", "        self.attachments.close()"), "            s.close_attachments(", "\n")

reason = between(c, "    if p.reason", "    let session = registry.get(&p.session)")
lookup = between(c, "    let attachment = s", "        .ok_or_else")
failure = between(c, "    let attachment = s", "    if let Some(close) = attachment.close.upgrade()")
missing = between(failure, "ErrorCode::", ",")
detached = between(c, "    if let Some(close) = attachment.close.upgrade()", "    Ok(proto::Empty {})")

Path("closing.rs").write_text(
    """use std::sync::{Arc, Weak};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;
use proto::{Closed, ClosedReason, ErrorCode, Status};

"""
    + between(a, "pub enum Ending {", "pub struct Gone")
    + """struct Attachment {
    id: u64,
    close: Weak<u64>,
    finished: Arc<AtomicBool>,
}

type Attempt = (u64, Arc<u64>, Ending);

enum Body { Live(()), Parked(()) }
struct Session {
    body: Body,
    exited_at: Option<String>,
    removed: bool,
    attached: Vec<Attachment>,
}

impl Session {
"""
    + between(s, "    pub fn status(&self)", "    pub fn running(")
    + selectors.removesuffix("    }")
    + """        attempts
    }
}

struct Locked {
    session: Session,
    exit_publication: Option<u64>,
}

enum When { Now(String, Option<u64>), AfterGrace(String, Option<u64>) }

fn gate(stopping: bool) -> Result<(), (ErrorCode, String)> {
"""
    + gate.replace("self.is_stopping()", "stopping")
    + """    Ok(())
}

fn remove(s: &mut Locked, sweep: &Session, id: &str) -> Result<(When, Vec<Attempt>), (ErrorCode, String)> {
        let mut attempts = Vec::new();
"""
    + check + handoff.rstrip() + """;
        Ok((when, attempts))
}
"""
    + between(a, "enum End {", "enum Pull {")
    + """
fn close() -> Ending {
"""
    + closed.replace("        let _ = self.close.send(", "    ").removesuffix(");") + """
}

fn error(code: ErrorCode, message: String) -> Ending {
"""
    + error.replace("            .send(", "    ").removesuffix(")") + """
}

fn winner(end: End) -> (bool, Option<Ending>) {
"""
    + choice + "        let mut frame = None;\n"
    + first.replace("self.send_ending(", "frame = Some(")
    + """        (removed, frame)
}

fn surplus(ending: Ending) -> Option<Ending> {
    let mut frame = None;
"""
    + pending.replace("self.send_ending(", "frame = Some(")
    + """    frame
}

fn stop(s: &Session) -> Vec<Attempt> {
"""
    + stop.removesuffix(";") + """
}

fn grace(limits: &proto::Limits) -> Duration {
"""
    + "    " + timeout.replace("registry.config.limits.", "limits.") + """
}

fn timer(stopping: bool, id: String, publication: Option<u64>) -> Option<When> {
"""
    + delay + """    None
}

fn reason(p: &proto::DetachParams, limit: u64) -> Result<(), (ErrorCode, String)> {
"""
    + reason.replace("registry.config.limits.text", "limit")
    + """    Ok(())
}

fn lookup(a: &Attachment, p: &proto::DetachParams) -> bool {
"""
    + "    " + lookup.split(".find(|a| ")[1].rstrip().removesuffix(")") + "\n"
    + """}

fn missing() -> ErrorCode {
"""
    + "    " + missing + """
}

fn detached(attachment: &Attachment, message: Option<String>) -> Option<Attempt> {
"""
    + detached.replace("p.reason.as_deref().map(session::printable)", "message")
              .replace("let _ = close.send(", "return Some((attachment.id, close, ")
              .replace("}));", "})));")
    + """    None
}

mod session {
"""
    + between(s, "pub fn printable(", "\n}") + """
}
}
"""
)
