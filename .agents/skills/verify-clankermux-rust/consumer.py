from hashlib import sha256
from pathlib import Path
import re

source = Path("cli-main.rs").read_bytes()
digest = sha256(source).hexdigest()
if digest != "e9628eb9fb70618c48c8ac4161fc5cfcc5fe86b5783face4b9791af2d80650bf":
    raise SystemExit(f"Review events arguments, dispatch and paging: {digest}")

cli = source.decode()


def one(text, pattern):
    match, = re.findall(pattern, text, re.M | re.S)
    return match


def replace(text, old, new):
    before, after = text.split(old)
    return before + new + after


events = one(cli, r"^async fn events\(.*?^}\n")
pages = one(cli, r"^async fn following_pages\(.*?^}\n")
initial = one(cli, r'^async fn all_sessions\(.*?let first = conn.call\("list", (.*?)\).await\?;')
params = one(events, r"^    let params = SubscribeParams \{.*?^    };\n")
action = one(events, r"^    let sessions = match subscribed.sessions \{.*?^    };\n")
diagnostic = one(action, r"^            eprintln!\(.*?^            \);\n")
action = replace(action, diagnostic, "")
action = replace(action, "following_pages(conn, page).await?", "Start::Follow(page)")
action = replace(action, "all_sessions(conn).await?", f"Start::List({initial})")
page = one(pages, r'^        sessions.extend\(page.sessions\);\n.*?^        page = conn.call\("list".*?;\n')
page = replace(page, "return Ok(sessions);", "return (sessions, None);")
more = one(page, r'page = conn.call\("list", (.*?)\).await\?;')
page = replace(page, f'page = conn.call("list", {more}).await?;', f"(sessions, Some({more}))")

Path("consumer.rs").write_text("""use proto::{SubscribeParams, Subscribed, Page, ListParams, Session};

pub struct Welcome { incarnation: String }
pub struct Connection { welcome: Welcome }
pub enum Start { Follow(Page), List(ListParams) }

pub fn ask(conn: &Connection, after: Option<u64>, incarnation: Option<String>) -> SubscribeParams {
""" + params + """    params
}

pub fn start(subscribed: Subscribed) -> Option<Start> {
""" + action + """    sessions
}

pub fn append(mut sessions: Vec<Session>, page: Page) -> (Vec<Session>, Option<ListParams>) {
""" + page + """}
""")
