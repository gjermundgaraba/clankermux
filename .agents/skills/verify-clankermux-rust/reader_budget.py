import re
from hashlib import sha256
from pathlib import Path

src = Path("native.rs").read_text()
error = Path("ghostty-error.rs").read_text()
terminal = Path("terminal.rs").read_text()


def one(pattern, text=src):
    hit, = re.findall(pattern, text, re.M | re.S)
    return hit


def method(name, text=src):
    return one(rf"^    (?:pub )?fn {name}\(.*?^    }}\n", text)


def replace(s, old, new):
    a, b = s.split(old)
    return a + new + b


start = one(r"^            finished: false,\n            declared_scrollback: .*?^            history_pages: [^\n]*")
state = one(r"^    finished: bool,\n    declared_scrollback: .*?^    history_pages: [^\n]*")
step = replace(method("step_next"), "unsafe { sys::ghostty_snapshot_decoder_next(self.raw) }", "self.raw.next()")
step = replace(step, "let after = owner.primary_resident_bytes()", "let after = owner.after")
release = method("restore_scrollback_budget")
begin = method("begin_scrollback_budget")
page = replace(method("next_page"), "let source = self.source();\n        let Some(end) = step_end(&source.data, source.next_record)", "let Some(end) = self.end")
page = replace(page, "self.source_mut().next_record", "self.next_record")
transfer = replace(method("into_terminal"), "mut self", "&mut self")
transfer = replace(transfer, "Terminal<H>", "usize")
ready = method("ready")
ready = ready.split("        unsafe { self.adopt(raw) };\n")[1]
ready = replace(ready, 'Ok(self.terminal.as_mut().expect("adopted"))', 'Ok(())')
ready = "    fn adopted(&mut self) -> Result<()> {\n" + ready
finish = method("finish")
finish = finish.split("        while self.step_next()? {}\n")[1]
finish = "    fn drained(&mut self) -> Result<usize> {\n" + finish
errors = one(r'^#\[derive.*?^}\n', error) + error[error.index("pub type Result<T>"):]
errors, count = re.subn(r"^        (sys::GHOSTTY_[A-Z_]+) =>", r"        r if r == \1 =>", errors, flags=re.M)
if count != 8:
    raise SystemExit("Review Ghostty result codes")
types = one(r"^pub enum Step \{.*?^}\n") + one(r"^#\[derive[^\n]*\npub enum NoTerminal \{.*?^}\n")

calls = "".join(method(name, terminal) for name in (
    "scrollback_max_bytes", "primary_resident_bytes", "set_scrollback_max_bytes"
))
if sha256(calls.encode()).hexdigest() != "42c56f8a852ff226d8e06ac622adf4ac143cc5fb90c5f93e5329496584c5fa5e":
    raise SystemExit("Review the supplied terminal budget observations and setter result")

body = """
use ghostty_vt_sys as sys;
""" + errors + types + """
pub struct Terminal {
    declared: Result<Option<usize>>,
    resident: Result<usize>,
    after: Result<usize>,
    written: Option<usize>,
    status: Result<()>,
}
impl Terminal {
    fn primary_resident_bytes(&self) -> Result<usize> { self.resident }
    fn scrollback_max_bytes(&self) -> Result<Option<usize>> { self.declared }
    fn set_scrollback_max_bytes(&mut self, n: usize) -> Result<()> {
        self.written = Some(n);
        self.status
    }
}
struct Raw {
    outcome: i32,
    called: bool,
}
impl Raw {
    fn next(&mut self) -> i32 {
        self.called = true;
        self.outcome
    }
}
pub struct Decoder {
    raw: Raw,
    next_record: usize,
    end: Option<usize>,
    replaced: bool,
    terminal: Option<usize>,
    original_terminal: Option<Terminal>,
""" + state + """
}
impl Decoder {
    fn initial() -> Self {
        Self {
            raw: Raw { outcome: 0, called: false },
            next_record: 0,
            end: None,
            replaced: false,
            terminal: None,
            original_terminal: None,
""" + start + """
        }
    }
    fn refuse_replaced_terminal(&self) -> Result<()> {
        if self.replaced { return Err(Error::InvalidValue); }
        Ok(())
    }
""" + begin + step + release + page + transfer + ready + finish + "}\n"
Path("reader.rs").write_text(re.sub(r"\b(Error|Step|NoTerminal)\b", r"Reader\1", body))
