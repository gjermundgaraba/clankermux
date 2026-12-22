from hashlib import sha256
from pathlib import Path
import re


def span(source, first, stop):
    start = source.index("\n" + first) + 1
    end = source.index("\n" + stop, start) + 1
    return source[start:end]


def line(source, prefix):
    found, = (s for s in source.splitlines(keepends=True) if s.startswith(prefix))
    return found


def guard(source, parts, digest, label):
    for part in parts:
        if source.count(part) != 1:
            raise SystemExit(f"Expected one {label} span: {part}")
        source = source.replace(part, "", 1)
    value = sha256(source.encode()).hexdigest()
    if value != digest:
        raise SystemExit(f"Review {label} context before updating its digest: {value}")


commands = Path("commands.rs").read_text()
guard(commands, [], "00f699e670a2e3fc88a66925735c512cad1503b92a614b2bf64d187a4d2728e3", "command writers")
production, _ = commands.split("#[cfg(test)]")
_, body = production.split("use proto::Command;\n")
observers, _ = body.split("    pub fn apply(")
Path("history.rs").write_text("use proto::Command;\nuse std::collections::VecDeque;\n"
                              + observers + "}\n")

predicate = "c.end.is_none() && c.output.is_none()"
before, after = production.split(".filter(|c| " + predicate + ")")
lifted = (before + ".filter(|c| waiting(c))" + after
          + "fn waiting(c: &Command) -> bool { " + predicate + " }\n")

terminal = Path("terminal.rs").read_text()
kinds, = re.findall(r"^#\[derive\([^\n]*\)\]\npub enum SemanticPrompt \{.*?pub enum PromptKind \{.*?^}\n",
                    terminal, re.M | re.S)
guard(terminal, [kinds], "8b288bd05807270b4718bfd96306f853333c5803a24a428e0815f389593bb5e3", "semantic callbacks")

stream = Path("stream.rs").read_text()
storage = (line(stream, "pub struct Stream {") + line(stream, "    start: u64,")
           + "}\nimpl Stream {\n" + span(stream, "    pub fn retained_start(", "    pub fn latest_seq(") + "}\n")

session = Path("session.rs").read_text()
fields = [line(session, prefix) for prefix in (
    "    pub id: String,", "    pub events:", "    pub body:", "    pub commands:", "    pub commands_limit:")]
live = [line(session, prefix) for prefix in ("    pub stream:", "    pub prompts:")]
effects = span(session, "    pub offset: u64,", "    pub held:")
body = span(session, "pub enum Body {", "#[must_use]\npub(crate) struct Drain<'a> {")
notices = span(session, "    PromptStart(PromptKind),", "    Bell,")
handlers = span(session, "    fn semantic_prompt(", "    fn bell(")
limit = line(session, "const PROMPTS:")
prompt = span(session, "    fn prompt_started(", "        changed |= self.drop_transient_records(")
mark = span(session, "    fn mark(", "    fn drop_transient_records(")
arms = span(session, "                Notice::PromptStart(prompt) =>", "                Notice::Bell =>")
event = span(session, "            let event = match notice {", "                Notice::Report(")
push = span(session, "            };\n            self.events.push(event);", "        }")
guard(session, [*fields, *live, effects, body, notices, handlers, limit, prompt, mark, arms, event, push],
      "e1cf6de97c4fe99124a5f70dbbcc23f057d079a26d65d42b8f1697e828a705bb", "session notices")

Path("shell.rs").write_text(
    "mod ghostty_vt {\n" + kinds + "}\n"
    + lifted + limit + storage
    + "use proto::Event;\npub struct Session {\n" + "".join(fields) + "}\n"
    + "pub struct Live {\n" + "".join(live) + "}\npub struct Parked;\n" + body
    + "impl Session {\n" + prompt.replace("let mut changed =", "let changed =") + "        changed\n    }\n"
    + mark + "}\n"
    + "pub struct Effects {\n" + effects + "}\npub enum Notice {\n" + notices + "}\n"
    + "impl Effects {\n" + handlers + "}\n"
    + "impl Session {\n"
    + "    fn flush_turn(&mut self, offset: u64, notice: Notice, mut changed: bool) -> bool {\n"
    + span(session, "        let id = self.id.clone();", "        for (offset, notice)") + event
    + arms.replace("continue;", "return changed;") + push + "        changed\n    }\n}\n"
    + "fn init() -> Commands { Commands::default() }\n")
