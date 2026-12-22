def replace(source, old, new, count=1):
    if source.count(old) != count:
        raise SystemExit(f"Review registry slots or publication at {old!r}")
    return source.replace(old, new)


def section(source, start, stop):
    if source.count(start) != 1:
        raise SystemExit(f"Review registry slots or publication at {start!r}")
    body = source[source.index(start):]
    if stop not in body:
        raise SystemExit(f"Review registry slots or publication before {stop!r}")
    return body[:body.index(stop)]


def slot_mut(runner):
    return section(runner, "    pub(super) fn slot_mut(", "}\n\nimpl Registry {")


def entry(runner):
    source = section(runner, "pub(super) enum Entry {", "impl Registry {")
    source = replace(source, "\n" + slot_mut(runner), "")
    source = replace(source, "Standalone(Slot)", "Standalone(Shared)")
    source = replace(source, "terminal: Option<Slot>", "terminal: Option<Shared>")
    source = replace(source, "Self::Standalone(slot) => Some(&slot.shared)", "Self::Standalone(session) => Some(session)")
    return replace(source, "terminal.as_ref().map(|slot| &slot.shared)", "terminal.as_ref()")


def insertion(registry, call, shared, initial):
    body = section(registry, "    fn insert_entry(", "\n    }\n")
    insert = section(body, "        state.sessions.insert(", "id, entry);").lstrip()
    call = replace(call, "self.insert_entry(", insert)
    call = replace(call, *shared)
    return replace(call, f"            {initial},\n        );", "        );")


def screen(source):
    source = replace(source, "let (screen, initial) = match &output", "let screen = match &output")
    source = replace(source, "let mut session = term.session.lock().unwrap();\n                session.managed = true;",
                     "term.session.lock().unwrap().managed = true;")
    source = replace(source, "(Some(term.session.clone()), Some(session.to_proto(false)))", "Some(term.session.clone())")
    return replace(source, "(None, None)", "None")


def storage(registry, runner):
    return (
        section(registry, "struct Slot {", "#[derive(Default)]\nstruct State {"),
        section(registry, "    fn insert_entry(", "    fn publish("),
        slot_mut(runner),
    )


def publication(session, registry):
    return (
        section(session, "#[must_use]\npub(crate) struct Drain<'a> {", "pub struct Session {"),
        section(session, "    pub(crate) fn changes<'a>(", "    pub fn output("),
        section(registry, "    pub fn emit(&self,", "    fn insert_entry("),
        section(registry, "    fn publish(&self,", "    pub fn emit_all("),
    )
