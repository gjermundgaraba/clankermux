from hashlib import sha256
from pathlib import Path
import re


def one(text, pattern):
    value, = re.findall(pattern, text, re.M | re.S)
    return value


def swap(s, old, new):
    a, b = s.split(old)
    return a + new + b


control = Path('control.rs').read_text()
connection = Path('server-connection.rs').read_text()
catalog = Path('proto/catalog.rs').read_text()
source = one(control, r"^pub fn dispatch\(.*?^}\n")
caller = one(connection, r"^    fn request\(&mut self, .*?^    }\n")
schema = one(catalog, r"^macro_rules! methods \{.*?^methods! \{.*?^}\n")
digest = sha256((source + caller + schema).encode()).hexdigest()
if digest != "683d4d3aa56cc41029075c45204abd8a5f9d9bd8313c49b9ea21f40ac5695c10":
    raise SystemExit("Review method selection, dispatch operands and outer rejection: " + digest)

typed = re.findall(r'^    (\w+) "(\w+)" \w+ \w+ \((\w+)\) -> (\w+),$', schema, re.M)
if len(typed) != 21:
    raise SystemExit("Review catalog method coverage")
parser = one(schema, r"^            pub fn parse\(method: &str, params: Value\) -> [^\n]+ \{\n"
                     r"(.*?)^            }\n").strip()
arm = one(parser, r"\$\((\$name => .+?),\)\*")
arm = swap(arm, "crate::message::object(params).map(Call::$variant)", "params.$field.map(|p| Call::$variant(p))")
names = []
params = []
for variant, method, ty, _ in typed:
    path = ("proto::catalog::" if variant == "Describe" else "proto::") + ty
    params.append(f"    {method}: Result<{path}, String>,")
    names.append(arm.replace("$field",method).replace("$name",f'"{method}"').replace("$variant",variant))
parser = parser.replace(one(parser,r"(\$\(\$name .*?\)\*)"),",\n        ".join(names)+",")
code = """
use proto::catalog::Call;
use proto::SessionParams;

struct Decoded {
""" + "\n".join(params) + """
}

fn parse_operation(method: &str, params: Decoded) -> Option<Result<Call, String>> {
    """ + parser + """
}

enum Argument {
    Direct,
    Hup,
    Named(i32),
    Detail(bool),
    Borrowed,
    First(bool),
}

enum Progression<T> {
    Reply(i64, T),
    RawReply(i64, T),
    Empty(i64),
    Page(i64),
    Registered(i64, bool),
    Later(i64),
}

struct Answers<T> {
    typed: Result<T, Fail>,
    status: Result<(), Fail>,
    cancelled: T,
    installed: bool,
    known_signal: Option<i32>,
    signal_error: String,
    catalog: T,
    description: Option<T>,
    method_error: String,
}

fn observe<T>(record: &mut Option<(Option<i64>, Call, Argument)>, id: Option<i64>, call: Call, value: T) -> T {
    using(record, id, call, Argument::Direct, value)
}

fn using<T>(record: &mut Option<(Option<i64>, Call, Argument)>, id: Option<i64>, call: Call, arg: Argument, value: T) -> T {
    *record = Some((id, call, arg));
    value
}

fn invoke<T>(record: &mut Option<(Option<i64>, Call, Argument)>, subscribed: &mut bool, id: i64,
             call: Call, answer: Answers<T>) -> Result<Progression<T>, Fail> {
    let next = match call {
"""
entry, body = one(source, r"^\) -> Result<\(\), Fail> \{\n(.*?)^    match call \{\n"
                          r"(.*?)^    }\n    Ok\(\(\)\)\n}\n\Z")
body = swap(body, 'send(registry, writer, pending, id, p)?', '{ observe(record, Some(id), Call::Send(p), answer.status)?; Progression::Later(id) }')
body = swap(body, 'wait(registry, writer, pending, id, p)?', '{ observe(record, Some(id), Call::Wait(p), answer.status)?; Progression::Later(id) }')
body = swap(body, 'registry.reply_page(writer, id, p.after.as_deref())',
    'observe(record, Some(id), Call::List(proto::ListParams { after: p.after }), Progression::Page(id))')
first = one(body, r"registry\.subscribe\(writer, id, p, ([^)]*)\)")
body = swap(body, '*subscribed |=', f'let before = {first};\n            *subscribed |=')
body = swap(body, f'registry.subscribe(writer, id, p, {first});',
            """using(record, Some(id), Call::Subscribe(p), Argument::First(before), answer.installed);
            Progression::Registered(id, before)""")
body = swap(body, 'cancel(writer, pending, id, &p)', 'observe(record, Some(id), Call::Cancel(p), answer.cancelled)')
for op, name in [('registry.run(p)', 'Run'), ('registry.create(p)', 'Create'), ('ack(registry, &p)', 'Ack'),
                 ('label(registry, p)', 'Label'), ('resize(registry, &p)', 'Resize'), ('detach(registry, &p)', 'Detach'),
                 ('read::record(registry, &p)', 'Record'), ('read::tail(registry, &p)', 'Tail')]:
    body = swap(body,op, f'observe(record, None, Call::{name}(p), answer.typed)')
for op, name in [('registry.stop_command(&p.session)', 'Stop'), ('registry.remove(&p.session)', 'Remove')]:
    body = swap(body, op + '?;\n            writer.reply(id, proto::Empty {});',
                f'observe(record, None, Call::{name}(SessionParams {{ session: p.session }}), answer.status)?;\n            Progression::Empty(id)')
detail = one(body, r"session\.lock\(\)\.unwrap\(\)\.to_proto\((\w+)\)")
body = swap(body, 'let session = registry.get', f'let detail = {detail}; let session = registry.get')
body = swap(body,'registry.get(&p.session)?','using(record, None, Call::Inspect(SessionParams { session: p.session }), Argument::Detail(detail), answer.typed)?')
body = swap(body,f'session.lock().unwrap().to_proto({detail})','session')
body = swap(body,'send_signal(registry, &p.session, Signal::HUP)', 'using(record, None, Call::End(SessionParams { session: p.session }), Argument::Hup, answer.typed)')
body = swap(body,'pty::signal_by_name(&p.signal)', 'answer.known_signal')
body = swap(body,'format!("unknown signal {}", p.signal)', 'answer.signal_error')
body = swap(body, 'writer.reply(id, send_signal(registry, &p.session, signal)?);',
            'Progression::Reply(id, using(record, None, Call::Signal(p), Argument::Named(signal), answer.typed)?)')
body = swap(body,'let catalog = registry.catalog();', 'let catalog = answer.catalog;')
body = swap(body,'None => writer.reply(id, catalog),', 'None => observe(record, None, Call::Describe(proto::catalog::DescribeParams { method: None }), Progression::Reply(id, catalog)),')
body = swap(body, one(body, r'let method = catalog\s+\.describe\(&name\)'), 'let method = answer.description')
body = swap(body,'format!("no method {name}")', 'answer.method_error')
body = swap(body,'Some(name) => {','Some(name) => { observe(record, None, Call::Describe(proto::catalog::DescribeParams { method: Some(name) }), ());')
read = Path("server-read.rs").read_text()
if one(read, r"^pub fn read\(.*?\) -> ([^\n]+) \{") != "Result<Arc<Box<serde_json::value::RawValue>>, Fail>":
    raise SystemExit("Review Read result and borrowed raw reply coercion")
body = swap(body, 'Call::Read(p) => writer.reply_raw(id, read::read(registry, p)?.as_ref())',
            'Call::Read(p) => Progression::RawReply(id, using(record, None, Call::Read(p), Argument::Borrowed, answer.typed)?)')
body = swap(body, 'writer.reply(id, out);', 'Progression::Reply(id, out)')
body = swap(body, 'writer.reply(id, method);', 'Progression::Reply(id, method)')
body = re.sub(r'^(        Call::\w+\(p\) => )writer\.reply\(id,', r'\1Progression::Reply(id,', body, flags=re.M)
if 'writer.reply' in body:
    raise SystemExit("Review extra or nonterminal dispatch replies")
follow, key, params = one(body,
    r"(^            let registry = registry\.clone\(\);\n"
    r"            spawn_wait\(pending, writer, register\(pending, ([^\n]+)\), async move \{\n"
    r"                registry\.follow\(([^\n]+)\)\.await\n"
    r"            }\);)")
body = swap(body, follow,
            f'            observe(record, Some({key}), Call::Follow({params}), Progression::Later({key}))')
code+=body+"""    };
    Ok(next)
}
"""

denied, reject = one(caller,
    r"^        if !self\.permits\(&request\) \{\n            self\.writer\.reject\(\n"
    r"                [^\n]+,\n                \(\n"
    r'^                    ErrorCode::ReadOnly,\n                    ("[^"\n]+")\.into\(\),\n'
    r"                \),\n            \);\n            return ControlFlow::Continue\(\(\)\);\n"
    r"        }\n(        let id = request\.id;\n        if let Err\(fail\) = control::dispatch\(.*?\n"
    r"        \) \{\n            self\.writer\.reject\(id, fail\);\n        }\n)"
    r"        ControlFlow::Continue\(\(\)\)\n    }\n\Z")
code += f"fn denied_message() -> &'static str {{ {denied} }}\n"

entry = swap(entry, "Call::parse(&request.method, request.params)",
             "parse_operation(request.method.as_str(), object_data(raw, request.params, params))")
entry = swap(entry, 'format!("unknown method {}", request.method)', 'ParseIssue::Unknown(request.method)')
entry = swap(entry, 'format!("bad params: {e}")', 'ParseIssue::Malformed(e)')
reject = swap(reject, """control::dispatch(
            &self.registry,
            &self.writer,
            &self.pending,
            &mut self.subscribed,
            request,
        )""", "result")
reject = swap(reject,"self.writer.reject(id, fail);","return Some((id, fail));")
code += """
enum ParseIssue {
    Unknown(String),
    Malformed(String),
}

fn object_data(raw: &mut Option<serde_json::Value>, params: serde_json::Value, data: Decoded) -> Decoded {
    *raw = Some(params);
    data
}

fn interpret(raw: &mut Option<serde_json::Value>, request: proto::Request, params: Decoded)
    -> Result<(i64, Call), (ErrorCode, ParseIssue)> {
""" + entry + """    Ok((id, call))
}

fn reject_request<E>(request: &proto::Request, result: Result<(), E>) -> Option<(i64, E)> {
""" + reject + """
    None
}
"""

Path('gate.rs').write_text(Path('gate.rs').read_text()+'\n'+code)
