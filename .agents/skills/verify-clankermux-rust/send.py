from hashlib import sha256
from pathlib import Path
import re


def cut(source, pattern):
    part, = re.findall(pattern, source, re.M | re.S)
    return part


def change(source, old, new, count=1):
    if source.count(old) != count:
        raise SystemExit("Review send projection: " + old)
    return source.replace(old, new)


keys = Path("keys.rs").read_bytes()
if sha256(keys).hexdigest() != "7717b27380d5a083d9ebf7ff2b5337cca17bd33a990811aa27951ecf8231031f":
    raise SystemExit("Review key constructors, parser, encoder and paste in keys.rs")
keyboard = keys.decode()
press = cut(keyboard, r"^use ghostty_vt_sys as sys;\n") + cut(
    keyboard, r"^#\[derive\(Debug, Clone, Copy, Default, PartialEq, Eq\)\].*?^pub struct KeyPress .*?^}\n"
)
Path("parser.rs").write_text(press + cut(keyboard, r"^const NAMED: .*?^impl KeyPress .*?^}\n"))
symbols = re.findall(r"^pub const GHOSTTY_KEY_(\w+): GhosttyKey =", Path("bindings.rs").read_text(), re.M)
Path("symbols.rs").write_text(
    "fn symbol(key: sys::GhosttyKey) -> &'static str { match key {\n"
    + "".join(f'    sys::GHOSTTY_KEY_{key} => "{key}",\n' for key in symbols)
    + '    _ => panic!("unknown key code {key}"),\n} }\n'
)
Path("keyboard.rs").write_text(
    press
    + "pub const A: sys::GhosttyKey = sys::GHOSTTY_KEY_A;\n"
    + "impl KeyPress {\n"
    + "    fn modifier(part: &str, mut mods: Mods) -> Option<Mods> {\n"
    + cut(keyboard, r"^        for part in parts \{\n(.*?)^        }\n")
    + "        Some(mods)\n    }\n"
    + cut(keyboard, r"^    fn textless\(.*?^}\n")
)

control = Path("control.rs").read_text()
registry = Path("registry.rs").read_text()
fail = cut(registry, r"^pub type Fail = .*?;\n")
internal = cut(registry, r"^pub fn internal\(.*?^}\n")
internal = change(internal, "impl std::fmt::Display", "String")
internal = change(internal, "err.to_string()", "err")

payload = cut(control, r"^enum Payload .*?^fn payload\(.*?^}\n")
payload = change(payload, "&mut proto::SendParams)", "&mut proto::SendParams, answers: &Answers)")
payload = change(payload, "KeyPress::parse", "answers.parse")
payload = change(payload, 'format!("unknown key {name:?}")', "name.clone()")
payload = change(payload, "base64::engine::general_purpose::STANDARD", "answers")

send = cut(control, r"^fn send\(.*?^}\n")
prepare = cut(send, r"^    let bytes = match payload .*?^    };\n(?=    let at = s\.cursor\(\);)")
prepare = change(prepare, "KeyEncoder::new()", "KeyEncoder::new(&live.term)")
prepare = change(prepare, "encode_paste(&bytes,", "encode_paste(&live.term, &bytes,")
prepare = change(prepare, "map_err(internal)", "map_err(|e| internal(e))", 3)

Path("direct.rs").write_text("""use proto::ErrorCode;
mod keyboard;
use keyboard::KeyPress;
pub struct Table<T>(std::marker::PhantomData<T>);
pub struct Answers(Table<KeyPress>);
impl Answers {
    fn parse(&self, _name: &str) -> Option<KeyPress> { unreachable!() }
    fn decode(&self, _s: &str) -> Result<Vec<u8>, String> { unreachable!() }
}
struct Engine<T>(std::marker::PhantomData<T>);
type Term = Engine<KeyPress>;
struct Live { term: Term }
struct KeyEncoder;
impl Term {
    fn mode(&self, _m: u16) -> Result<bool, String> { unreachable!() }
}
impl KeyEncoder {
    fn new(_t: &Term) -> Result<KeyEncoder, String> { unreachable!() }
    fn encode(&mut self, _t: &Term, _k: &KeyPress) -> Result<Vec<u8>, String> { unreachable!() }
}
fn encode_paste(_t: &Term, _bytes: &[u8], _mode: bool) -> Result<Vec<u8>, String> { unreachable!() }
""" + fail + internal + payload + """
fn prepare(p: &proto::SendParams, live: &Live, payload: Payload) -> Result<Vec<u8>, Fail> {
""" + prepare + """    Ok(bytes)
}
""")
