import re
from pathlib import Path
from hashlib import sha256


def replace(source, before, after):
    prefix, suffix = source.split(before)
    return prefix + after + suffix


src = Path("expect.rs").read_bytes().decode()
vt = Path("outer_vt.rs").read_bytes().decode()
if sha256(src.encode()).hexdigest() != "f824796e7ca8393918d746c97df387371b35980398d642691925a5a79ae197a2":
    raise SystemExit("Review the native reply filter and expected query lifetimes")
if sha256(vt.encode()).hexdigest() != "a9c12f570a80d103b3fe8843ef096d82c9701363bafd5ccb55adcfd2ae422791":
    raise SystemExit("Review the native scanner, reply shapes and key decisions")
src = replace(src, "use ghostty_vt::{ColorScheme, Handler, SizeReport};",
              "struct ColorScheme; struct SizeReport;")
src = replace(src, "use crate::vt::{self, Scan, Shape};", "use crate::vt::{Scan, Shape};")
src = replace(src, "impl Handler for Expect", "impl Expect")
src = replace(src, "fn arm(&mut self, shape: Shape)", "fn arm(&mut self, shape: Shape, now: Instant)")
src = replace(src, "self.arm(shape);", "self.arm(shape, scanner.time(pos));")
src = replace(src, "fn write_pty(&mut self, data: &[u8])", "fn write_pty(&mut self, data: &[u8], scanner: &Scanner)")
src = replace(src, "fn filter(&mut self, input: &[u8])",
              "fn filter(&mut self, input: &[u8], scanner: &Scanner, now: Instant)")
for fn in ("size", "color_scheme", "expire", "expects_string"):
    src = replace(src, f"fn {fn}(&mut self)", f"fn {fn}(&mut self, now: Instant)")
src = src.replace("        });\n        None", "        }, now);\n        None")
src = src.replace("self.expire();", "self.expire(now);")
src = replace(src, "        let now = Instant::now();\n", "")
src = replace(src, "(shape, Instant::now())", "(shape, now)")
src = src.replace("vt::scan(", "scanner.scan(").replace("vt::shape(", "scanner.shape(")
Path("outer.rs").write_text('#[path = "outer_vt.rs"] mod vt;\n' + src.split("#[cfg(test)]")[0] + """
pub struct Sensor<T,U>(T,U);
type Scanner = Sensor<Scan, Shape>;
impl Scanner {
    fn scan(&self, _: &[u8], _: bool) -> Scan { unreachable!() }
    fn shape(&self, _: &[u8]) -> Option<Shape> { unreachable!() }
    fn time(&self, _: usize) -> Instant { unreachable!() }
}
""")

scan = vt.split("pub fn complete_prefix")[0]
scan = scan.replace("Scan", "KeySpan")
scan = re.sub(r"=> return (KeySpan::Sequence\(.*?\)),", r"=> { found = \1; break; }", scan)
scan = replace(scan, "return match buf.get", "found = match buf.get")
scan = replace(scan, "                        };", "                        };\n                        break;")
scan = scan.replace("            KeySpan::Incomplete\n        }", "            found\n        }")
scan = replace(scan, "            for (i,", "            let mut found = KeySpan::Incomplete;\n            for (i,")
scan = replace(scan, "            let mut i = 2;", "            let mut found = KeySpan::Incomplete;\n            let mut i = 2;")
scan = replace(scan, "for (i, &b) in buf.iter().enumerate().skip(2) {", "let mut i = 2;\n            while i < buf.len() {\n                let b = buf[i];")
scan = replace(scan, "0x20..=0x3f => {}", "0x20..=0x3f => { i += 1; }")
head = "pub fn complete_prefix" + vt.split("pub fn complete_prefix")[1].split("#[derive")[0]
head = head.replace("Scan", "KeySpan")
before, rest = head.split("    let Some(start) = bytes\n        .iter()\n        .rposition(|&b| ")
predicate, after = rest.split(")\n", 1)
head = before + f"""    let mut pos = bytes.len();
    let mut result = None;
    while pos > 0 {{
        pos -= 1;
        let b = bytes[pos];
        if {predicate} {{
            result = Some(pos);
            break;
        }}
    }}
    let Some(start) = result
""" + after

cli = Path("cli-attach.rs").read_bytes().decode()
if sha256(cli.encode()).hexdigest() != "cd728bf876302897c22106430dd813c8c0b158fa897484612fbc659fe3f33348":
    raise SystemExit("Review native key input, drain and timer")
drain = "        let complete =" + cli.split("        let complete =")[1].split("        let bytes = match term")[0]
drain = replace(drain, "vt::complete_prefix", "complete_prefix")
drain = replace(drain, "Instant::now()", "now")
timeout = "const KEY_TIMEOUT:" + cli.split("const KEY_TIMEOUT:")[1].split(";", 1)[0] + ";"
Path("key_scan.rs").write_text(scan + head + f"""
use std::time::{{Duration, Instant}};
{timeout}

pub struct Shell {{
    pending: Vec<u8>,
    keys_at: Option<Instant>,
}}

impl Shell {{
    pub fn split(&mut self, flush: bool, strings: bool, now: Instant) -> Vec<u8> {{
{drain}        bytes
    }}
}}
""")
controller = "fn kitty_ctrl_codepoint" + cli.split("fn kitty_ctrl_codepoint")[1].split("fn clip_window")[0]
keys = "enum Keys" + cli.split("enum Keys")[1].split("impl Shell")[0]
methods = "    fn is_prefix" + cli.split("    fn is_prefix")[1].split("\ntype Connecting")[0]
Path("raw-keys.rs").write_text(timeout + "\n" + controller + keys + "impl Shell {\n" + methods)

shape = "pub enum Shape" + vt.split("pub enum Shape")[1].split("/// A kitty")[0]
shape = shape.replace("Shape", "Signature")
shape = shape.split("impl Signature")[0] + "pub fn shape" + shape.split("pub fn shape")[1]
before, csi = shape.split("            let intermediates = rest")
pred, after = csi.split("                .collect();", 1)
test = pred.split(".filter(|b| ")[1].strip()[:-1]
shape = before + "            let intermediates = middle(rest);" + after + f"""
fn middle(rest: &[u8]) -> Vec<u8> {{
    let mut out = Vec::new();
    let mut i = 0;
    while i < rest.len() {{
        let b = &rest[i];
        i += 1;
        if {test} {{ out.push(*b); }}
    }}
    out
}}
"""
shape = replace(shape, """let number = seq[2..]
                .iter()
                .copied()
                .take_while(u8::is_ascii_digit)
                .collect();""", """let mut number = Vec::new();
            let mut i = 2;
            while i < seq.len() {
                let b = seq[i];
                i += 1;
                if !b.is_ascii_digit() { break; }
                number.push(b);
            }""")
shape = replace(shape, "for &b in seq[2..].iter().skip_while(|b| b.is_ascii_digit()) {",
                """let mut i = 2;
            while i < seq.len() && seq[i].is_ascii_digit() { i += 1; }
            while i < seq.len() {
                let b = seq[i];
                i += 1;""")
Path("key_shape.rs").write_text(shape)

kitty = "pub fn kitty_key" + vt.split("pub fn kitty_key")[1].split("#[cfg(test)]")[0]
event = replace(kitty, "body.split(", "split(body, ")
event = replace(event, "fields.next()?.split(", "split(fields.next()?, ")
event = replace(event, "mods.split(", "split(mods, ")
Path("key_event.rs").write_text(event + """
struct Parts<'a>(std::str::Split<'a, char>);

fn split(s: &str, sep: char) -> Parts<'_> {
    Parts(s.split(sep))
}

impl<'a> Parts<'a> {
    fn next(&mut self) -> Option<&'a str> {
        self.0.next()
    }
}
""")

route_vt = vt.split("pub fn complete_prefix")[0] + kitty
Path("route_vt.rs").write_text(route_vt.replace("Scan", "RouteSpan"))
shortcuts = methods.split("    fn keys(")[0]
loop = "        let mut out =" + methods.split("        let mut out =")[1]
route = """#[path = "route_vt.rs"] mod vt;
use vt::Scan;

struct Options {
    detach_key: u8,
}

pub struct Shell {
    opts: Options,
    armed: Option<Vec<u8>>,
}
""" + controller + "pub " + keys + "impl Shell {\n" + shortcuts + """    pub fn route(&mut self, bytes: Vec<u8>, strings: bool) -> Keys {
""" + loop
Path("key_route.rs").write_text(route.replace("Scan", "RouteSpan").replace("Keys", "KeyAction"))
