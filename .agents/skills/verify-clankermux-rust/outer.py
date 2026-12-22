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
Path("key_scan.rs").write_text(scan)
