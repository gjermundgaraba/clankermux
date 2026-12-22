from hashlib import sha256
from pathlib import Path

source = Path("cli-activity.rs").read_bytes()
if sha256(source).hexdigest() != "11bb6d194a9dee03e7bab1d0d53b688a0d1d31946a87b2d71bbfa6f5f923028a":
    raise SystemExit("Review the activity grammar, paste delimiter and sequence match")


def replace(text, before, after):
    prefix, suffix = text.split(before)
    return prefix + after + suffix


code = replace(source.decode(), r'const END: &[u8] = b"\x1b[201~";',
               r"let end = [0x1b, b'[', b'2', b'0', b'1', b'~'];")
for use in ("[n]", "[0]", ".len()"):
    code = replace(code, "END" + use, "end" + use)

code = replace(code, "let typed = match self.partial.as_slice() {", r"""let seq = self.partial.as_slice();
        let n = seq.len();
        let invalid = n < 2 || seq[0] != 0x1b;
        let string = n == 2 && matches!(seq[1], b']' | b'P' | b'_');
        let mouse = n == 3 && seq[1] == b'[' && seq[2] == b'M';
        let paste = n == 6 && seq[1] == b'[' && seq[2] == b'2' && seq[3] == b'0'
            && seq[4] == b'0' && seq[5] == b'~';
        let end = n == 6 && seq[1] == b'[' && seq[2] == b'2' && seq[3] == b'0'
            && seq[4] == b'1' && seq[5] == b'~';
        let ignored = n == 2 && matches!(seq[1], b'\\' | b'^' | b'X');
        let kitty = n >= 3 && seq[1] == b'[' && seq[n - 1] == b'u';
        let functional = n >= 3 && seq[1] == b'[' && matches!(seq[n - 1],
            b'A'..=b'F' | b'H' | b'P' | b'Q' | b'S' | b'Z' | b'~');
        let shorter = n >= 5 && seq[n - 3] == b':' && matches!(seq[n - 2], b'1' | b'2');
        let ss3 = n == 3 && seq[1] == b'O';
        let typed = match invalid {
            true => false,""")
for pattern, guard in [
    ("[0x1b, kind @ (b']' | b'P' | b'_')]", "string"),
    (r'b"\x1b[M"', "mouse"),
    (r'b"\x1b[200~"', "paste"),
    (r'b"\x1b[201~" | b"\x1b\\" | b"\x1b^" | b"\x1bX"', "end || ignored"),
    ("[0x1b, b'[', .., b'u']", "kitty"),
    ("""[
                0x1b,
                b'[',
                params @ ..,
                b'A'..=b'F' | b'H' | b'P' | b'Q' | b'S' | b'Z' | b'~',
            ]""", "functional"),
    ("[0x1b, b'O', _] | [0x1b, 0..=127]", "ss3 || (n == 2 && seq[1] <= 127)"),
]:
    code = replace(code, pattern + " =>", "_ if " + guard + " =>")
code = replace(code, "*kind", "seq[1]")
code = replace(code, """let params = match params {
                    [base @ .., b':', b'1' | b'2'] => base,
                    _ => params,
                };""", """let stop = if shorter { n - 3 } else { n - 1 };
                let params = &seq[2..stop];""")
Path("projected-activity.rs").write_text(code.replace("State", "ActivityState"))
vt = Path("outer_vt.rs").read_text()
Path("activity-vt.rs").write_text(vt.replace("Scan", "ActivityScan") + "\npub use ActivityScan as Scan;\n")
Path("sizing.rs").write_text("""extern crate self as client;
#[path="activity-vt.rs"] pub mod vt;
#[path="projected-activity.rs"] mod activity;
fn initial() -> activity::Activity { activity::Activity::default() }
""")
