from hashlib import sha256
from pathlib import Path
import re
import sys

root = Path(sys.argv[1]) / "core/src/str"


def source(name, digest):
    path = root / name
    if not path.is_file():
        raise SystemExit(f"Missing {path}. Add rust-src to the verification nightly with rustup.")
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"Review {path}")
    print(f"{digest}  {path.relative_to(root)}")
    return data.decode()


decoder = source("lossy.rs", "9e573d4650d7315e990ed86ada18db516f5053d5a7b098e2ea23cdfe72b735a3")
validation = source("validations.rs", "932abb6839ebd86e67ddd2377549ffbb4d91a3fa8ae441181392b2b158b4fa6b")
table = validation.split("const UTF8_CHAR_WIDTH: &[u8; 256] = &[", 1)[1].split("];", 1)[0]
widths = [int(n) for n in re.findall(r"\d+", re.sub("//.*", "", table))]
if len(widths) != 256:
    raise SystemExit("Review UTF8_CHAR_WIDTH")
Path("Utf8Step/Width.lean").write_text(
    "module\n@[expose] public section\nnamespace utf8step\n"
    f"def widths : List Nat := {widths}\nend utf8step\n"
)

first = decoder.index("            i += 1;\n\n            if byte < 128")
last = decoder.index("            valid_up_to = i;", first)
step = decoder[first:last].replace("                let w = utf8_char_width(byte);", "")
step = re.sub(r" *//.*\n", "", step)
index = iter(["second", "second", "third", "second", "third", "fourth"])
step = re.sub(r"safe_get\(self.source, i\)", lambda _: next(index), step)
parts = []
for width in [3,4]:
    start = step.index("match (byte, second) {")
    stop = step.index("}", start) + 1
    check = step[start:stop]
    predicate = check.replace("=> ()", "=> true").replace("=> break", "=> false")
    parts.append(f"pub fn valid{width}(byte: u8, second: u8) -> bool {{ {predicate} }}")
    step = step.replace(check, f"if !valid{width}(byte, second) {{ break; }}")
step = step.replace("break", "return (i, false)")
tag = re.search("const TAG_CONT_U8: u8 = [0-9]+;",decoder)[0]
Path("utf8step.rs").write_text("\n".join(parts) + f"""
pub fn step(byte: u8, second: u8, third: u8, fourth: u8, w: usize) -> (usize,bool) {{
    {tag}
    let mut i = 0;
{step}
    (i,true)
}}
""")
