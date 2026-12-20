from pathlib import Path
import re


def replace(text, old, new):
    first, last = text.split(old)
    return first + new + last


parser, = re.findall(r"^pub fn parse_rgb\(.*?^}\n", Path("session.rs").read_text(), re.M | re.S)
rgb, = re.findall(r"^#\[derive\([^\n]+\]\npub struct Rgb \{.*?^}\n", Path("terminal.rs").read_text(), re.M | re.S)
Path("original.rs").write_text(rgb + parser)
parser = replace(parser, "value.strip_prefix('#')", "strip(value, '#')")
parser = replace(parser, "&hex[i..i + 2]", "slice(hex, i, i + 2)")
Path("rgb.rs").write_text(rgb + parser + """
fn strip(value: &str, prefix: char) -> Option<&str> { value.strip_prefix(prefix) }
fn slice(s: &str, lo: usize, hi: usize) -> &str { &s[lo..hi] }
""")
