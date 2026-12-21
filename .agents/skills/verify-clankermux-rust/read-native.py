from hashlib import sha256
from pathlib import Path

source = Path("server-read.rs").read_text()
observer = Path("observe.rs").read_text()
prelude, lifted = observer.split("\nfn read(")
before, rest = source.split("\npub fn read(")
original, _ = rest.split("\nfn past_end(")
stamp = before[before.index("#[derive(PartialEq, Eq)]\npub(crate) struct ReadKey"):]
rows = before[before.index("struct Text {"):before.index("fn newest_lines(")]
if rows.rstrip() not in prelude or not prelude.rstrip().endswith(stamp.rstrip()):
    raise SystemExit("Review Rows, ReadKey and FileStamp::of in observe.rs")

removed = []
for left, right in [
    ("struct Recent<", "struct Config"),
    ("impl Registry", "struct Term"),
    ("mod snapshot", "pub fn internal"),
]:
    i = prelude.index(left)
    j = prelude.index(right, i)
    removed.append(prelude[i:j])
    prelude = prelude[:i] + prelude[j:]
digest = sha256("".join(removed).encode()).hexdigest()
if digest != "8740d3a6822d01da9d9496fdc0fab71c4d74a7056c20af9e41ad37408974ee81":
    raise SystemExit("Review Recent, JSON, Registry and snapshot native substitutions")

for declaration, traits in [
    ("enum Rows", "Debug"),
    ("pub(crate) struct ReadKey", "Debug, Clone"),
    ("struct FileStamp", "Debug, Clone"),
]:
    prefix, body = prelude.split("\n" + declaration)
    prelude = f"{prefix}\n#[derive({traits})]\n{declaration}{body}"


def module(name, function):
    return f"\nmod {name} {{\nuse super::*;\npub fn read({function}\n}}\n"


Path("read-pair.rs").write_text(prelude + module("original", original) + module("lifted", lifted))

connection = Path("server-connection.rs").read_text()
_, methods = connection.split("    pub fn reply(")
methods, _ = methods.split("    pub fn error(")
with Path("read-pair.rs").open("a") as pair:
    pair.write("""
#[cfg(native_raw)]
use proto::{ErrorMessage, FrameType, encode_json_frame};
#[cfg(native_raw)]
impl Writer {
    pub fn reply(""" + methods + "}\n")
