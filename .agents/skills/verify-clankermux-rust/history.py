from hashlib import sha256
from pathlib import Path

source = Path("commands.rs").read_bytes()
imports, body = source.split(b"use proto::Command;\n")
observers, transitions = body.split(b"    pub fn apply(")
context = imports + transitions
if sha256(context).hexdigest() != "b10dc769857f620936d439869444eff2071031a604cb52a0a8c6abf34188b4ca":
    raise SystemExit("Review imports and command history transitions before updating the digest")
Path("history.rs").write_bytes(b"use proto::Command;\nuse std::collections::VecDeque;\n"
                               + observers + b"}\n")
