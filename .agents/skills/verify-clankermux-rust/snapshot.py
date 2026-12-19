from hashlib import sha256
from pathlib import Path

source = Path("native.rs").read_bytes()


def boundary(line: bytes) -> int:
    marker = b"\n" + line
    if source.count(marker) != 1:
        raise SystemExit(f"Review snapshot.rs: expected one line starting with {line!r}")
    return source.index(marker) + 1


constants, encode, records, decoder = map(
    boundary, (b"const MAGIC_LEN:", b"pub fn encode(", b"fn record_at(", b"struct Source {")
)
if not constants < encode < records < decoder:
    raise SystemExit("Review the order of snapshot constants, encoder, scanners and decoder")
context = source[:constants] + source[encode:records] + source[decoder:]
if sha256(context).hexdigest() != "aa2d54bca80b7ab8e043e5cf2efb555217bcae0cc9af14f353be0ea468741712":
    raise SystemExit("Review snapshot.rs imports, attributes and decoder context before updating the digest")

Path("snapshot.rs").write_bytes(source[constants:encode] + source[records:decoder])
