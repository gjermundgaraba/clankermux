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


def on_source(signature: bytes, after: bytes = b"") -> bytes:
    start = boundary(signature)
    stop = source.index(b"\n    }", start) + len(b"\n    }")
    body = source[start:stop]
    if after:
        first = body.index(after) + len(after)
        store = body.index(b".next_record =", first)
        body = body[first:body.index(b";", store) + 1] + b"\n"
    if body.count(b"self.source_mut()") != 1:
        raise SystemExit("Review the snapshot source borrow")
    return body.replace(b"self.source_mut()", b"self")


source_end = boundary(b'unsafe extern "C" fn read_source(')
compact = on_source(b"    fn compact(&mut self) {")
push = on_source(b"    pub fn push(&mut self, bytes: &[u8]) {")
ready_store = on_source(b"    pub fn ready(&mut self)", b"check(result)?;\n")
step_store = on_source(b"    pub fn next_page(&mut self)", b"let has_page = self.step_next()?;\n")
Path("snapshot.rs").write_bytes(
    source[constants:encode] + source[records:source_end] + b"impl Source {\n"
    + compact + b"\n" + push
    + b"\n    fn store_ready(&mut self) {\n" + ready_store + b"    }"
    + b"\n    fn store_step(&mut self, end: usize) {\n" + step_store + b"    }\n}\n"
)
