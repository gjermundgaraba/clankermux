from pathlib import Path
from shutil import copytree

signature = b"fn encode_parts(frame_type: FrameType, channel: u32, parts: &[&[u8]]) -> Vec<u8> {"
source = Path("proto/frame.rs").read_bytes()
_, rest = source.split(b"\n" + signature)
body, after = rest.split(b"\n}", 1)
if not after.startswith(b"\n"):
    raise SystemExit("Review encoder delimiters")
owned = signature.replace(b"fn encode_parts", b"pub fn owned_parts").replace(b"&[&[u8]]", b"&[Vec<u8>]")
copytree("proto", "encoder")
Path("encoder/frame.rs").write_bytes(source + owned + body + b"\n}\n")
