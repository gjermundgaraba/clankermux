from hashlib import sha256
from pathlib import Path


def declarations(module, expected):
    header, body = Path(f"Wrapper/{module}.lean").read_bytes().split(b"\nnamespace proto\n\n")
    if sha256(header).hexdigest() != expected or not body.endswith(b"\n\nend proto\n"):
        raise SystemExit(f"Review generated {module} imports and namespace")
    return body.removesuffix(b"\n\nend proto\n")


frame = declarations("Types", "34e0dc9b4210a95f6035db816421cc3af0c10402b0e1da5b92640a1ee57f1785")
wire = Path("Wire/Types.lean").read_bytes().split(b"\n\n")
if not frame.startswith(b"/-- [proto::frame::FrameType]") or wire.count(frame) != 1:
    raise SystemExit("Wrapper and Wire must agree on the complete FrameType declaration")

functions = declarations("Funs", "e993abe910ebb8aa8a72eb9b5f3ec19dbf1916a0f4bd53d82b3a99638242fa65")
plain, output = functions.split(b"\n\n")
for name, source in ((b"encode_frame", plain), (b"encode_output_frame", output)):
    if b"\ndef frame." + name + b"\n" not in source or source.count(b"frame.encode_parts ") != 1:
        raise SystemExit("Expected one encode_parts reference in each wrapper")

signature = "frame.FrameType → Std.U32 → Slice (Slice Std.U8) → Result (alloc.vec.Vec Std.U8)"
_, external = Path("Wrapper/FunsExternal_Template.lean").read_text().split("\naxiom ")
if " ".join(external.split()) != f"frame.encode_parts : {signature}":
    raise SystemExit("Review the extracted encode_parts signature")

scope = f"""import Wire.Types
open Aeneas Aeneas.Std Result
namespace proto
abbrev EncodeParts := {signature}
variable (callback : EncodeParts)
local notation "frame.encode_parts" => callback

"""
Path("Forward.lean").write_bytes(scope.encode() + functions + b"\n\nend proto\n")
