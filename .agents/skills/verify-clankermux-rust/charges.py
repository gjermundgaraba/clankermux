from pathlib import Path
import json

source = Path("readtext.rs").read_text()
llbc = json.loads(Path("ChargeValues.llbc").read_text())
if Path("ChargeValues.charon").read_bytes() or llbc["charon_version"] != "0.1.322" or llbc["has_errors"]:
    raise SystemExit("Check Charon and ChargeValues.charon")

constants = {}


def index(node):
    match node:
        case {"Value": [ident, [{"Integer": {"Unsigned": ["Usize", digits]}}, _]]}:
            if ident in constants:
                raise SystemExit(f"Repeated constant id {ident}")
            constants[ident] = int(digits)
        case dict():
            for child in node.values():
                index(child)
        case list():
            for child in node:
                index(child)


index(llbc["translated"])


def value(node):
    if "Deduplicated" in node:
        return constants[node["Deduplicated"]]
    ident, (literal, _) = node["Value"]
    if "Array" in literal:
        result = [value(entry) for entry in literal["Array"]]
    else:
        kind, digits = literal["Integer"]["Unsigned"]
        if kind != "Usize":
            raise SystemExit(f"Unexpected charge type: {kind}")
        result = int(digits)
    return result


extracted = json.loads(Path("Charges.llbc").read_text())
for crate in (llbc, extracted):
    copies = [f["contents"] for f in crate["translated"]["files"]
              if f and f["name"] == {"Local": "readtext.rs"}]
    if copies != [source]:
        raise SystemExit("Expected the complete readtext.rs in each extraction")
actual = {meta["source_text"]: meta["opacity"] for item in extracted["translated"]["global_decls"]
          if item and (meta := item["item_meta"])["is_local"]}
observed = {}
for item in filter(None, llbc["translated"]["global_decls"]):
    meta = item["item_meta"]
    name = "::".join(part["Ident"][0] for part in meta["name"])
    if source.count(meta["source_text"]) != 1 or not meta["is_local"]:
        raise SystemExit(f"Review charge declaration {name}")
    expected = "Opaque" if name.endswith("::BYTE_LENGTHS") else "Transparent"
    if actual.pop(meta["source_text"], None) != expected or meta["opacity"] != "Transparent":
        raise SystemExit(f"Review Charon constants: {name}")
    observed[name] = value(item["value"])

charges = observed["readtext::json_len::BYTE_LENGTHS"]
maximum = observed["readtext::fits_json::MAX_ESCAPE_BYTES"]
if actual or len(charges) != 256 or maximum != 6 or len(observed) != 2:
    raise SystemExit("Review the lengths array and maximum escape cost")
Path("Charges/Values.lean").write_text(
    "module\n@[expose] public section\nnamespace readtext\n"
    f"def byteCosts : List Nat := {charges}\n"
    "end readtext\n"
)
