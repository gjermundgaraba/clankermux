import re
from pathlib import Path
from textwrap import dedent, indent


def predicate(name, body):
    matches = re.findall(r"^ *(?:let )?(\w+) ← Slice.index_usize seq \S+\n", body, re.M)
    byte = matches[-1]
    tail = body.split(f"let {byte} ← Slice.index_usize seq ")[1].split("\n", 1)[1]
    end = re.search(r"(?:^ {8,10}else ok false\n)+\Z", tail, re.M).start()
    expression = tail[:end]
    definition = f"def test_{name} ({byte} : Std.U8) : Result Bool :=\n"
    definition += indent(dedent(expression), "  ") + "\n"
    padding = expression[:len(expression) - len(expression.lstrip())]
    return definition, body.replace(expression, f"{padding}test_{name} {byte}\n")


def check(name, body, extra=""):
    return (f"def check_{name} (seq : Slice Std.U8){extra} : Result Bool := do\n"
            "  let n := Slice.len seq\n" + indent(dedent(body), "  ") + "\n")


source = Path("ActivityModel/Funs.lean").read_text()
key = source.split("def activity.Activity.key\n  (self")[1].split("\n/--")[0]
key = key[key.index("  := do"):]
front, body = key.split("      let seq ← alloc.vec.Vec.as_slice")
seq, guards = body.split("      let n := Slice.len seq\n")
guards, rest = guards.split("      let (as1, typed) ←\n")
selection, after = rest.split("      let v1 ← alloc.vec.Vec.clear")
param, = re.findall(r"^ +let stop ←\n.*?\n +ok typed1", selection, re.M | re.S)
parts = re.split(r"^      let (\S+) ←\n", guards, flags=re.M)
names = parts[1::2]
output = """import ActivityProof
open Aeneas Aeneas.Std Result sizing
open sizing.activity (Activity ActivityState)
namespace ActivityProof
noncomputable section

"""
for name, body in zip(names, parts[2::2], strict=True):
    if name in ["string", "ignored", "shorter", "functional"]:
        test, body = predicate(name, body)
        output += test
    output += check(name.strip("«»"), body)
output += check("params", param, " (shorter : Bool)")
output += """
def finish (self : Activity) (v : Bytes) : Result (Bool × Activity) := do
      let seq ← alloc.vec.Vec.as_slice""" + seq + "      let n := Slice.len seq\n"
for name in names:
    output += f"      let {name} ← check_{name.strip('«»')} seq\n"
output += "      let (as1, typed) ←\n" + selection.replace(param, "                          check_params seq shorter")
output += "      let v1 ← alloc.vec.Vec.clear" + after
output += "def keyBody (self : Activity) (byte : Std.U8) : Result (Bool × Activity)\n"
output += front + "      finish self v\n"
output += """
theorem original : activity.Activity.key = keyBody := rfl
end
end ActivityProof
"""
Path("ActivityParts.lean").write_text(output)
