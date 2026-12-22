import V2.KeyEvent

open V2 V2.Client.KeyEvent

private def emit (seq : WireBytes) : IO Unit := do
  let result := match key seq with
    | none => "-"
    | some k => s!"{k.code}:{k.mods}"
  IO.println (String.intercalate " " (result :: toString (release seq) :: seq.map (toString ·.toNat)))

def main : IO Unit := do
  for body in ["", "92;197:2", "100", "100;:3", "100;1:3", "100;1:3:1;99",
      "92::120;5;0", "١", "4294967296", "+4294967295;0", "100;5:1;é"] do
    let seq := sequence body
    for n in [:seq.length+1] do
      emit (seq.take n)
      emit (seq.drop n)
  for code in ["","+", "0", "-0", "92", "100::68", "0000000000000000092", "+100",
      "4294967295", "4294967296", " 1", "1é", "100:é"] do
    for mask in ["", "0", "1", "2", "5", "65", "129", "197", "257", "+5", "4294967295",
        "4294967296", "-1", " "] do
      for kind in ["", ":", ":0", ":1", ":2", ":3", ":4", ":+3", ":3:2", ":4294967296"] do
        for tail in ["", ";", ";é"] do
          emit (sequence (code ++ ";" ++ mask ++ kind ++ tail))
  for n in [:256] do
    let b := BitVec.ofNat 8 n
    for base in [sequence "92;197:2",sequence "100;:3",sequence "100;1;é"] do
      for i in [:base.length] do
        emit (base.set i b)
