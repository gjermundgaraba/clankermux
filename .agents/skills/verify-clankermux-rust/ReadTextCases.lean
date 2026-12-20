import V2.ReadText

open V2.Read

private def inputs : Nat → List String
  | 0 => [""]
  | n + 1 => (inputs n).flatMap fun s =>
      ['A', '\n', '\t', '"', '\\', '\x00', 'é', '€', '🦀'].map (s.push ·)

private def put (out : ByteArray) (s : String) :=
  out.push s.utf8ByteSize.toUInt8 ++ s.toUTF8

def main : IO Unit := do
  let samples := (List.range 4).flatMap inputs ++
    ["ab\nc\n", "a\n\nb\n\n", "α\n☎\n🦀\n", "hello \"x\"\r\n\x00\x08\x0c"]
  let mut out := ByteArray.empty
  for s in samples do
    out := put out s
    out := out.push (V2.Json.textBytes s).toUInt8
    for lines in [1:5] do
      out := put out (newestLines s lines)
    for budget in [0:V2.Json.textBytes s + 2] do
      let result := fit s budget
      out := put (out.push result.truncated.toUInt8) result.text
  (← IO.getStdout).write out
