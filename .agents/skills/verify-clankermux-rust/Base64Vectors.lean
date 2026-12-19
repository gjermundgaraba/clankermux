import V2.Base64

open V2.Base64

def main : IO Unit := do
  IO.println (encode [])
  for i in [0:256] do
    IO.println (encode [i.toUInt8])
    for j in [0:256] do
      IO.println (encode [i.toUInt8, j.toUInt8])
  for len in [3:259] do
    IO.println (encode ((List.range len).map Nat.toUInt8))
  for text in ["AB==", "+/9=", "AA", "AA=", "AA===", "AA==AAAA", "-_8=", "AA== ", "🎉"] do
    unless (decode? text).isNone do throw (IO.userError text)
    IO.println text
