import V2.Tail

open V2

private def field (xs : List UInt8) : String :=
  String.intercalate "," (xs.map toString)

private def page : Except ErrorCode Tail.Page → String
  | .ok p =>
    s!"{field p.text.toUTF8.data.toList}:{p.startOffset}:{p.nextOffset}:{p.complete}:{p.truncated}"
  | .error code => code.name

private def check (bytes : List UInt8) (limit budget : Nat) (ended cut : Bool)
    (prev : Option UInt8) : IO Unit := do
  let prior := if cut then [88] else prev.toList
  let after := if cut then 0 else prior.length
  let h : History := ⟨prior ++ bytes, []⟩
  let capacity := if cut then bytes.length else h.bytes.length
  let r := Tail.run prev cut bytes limit budget ended
  let reply := Tail.page after (some limit) budget (.inr (h, capacity, ended))
  IO.println s!"{field bytes}|{limit}|{budget}|{ended}|{cut}|{field prev.toList}|{field r.text.toUTF8.data.toList}|{r.consumed}|{r.unfinished}|{page reply}"

def main : IO Unit := do
  let contexts := [(false, none), (false, some 13), (true, none)]
  for i in [:256] do
    for (cut, prev) in contexts do
      for ended in [false, true] do
        for budget in [1, 2, 3] do
          check [i.toUInt8] 1 budget ended cut prev
  let cases : List (List UInt8) := [
    [], [34], [34,97,97], [92,65], [65,13,10,255], [13,7,10], [13,27,91,75,10],
    [65,66,67,13,27,91], [67,13,27,91,75,10], [27,91,75,10],
    [27,91,13,109], [27,91,13,109,10], [27,91,13,109,27,91,13,109,10],
    [27,91,13,109,27,91,10,9,109], [27,91,13,109,27,91,13], [27,91,13,109,27,91,9],
    [27,91,13,109,27,91,75,27,91,10], [27,13], [194,128], [194,133], [194,159,194,160],
    [195,27,91,109,169], [195,169], [226,130], [224,128,128], [237,160,128],
    [244,144,128,128], [240,159,166,128], [245,191,191,191],
    [97,224,128,128,98,226,130,99,194,133,13,90], [97,27,93,120,120,27,91,48,109,98,7,99],
    [27,93,7,98], [27,80,27,92], [27,88,24,97,27,94,26,98], [27,95,27,24,65],
    [27,40,66,97], [27,91,9,10,13,24,65], [65,27,91,10,49],
    List.replicate 16 120 ++ [34,65], List.replicate 32 120 ++ [92,10],
    "abc\r\nélan\x1b[31m\"x\\y\x1b[0mTAIL".toUTF8.data.toList]
  for bytes in cases do
    for (cut, prev) in contexts do
      for ended in [false, true] do
        for limit in [1, 3, 17, 65536] do
          for budget in [0, 1, 2, 3, 4, 6, 16, 17, 40] do
            check bytes limit budget ended cut prev
