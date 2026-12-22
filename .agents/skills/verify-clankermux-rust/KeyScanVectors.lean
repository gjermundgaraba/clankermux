import V2.KeyScan

open V2 V2.Client.KeyScan

def emit (xs : WireBytes) : IO Unit := do
  for mode in [false, true] do
    let result := match scan mode xs with
      | .plain n => s!"p{n}"
      | .sequence n => s!"s{n}"
      | .incomplete => "i"
    IO.println (String.intercalate " " (result :: toString mode :: xs.map (toString ·.toNat)))

def main : IO Unit := do
  emit []
  emit [27]
  for i in [:256] do
    let b := BitVec.ofNat 8 i
    for pre in [[], [27], [27,79], [27,91], [27,91,32,63], [27,93], [27,80], [27,93,27], [27,80,27]] do
      emit (pre ++ [b])
      emit (pre ++ [b,27,92,255])
  let classes : WireBytes := [0,7,27,31,32,63,64,91,92,126,127,255]
  for k in [79,80,88,91,93,94,95] do
    for a in classes do
      for b in classes do
        for c in classes do
          emit [27,k,a,b,c]
