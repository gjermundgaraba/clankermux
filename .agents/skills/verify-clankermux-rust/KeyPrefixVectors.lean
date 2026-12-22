import V2.KeyPrefix

open V2 V2.Client.KeyPrefix

def emit (xs : WireBytes) : IO Unit := do
  for strings in [false,true] do
    IO.println (String.intercalate " "
      (toString strings :: toString (hold xs) :: toString (cut strings xs) :: xs.map (toString ·.toNat)))

def main : IO Unit := do
  emit []
  for i in [:256] do
    let b := BitVec.ofNat 8 i
    for n in [:6] do
      let suffix := List.replicate n (128#8)
      emit ([65,b] ++ suffix)
      emit ([27,91,65,b] ++ suffix ++ [27,91])
      emit ([65,240,128,b] ++ suffix)
  for sample in [[65,27], [65,27,79,66], [27,91,49,59,50,82],
      [65,27,93,49,48,59,63,7], [27,80,48,43,114,27,92], [65,27,91,0,27],
      [65,194,162], [65,226,130,172], [240,159,152,128], [192,128], [247,191,191,191],
      [248,128,128], [128,128], [65,27,93,27,65,27], [65,226,27,91,65]] do
    for n in [:sample.length + 1] do
      emit (sample.take n)
