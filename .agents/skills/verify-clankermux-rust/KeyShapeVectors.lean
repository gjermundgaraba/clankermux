import V2.KeyShape

open V2 V2.Client.KeyShape

def emit (xs : WireBytes) : IO Unit := do
  let bytes (bs : WireBytes) := String.intercalate "," (bs.map (toString ·.toNat))
  let signature := match recognize xs with
    | some (.csi p m b) => s!"c:{bytes p.toList}:{bytes m}:{b.toNat}"
    | some (.osc n) => "o:" ++ bytes n
    | some (.dcs d) => "d:" ++ bytes d
    | some (.apc k) => "a:" ++ bytes k.toList
    | none => "-"
  IO.println (String.intercalate " " (signature :: xs.map (toString ·.toNat)))

def main : IO Unit := do
  emit []
  emit [27]
  for i in [:256] do
    let b := BitVec.ofNat 8 i
    emit [27,b]
    emit [27,b,63,36,82]
    for k in [91,93,80,95] do
      emit [27,k,b]
      emit [27,k,b,32,49,47,65,27,92]
      emit [27,k,49,b,50,40,66,67,7]
      emit [0,k,63,57,48,43,b,126,65,27,92]
  let classes : WireBytes := [0,27,31,32,47,48,57,58,59,60,63,64,126,127,255]
  for k in [91,93,80] do
    for a in classes do
      for b in classes do
        for c in classes do
          emit [27,k,a,b,c,65,50]
