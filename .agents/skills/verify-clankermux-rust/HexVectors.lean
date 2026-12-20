import V2.Hex

def main : IO Unit := do
  for i in [:128] do
    for j in [:128] do
      let b := V2.Hex.byte true (UInt8.ofNat i) (UInt8.ofNat j)
      IO.println (match b with | none => "-" | some v => toString v)
