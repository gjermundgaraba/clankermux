import V2.Queries
open V2.Queries

def main : IO Unit := do
  IO.println threshold
  for i in [:256] do
    let v := UInt8.ofNat i
    IO.println (weighted ⟨v,0,0⟩)
    IO.println (weighted ⟨0,v,0⟩)
    IO.println (weighted ⟨0,0,v⟩)
