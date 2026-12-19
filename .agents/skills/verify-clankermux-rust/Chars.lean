import V2.Json

def main : IO Unit := do
  let mut bytes := ByteArray.empty
  for i in [0:0x110000] do
    let c := Char.ofNat i
    if c.toNat == i then
      bytes := bytes.push (V2.Json.charBytes c).toUInt8
      bytes := bytes ++ (V2.Json.escaped c).toUTF8
  (← IO.getStdout).write bytes
