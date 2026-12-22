import V2.SnapshotStep

open V2.Client.SnapshotStep

private def record (tag : Nat) : List UInt8 :=
  [tag.toUInt8,(tag / 256).toUInt8,1,0,0,0,42,0,0,0,90]

private def field : Option Cut → String
  | none => "0 0"
  | some c => s!"{c.next} {c.required}"

private def emit (bytes : List UInt8) : IO Unit := do
  let xs := [12,13,14] ++ bytes
  let web := inspect .web xs .records 3
  let native := inspect .native xs .records 3
  IO.println s!"{field web} {field native} {String.intercalate " " (xs.map toString)}"

def main : IO Unit := do
  let page := record 3
  let endRecord := record 6
  let tags := List.range 12 ++ [255,256,259,262,65535]
  for tag in tags do
    for following in tags do
      let pair := record tag ++ record following ++ endRecord
      emit pair
      emit (page ++ pair)
    let large := [tag.toUInt8,(tag / 256).toUInt8,255,255,255,255,0,0,0,0]
    emit large
    emit (page ++ large)
