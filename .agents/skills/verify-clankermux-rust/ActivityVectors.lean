import V2.Activity

open V2 V2.Client.Activity

def showState : State → String
  | .ready => "K"
  | .escape xs => "K" ++ String.intercalate " " (xs.map fun x => toString x.toNat)
  | .mouse n => s!"M{n}"
  | .continuation n => s!"C{n}"
  | .paste xs => s!"P{6-xs.length}"
  | .ambiguous b => s!"A{b.toNat}"
  | .reply => "R"
  | .oversized => "L"

def marks : State → WireBytes → List (Char × State)
  | _, [] => []
  | s, b :: bs =>
    let (claimed, next) := feed s b
    ((if claimed then '1' else '0'), next) :: marks next bs

def parse (line : String) : WireBytes :=
  if line.isEmpty then [] else (line.splitOn " ").map fun s => BitVec.ofNat 8 s.toNat!

def main (args : List String) : IO Unit := do
  if args == ["batches"] then
    let reads : List WireBytes := [[27,91,50,48],[48,126,120],[121,27,91,50,48],[49,126],[122],
      [27,79],[77],[27,91,65],Client.KeyEvent.sequence "97;1:3",Client.KeyEvent.sequence "97;1:1"]
    for claim in (batches .ready reads).1, input in reads do
      IO.println s!"{claim};{String.intercalate " " (input.map fun x => toString x.toNat)}"
    return

  let lines ← IO.FS.lines "activity-cases"
  for line in lines do
    let xs := parse line
    let steps := marks .ready xs
    let claims := steps.map Prod.fst
    let states := String.intercalate "|" ((.ready :: steps.map Prod.snd).map showState)
    unless (typed .ready xs).1 = claims.contains '1' do throw <| IO.userError line
    IO.println s!"{String.ofList claims};{states};{line}"
