import V2.Payload
import Lean.Data.Json

open V2 V2.Payload

def exampleOf (name : String) (shape : Shape) (input : Json)
    (maySend : Bool) (output : Option Json) : IO Lean.Json := do
  let send := shape.accepts .send input
  let parsed := match name with
    | "list" => input.collapse
    | "RESIZED" => resizedInput input
    | _ => input
  let receive := shape.accepts .receive parsed
  unless send == maySend && receive == output.isSome && output.all (shape.accepts .send) do
    throw <| IO.userError s!"{name}: {input.compact}, send={send}, receive={receive}"
  if let ("RESIZED", .arr _, some expected) := (name, input, output) then
    unless parsed.compact == expected.compact do
      throw <| IO.userError s!"transposed marker in {input.compact}"
  if name == "list" && receive then
    unless listCursor? input == (output.bind (·.field? "after")).bind Json.string? do
      throw <| IO.userError s!"lost cursor in {input.compact}"
  return Lean.Json.mkObj [
    ("type", Lean.toJson name), ("input", Lean.toJson input.compact),
    ("send", Lean.toJson send), ("output", Lean.toJson (output.map Json.compact))]

def main : IO Unit := do
  if h : decimalToken "1.5" then
    let cells : List (String × Json) := [("cols", .int 81), ("rows", .int 24)]
    let full := viewportObject ⟨⟨81, 24⟩, some 9, some 19,
      some ⟨none, some "#102030", none, some .dark⟩⟩
    let light := viewportObject ⟨⟨81, 24⟩, some 9, some 19,
      some ⟨some "#182736", some "#fefdfc", some "#7b40a6", some .light⟩⟩
    let withExtra := fun key value => Json.obj (cells ++ [(key, value)])
    let view := exampleOf "VIEWPORT" viewport
    let mark := [("seq", Json.int 1), ("offset", .int 0)] ++ cells
    let page := exampleOf "list" listParams
    let after := Json.obj [("after", .str "next")]
    let schemeField := fun s => withExtra "profile" (.obj [("scheme", s)])
    let tag := fun (name : String) (v : Json) => schemeField (.obj [(name, v)])
    let examples ← [
      view (withExtra "intent" (.str "follow")) true (some (withExtra "intent" (.str "follow"))),
      view (withExtra "intent" (.str "claim")) true (some (withExtra "intent" (.str "claim"))),
      view (withExtra "intent" (.str "future")) false none,
      view (withExtra "intent" .null) false (some (.obj cells)),
      view full true (some full),
      view light true (some light),
      view (.obj cells) true (some (.obj cells)),
      view (.obj [("cols", .int 81)]) false none,
      view (.arr [.int 81, .int 24]) false none,
      view (.obj (("cols", .int 81) :: cells)) false none,
      view (withExtra "extra" .null) false none,
      view (withExtra "profile" (.obj [("extra", .null)])) false none,
      view (schemeField (.str "future")) false none,
      view (tag "dark" .null) false (some (schemeField (.str "dark"))),
      view (tag "future" .null) false none,
      view (tag "dark" (.int 0)) false none,
      view (withExtra "profile" (.arr [])) false none,
      view (withExtra "profile" .null) false none,
      view (withExtra "profile" (.obj [("scheme", .null)])) false (some (withExtra "profile" (.obj []))),
      view (withExtra "cell_width" (.int (2^32))) false none,
      view (withExtra "cell_width" (.decimal "1.5" h)) false none,
      view (withExtra "cell_width" .null) false (some (.obj cells)),
      exampleOf "RESIZED" resized (.obj (("future", .bool true) :: mark)) true (some (.obj mark)),
      exampleOf "RESIZED" resized (.obj cells) false none,
      exampleOf "RESIZED" resized (.arr [.int 1, .int 0, .int 81, .int 24]) false (some (.obj mark)),
      exampleOf "RESIZED" resized (.arr [.int 1, .int 0, .int 81, .int 24, .null]) false none,
      page (.obj [("after", .str "next"), ("after", .int 1)]) false none,
      page (.obj [("after", .str "old"), ("after", .str "next")]) false (some after),
      page (.obj [("after", .null)]) false (some (.obj [])),
      page (.obj [("after", .int 1), ("after", .str "next")]) false (some after),
      page after true (some after)
    ].mapM id
    IO.println (Lean.toJson examples).pretty
  else throw <| IO.userError "1.5 must be a valid decimal"
