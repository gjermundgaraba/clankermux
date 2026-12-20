import V2.Discovery
import Lean.Data.Json

open V2.Payload Lean

private def atKey (j : Json) (k : String) := (j.getObjVal? k).toOption.getD .null

private def alternatives (body : Json) (keys : List String) (exclusive : Bool)
    (noPaste := false) : Json :=
  let branch (key : String) :=
    let prop := atKey (atKey body "properties") key
    let others := if exclusive then (keys.erase key).map (·, Json.bool false) else []
    let extra := if noPaste && key == "keys" then
      [("paste", Json.mkObj [("const", .bool false)])] else []
    Json.mkObj [("type", "object"), ("required", toJson [key]),
      ("properties", .mkObj ([(key, prop)] ++ others ++ extra))]
  body.setObjVal! (if exclusive then "oneOf" else "anyOf") (toJson (keys.map branch))

private def constrain (body : Json) : Rule → Json
  | .range low high =>
    let out := body.setObjVal! "minimum" (toJson low)
    match high with
    | some n => out.setObjVal! "maximum" (toJson n)
    | none => out
  | .positiveLength =>
    let k := if atKey body "type" == "array" then "minItems" else "minLength"
    body.setObjVal! k 1
  | .tag value => body.setObjVal! "const" value
  | .trueOnly => body.setObjVal! "const" (.bool true)
  | .oneOrMore names => alternatives body names false
  | .exactlyOne names => alternatives body names true
  | .send => alternatives body ["text", "keys", "data"] true true

private def recordSchema (extensions : Bool) (fields : List (Field Json)) : Json :=
  let base := Json.mkObj [("type", "object")]
  let base := if extensions then base else base.setObjVal! "additionalProperties" (.bool false)
  let keys := fields.filterMap fun f => if f.presence = .required ∨ f.presence = .receiverDefault then some f.name else none
  let base := if keys.isEmpty then base else base.setObjVal! "required" (toJson keys)
  if fields.isEmpty then base else
    base.setObjVal! "properties" (.mkObj (fields.map fun f => (f.name, f.type)))

private def schema : Shape → Json
  | .any => .bool true
  | .never => .bool false
  | .named n _ => .mkObj [("$ref", .str (refPath n))]
  | .text | .base64 => .mkObj [("type", "string")]
  | .boolean => .mkObj [("type", "boolean")]
  | .sint bits => .mkObj [("type", "integer"), ("format", .str s!"int{bits}")]
  | .uint bits =>
    let base := Json.mkObj [("type", "integer"), ("format", .str s!"uint{bits}"), ("minimum", 0)]
    if bits < 32 then base.setObjVal! "maximum" (toJson (2^bits - 1)) else base
  | .choice values => .mkObj [("type", "string"), ("enum", toJson values)]
  | .array item => .mkObj [("type", "array"), ("items", schema item)]
  | .dict value => .mkObj [("type", "object"), ("additionalProperties", schema value)]
  | .record extensions fields => recordSchema extensions (fields.map fun f =>
      ⟨f.name, f.presence, schema f.type⟩)
  | .where_ rule body => constrain (schema body) rule
  | .union _ _ l r => .mkObj [("anyOf", .arr #[schema l, schema r])]
  | .either l r =>
    let tail := match schema r with
      | .bool false => #[]
      | other => ((atKey other "anyOf").getArr?).toOption.getD #[other]
    .mkObj [("anyOf", .arr (#[schema l] ++ tail))]
  | .both l r => (schema l).setObjVal! "oneOf" (atKey (schema r) "anyOf")
termination_by s => sizeOf s
decreasing_by
  all_goals try (simp <;> omega)
  rename_i hf
  have := List.sizeOf_lt_of_mem hf
  cases f; simp at this ⊢; omega

private def definition (name : String) (body : Shape) : Json :=
  let base := schema body
  let withDefault (key : String) (value : Json) :=
    let props := atKey base "properties"
    base.setObjVal! "properties" (props.setObjVal! key ((atKey props key).setObjVal! "default" value))
  match name, body with
  | "Hello", _ => withDefault "capabilities" (.arr #[])
  | "Open", _ => withDefault "read_only" (.bool false)
  | "Session", _ => withDefault "size" (.mkObj [("policy", "latest")])
  | "ErrorCode", .choice xs | "Class", .choice xs | "SizePolicy", .choice xs =>
    .mkObj [("oneOf", toJson (xs.map fun x => Json.mkObj [("type", "string"), ("const", .str x)]))]
  | _, _ => base

private def methodRow (m : V2.Method) := Json.mkObj [
  ("params", schema (paramsShape m)), ("result", schema (resultShape m)),
  ("errors", toJson ((advertisedErrors m).map V2.ErrorCode.name)),
  ("definitions", toJson ((describe m.name).map List.mergeSort))]

def main : IO Unit := do
  let mut defs := Json.mkObj []
  for (name, body) in allDefs do
    let value := definition name body
    if let .ok prior := defs.getObjVal? name then
      unless prior == value do throw <| IO.userError s!"conflicting definitions of {name}"
    defs := defs.setObjVal! name value
  let out := Json.mkObj [
    ("methods", .mkObj (V2.Method.all.map fun m => (m.name, methodRow m))),
    ("frames", .mkObj (V2.FrameKind.all.map fun k => (k.name, toJson ((frameShape k).map schema)))),
    ("events", .mkObj (V2.EventKind.all.map fun k => (k.name, schema (eventBody k)))),
    ("$defs", defs)]
  IO.println (out.pretty 160)
