import V2.Discovery
import Lean.Data.Json

open V2 V2.Payload

private def value (depth : Nat) (j : Lean.Json) : Except String Json := do
  let depth + 1 := depth | throw "too deep"
  match j with
  | .bool b => return .bool b
  | .null => return .null
  | .num n =>
    unless n.exponent == 0 do throw "expected integer"
    return .int n.mantissa
  | .str s => return .str s
  | .arr xs => return .arr (← xs.toList.mapM (value depth))
  | .obj fields => return .obj (← fields.toList.mapM fun (k,v) => do return (k, ← value depth v))

private def checkFrame (kind : FrameKind) (raw : String) : Except String Json := do
  let body ← value 128 (← Lean.Json.parse raw)
  unless frame .send kind body && frame .receive kind body && body.bytes == raw.utf8ByteSize do
    throw s!"{kind.name} shape or compact length"
  return body

private def check (row : Lean.Json) : Except String Unit := do
  match (← row.getArr?).toList with
  | [.str "duplicate", .str wire, .str observed] =>
    let client := Json.obj [("name", .int 0), ("name", .str "n"), ("version", .str "1")]
    let raw := Json.obj [("version", .int 1), ("version", .int 2), ("client", client)]
    let some h := hello? raw | throw "missing hello"
    unless !frame .send .hello raw && frame .receive .hello raw && raw.compact == wire &&
        (helloObject h).compact == observed do throw "HELLO duplicate handling"
  | [.str "HELLO", .str wire, .str response] =>
    let sent ← checkFrame .hello wire
    let _ ← checkFrame .welcome response
    let client : Connection.Hello := ⟨⟨"a\nβ", "42"⟩, some "engine", ["extra"]⟩
    let limits : Limits :=
      ⟨101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116⟩
    let server : Connection.Server := ⟨"1", "engine", "boot", limits⟩
    let answer := Connection.welcome (.watch (some "s")) server
    unless hello? sent == some client && (helloObject client).compact == wire &&
        (welcomeObject answer).compact == response do throw "handshake"
  | [.str method, .str wire, .str response] =>
    let some m := Method.parse method | throw s!"unknown method {method}"
    let req ← checkFrame .request wire
    let rep ← checkFrame .reply response
    let some p := req.member? "params" | throw "missing params"
    let some r := rep.member? "result" | throw "missing result"
    let some header := requestHead? req | throw "missing header"
    unless header.method == method && header.session == ((p.field? "session").bind Json.string?) &&
        (← Lean.Json.parse (requestObject header.id method p).compact) == (← Lean.Json.parse wire) &&
        (← Lean.Json.parse (replyObject header.id r).compact) == (← Lean.Json.parse response) &&
        params .send m p && params .receive m p && result .send m r && result .receive m r do
      throw s!"round trip for {method}"
  | [.str kind, raw, .bool accepted] =>
    let v ← value 128 raw
    let shape ← match kind with
      | "error" => pure errorMessage
      | "exit" => pure exit
      | "run" => pure runParams
      | _ => match Method.parse kind with
        | none => throw s!"unknown result {kind}"
        | some m => pure (resultShape m)
    let canonical := accepted && !["error", "exit", "inspect"].contains kind
    unless shape.accepts .receive v == accepted && shape.accepts .send v == canonical do
      throw s!"unexpected {kind} tolerance"
  | [.str kind, .str raw] =>
    let e ← checkFrame .event raw
    unless (e.member? "event").bind Json.string? == some kind do throw s!"event {kind}"
  | _ => throw "unexpected probe row"

private def subscriptionFrames (row : Lean.Json) : Except String Unit := do
  let reply := replyObject 1 (subscribedObject (fun _ => .null) ⟨1,0⟩ (.inl ⟨[], none⟩))
  let errors := [errorObject (some 1) .limitExceeded "reply exceeds max_frame",
    errorObject (some 1) .limitExceeded "error details exceed max_frame",
    errorObject (some (-7)) .invalidRequest "after 42 is above the latest event, 0"]
  let expected := (reply :: errors).map (fun j => Lean.Json.str j.compact)
  unless (← row.getArr?).toList == expected do throw "subscription reply or error bytes"

def main : IO Unit := do
  let lines ← IO.FS.lines "catalog.jsonl"
  if h : 1 < lines.size then
    IO.ofExcept (Lean.Json.parse lines[0] >>= subscriptionFrames)
    for line in lines[1:] do
      IO.ofExcept (Lean.Json.parse line >>= check)
  else
    throw <| IO.userError "incomplete catalog probe"
