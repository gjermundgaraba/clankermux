import V2.Output
import V2.Payload
import V2.Receive
import V2.WebMount
import V2.Hex
import V2.Welcome
import V2.ErrorJson
import V2.SendKeys
import Lean.Data.Json

open Lean (Json toJson)
open V2 hiding Json
open V2.Client

private def position (c : Cursor) := [("offset", toJson c.offset), ("marker", toJson c.marker)]

private def offer (saved : Opening.Resume) (display : Display Unit := .streaming ()) : Json :=
  let state := match display with
    | .opening => Handshake.State.opening
    | .streaming _ => .live
    | .snapshot .. => .history
    | .ended _ => .ended
  toJson ((Handshake.offer state saved).map fun r =>
    Json.mkObj (("incarnation", toJson r.incarnation) :: position r.cursor))

private def image (c : Cursor) (text : String) :=
  Json.mkObj (("text", toJson text) :: position c)

private def output (start : Cursor) (line : String) (chunks : List String) :
    IO (Json × Cursor × String) := do
  let mut payloads := []
  let mut cursor := start
  let mut text := line
  for chunk in chunks do
    let input := chunk.toByteArray.toList
    let body := offsetBytes (BitVec.ofNat 64 cursor.offset) ++ input.map UInt8.toBitVec
    payloads := payloads ++ [body.map BitVec.toNat]
    let ⟨next, some (.write bytes), .applied⟩ := accept cursor (.output cursor.offset input) true true
      | throw <| IO.userError "invalid output trace"
    text := text ++ String.fromUTF8! ⟨bytes.toArray⟩
    cursor := next
  return (Json.mkObj [("payloads", toJson payloads), ("line", toJson text)], cursor, text)

private def refusal (code : ErrorCode) (reason : String) : IO (AttachmentEnd.Notice × Json) := do
  let payload ← IO.ofExcept (Json.parse (Payload.errorObject none code reason).compact)
  return (.error code reason, payload)

private def profiles : IO Json := do
  let inputs : List Size.Profile := [
    ⟨some "#dbccaa", some "#102030", some "#234567", none⟩,
    ⟨some "#dbccaa", none, none, none⟩,
    ⟨none, none, none, none⟩]
  let parse := fun (s : String) => (Hex.parse false s.toByteArray.toList).map fun (r,g,b) =>
    Queries.Color.mk r g b
  let mut defaults := Queries.fallback
  let mut steps := #[]
  for p in inputs do
    let profile ← IO.ofExcept (Json.parse (Payload.profileObject p).compact)
    defaults := WebMount.localDefaults defaults (some
      ⟨p.fg.bind parse, p.bg.bind parse, p.cursor.bind parse, p.scheme⟩)
    let rgb := fun k =>
      let c := defaults k
      toJson (c.red.toNat * 65536 + c.green.toNat * 256 + c.blue.toNat)
    let frame := Json.mkObj [("foreground", rgb .foreground), ("background", rgb .background),
      ("cursor", Json.mkObj [("color", rgb .cursor)])]
    steps := steps.push (Json.mkObj [("profile", profile), ("frame", frame)])
  return .arr steps

def main : IO Unit := do
  let cut : Cursor := ⟨300, 2⟩
  let initial := "old"
  let (first, atLoss, line) ← output cut initial ["AB", "c"]
  let saved : Opening.Resume := ⟨"i", atLoss⟩
  let live := Display.streaming ()
  let .ok (some fromCursor) := Handshake.reopen .live saved saved.incarnation atLoss.marker
    | throw <| IO.userError "cursor not offered"
  let (continued, after, _) ← output fromCursor line ["def"]
  let size : Size.Report := ⟨⟨14, 6⟩, none, none, some ⟨none, none, none, none⟩⟩
  let some report := WebMount.report false true size | throw <| IO.userError "missing report"
  let viewport ← IO.ofExcept (Json.parse (Payload.viewportObject report).compact)
  let some key := Send.parseKey "q" | throw <| IO.userError "unknown key"
  let (refused, overflow) ← refusal .inputOverflow "full"
  let resume := Json.mkObj [("attached", Json.mkObj (position fromCursor)), ("output", continued),
    ("size", Json.mkObj [("cols", toJson size.dimensions.cols), ("rows", toJson size.dimensions.rows)]),
    ("sent", toJson [FrameKind.viewport.tag.toNat, FrameKind.input.tag.toNat]),
    ("key", toJson key.text), ("code", toJson ("Key" ++ key.key)), ("viewport", viewport),
    ("input", toJson (key.text.toByteArray.toList.map UInt8.toNat)), ("overflow", overflow),
    ("next", offer { saved with cursor := after } (live.after refused))]
  let .ok none := Handshake.reopen .live saved "j" cut.marker | throw <| IO.userError "stale cursor"
  let restart := Json.mkObj [("server", "j"), ("snapshot", image cut initial), ("next", offer ⟨"j", cut⟩)]
  let replacement : Cursor := ⟨5000000, 3⟩
  let gap := Json.mkObj [("from", toJson atLoss.offset), ("to", toJson replacement.offset)]
  let (slow, error) ← refusal .tooSlow "lost"
  let pending : Display Unit := .snapshot none none
  let recovery := Json.mkObj [("gap", gap), ("interrupted", offer saved live.gap),
    ("snapshot", image replacement "new"), ("next", offer { saved with cursor := replacement }),
    ("error", error), ("retry", toJson (decide (react slow = .retry))),
    ("reopen", offer saved (pending.after slow))]
  let cases := Json.mkObj [("server", toJson saved.incarnation), ("snapshot", image cut initial),
    ("output", first), ("offer", offer saved), ("resume", resume), ("restart", restart),
    ("recovery", recovery), ("profiles", ← profiles)]
  IO.println (cases.pretty 110)
