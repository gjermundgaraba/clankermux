import Lean.Data.Json
import V2.Client
import V2.Replay
import V2.Welcome
import V2.Screen

open Lean V2 V2.Client

private def start : Cursor := ⟨100,2⟩

private def variants (c : Cursor) (i : Nat) : List StreamEvent :=
  [.output c.offset [(65+i).toUInt8],
   .output c.offset [195,169],
   .marker ⟨c.marker+1,c.offset,.resized (11+i) (4+i)⟩,
   .marker ⟨c.marker+1,c.offset,.exited (.code 7)⟩,
   .output (c.offset+1) [88],
   .marker ⟨c.marker+2,c.offset,.resized 19 8⟩,
   .marker ⟨c.marker+1,c.offset+1,.exited (.code 8)⟩]

private def packet : StreamEvent → String × Lean.Json
  | .output offset bytes => ("Output", toJson (offset,bytes.map UInt8.toNat))
  | .marker ⟨seq,offset,.resized cols rows⟩ =>
    ("Resized",Json.mkObj [("seq",toJson seq),("offset",toJson offset),
      ("cols",toJson cols),("rows",toJson rows)])
  | .marker ⟨seq,offset,.exited reason⟩ =>
    let value := match reason with
      | .code code => Json.mkObj [("code",toJson code)]
      | .signal signal => Json.mkObj [("signal",toJson signal)]
    ("Exited",Json.mkObj [("seq",toJson seq),("offset",toJson offset),
      ("exit",value)])

private def cost (e : StreamEvent) : Nat :=
  match e with
  | .output _ bytes => bytes.length + 8
  | .marker _ => (packet e).2.compress.utf8ByteSize

private def state (s : Replay) (pending : Bool) :=
  if s.ended then Handshake.State.ended else if pending then .history else .live

private def offer (s : Replay) (pending : Bool) :=
  (Handshake.offer (state s pending) ⟨"first",s.cursor⟩).map fun r =>
    Json.mkObj [("incarnation",toJson r.incarnation),("offset",toJson r.cursor.offset),
      ("marker",toJson r.cursor.marker)]

private def trace (before : Nat) (events : List StreamEvent) : IO String := do
  let mut log := #[]
  let mut held := []
  let mut live : Replay := ⟨start,false,[],[],none⟩
  for e in (events.take before).map some ++ [none] ++ (events.drop before).map some, i in (0 : Nat)...* do
    let mut run := []
    let was := live.fired.length
    match e with
    | none => run := held
    | some event =>
      match if i < before then receive 64 (held.map cost) event.tag (cost event) else .dispatch with
      | .defer => held := held ++ [event]
      | .dispatch => run := [event]
      | .overflow => throw (IO.userError "small test overflow")
    live := play live (run.map fun event => ⟨some event,true⟩)
    let err := match live.failure with
      | some (.turn .desync) => some "desync"
      | some _ => some "protocol"
      | none => none
    log := log.push (Json.mkObj [("input",toJson (e.map packet)),
      ("effects",toJson ((live.fired.drop was).map packet)),("error",toJson err),
      ("resume",toJson (offer live (i < before))),("ended",toJson live.ended)])
    if err.isSome then break
  return (toJson log).compress

def main : IO Unit := do
  let input ← (← IO.getStdin).getLine
  let bytes := (input.trimAscii.toString.splitOn " ").map (fun n => n.toNat!.toUInt8)
  let some ready := SnapshotTransfer.readyEnd bytes | throw (IO.userError "missing READY")
  let source := bytes.take (ready - 1)
  let last := (bytes.take ready).drop (ready - 1)
  let observed := Screen.observed source false (.snapshot last)
  IO.println (Json.mkObj [("ready",toJson ready),
    ("before",toJson (Screen.display (Screen.observed [] false (.snapshot source)) true)),
    ("observed",toJson [Screen.display observed true,
      Screen.display (Screen.observed (source ++ last) true .signal) true]),
    ("requested",toJson [Screen.display (Screen.requested false (.snapshot last)) true,
      Screen.display (Screen.requested false .signal) true])]).compress
  let resize := StreamEvent.marker ⟨3,100,.resized 11 4⟩
  let sizes := cost resize :: List.replicate 3 1048576
  let free := heldLimit - charge 64 sizes - 64
  IO.println (Json.mkObj [("resize",toJson (packet resize)),("sizes",toJson sizes.tail),
    ("final",toJson <| [free-1,free,free+1].map fun n =>
      (n,decide (receive 64 sizes .output n = .overflow)))]).compress
  for ended in [false,true] do
    for complete in [false,true] do
      let result := finish true true complete true ended
      IO.println (Json.mkObj [("exited",toJson ended),("complete",toJson complete),
        ("reject",toJson (decide (result = .rejected))),("ended",toJson (decide (result = .ended)))]).compress
  let mut seen := (∅ : Std.HashSet String)
  for a in variants start 0 do
    let one := (accept start a true true).cursor
    for b in variants one 1 do
      let two := (accept one b true true).cursor
      for c in variants two 2 do
        for before in [:4] do
          let row ← trace before [a,b,c]
          unless seen.contains row do
            IO.println row
            seen := seen.insert row
