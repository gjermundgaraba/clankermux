import DispatchTerminal
import Pending

open Aeneas Aeneas.Std Result
open V2.Dispatch
open V2.Writer WriterProof

namespace Operation

variable {T : Type}

abbrev Offer := Std.I64 × Origin × Delivery (Option T)

def immediate : Path T → Option (Offer (T := T))
  | .denied id code =>
    some (id, .access, .Err (code, deniedMessage))
  | .unknown _ _ sent => sent.map fun (id, e) => (id, .parse, .Err e)
  | .dispatched _ _ _ out sent =>
    match out.1 with
    | .Err _ => sent.map fun (id, e) => (id, origin out.2.1, .Err e)
    | .Ok (.Reply id t) | .Ok (.RawReply id t) => some (id, .handler, .Ok (some t))
    | .Ok (.Empty id) => some (id, .handler, .Ok none)
    | _ => none

def payload (encode : T → V2.Json) : Option T → V2.Json
  | some t => encode t
  | none => .obj []

abbrev TrafficItem := (Int × V2.Json) × List UInt8

def Sent {key : Nat} {start q : Queue} {calls : List (Delta TrafficItem)}
    (w : writer.Writer) (rx : WriterProof.Outcome) (id : Std.I64) (source : Origin)
    (out : Delivery T) (encode : T → V2.Json) (frames : Frames) : Prop :=
  let limit := w.max_frame.val
  let r := report source out
  let final := (disposition limit encode id.val r).2
  let f := frames.final limit encode id.val r
  let json := image encode id.val final
  ∃ actual accepted t,
    write (frames.writer w.max_frame) id out = ok actual ∧ packet id final actual ∧
    Budget.frame (kind final) json (bytes f) ∧ (bytes f).length = V2.headerLen + json.bytes ∧
    w.send f q.closing rx blank = ok (accepted, t) ∧
    let delta : Delta TrafficItem := ⟨key, ((id.val, json), bytes f), accepted⟩
    let result := observed w.queued.val q.closing accepted t
    result = send limit q.queued q.closing (core.result.Result.ok? rx) (bytes f) ∧
    Traffic key limit Prod.snd start (calls ++ [delta]) (q.offer result)

variable {key : Nat} {start q : Queue} {calls : List (Delta TrafficItem)}

theorem offered (w : writer.Writer) (rx : WriterProof.Outcome) (id : Std.I64) (source : Origin)
    (out : Delivery T) (encode : T → V2.Json) (frames : Frames)
    (supplied : Encodings frames w.max_frame.val encode id.val (report source out))
    (prior : Traffic key w.max_frame.val Prod.snd start calls q)
    (allowed : q.allowsTx (core.result.Result.ok? rx)) (count : w.queued.val = q.queued)
    (room : w.queued.val + (frames.final w.max_frame.val encode id.val (report source out)).val.length ≤ Std.Usize.max)
    (bound : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    Sent (key := key) (start := start) (q := q) (calls := calls) w rx id source out encode frames := by
  obtain ⟨actual, prepared, matching, framed⟩ := select w.max_frame id source out encode frames supplied
  let final := (disposition w.max_frame.val encode id.val (report source out)).2
  obtain ⟨accepted, t, sent, result, more⟩ :=
    WriterProof.encoded w (id.val, image encode id.val final) _ rx prior allowed count room bound
  exact ⟨actual, accepted, t, prepared, matching, framed, Budget.frameCharge _ _ _ framed, sent, result, more⟩

end Operation
