import BudgetExample
import DispatchReach
import CallErrors
import ReadSender

open Aeneas Aeneas.Std Result V2.Dispatch ReadIndex

namespace Operation

variable {T : Type}

theorem readRoute {c : gate.Connection} {r : Admission.Request} {d : gate.Decoded}
    {handler : gate.proto.catalog.Call → gate.Answers T} {params key p out sent}
    (route : reflects c r d handler (.dispatched params key (.Read p) out sent)) :
    let step : core.result.Result (gate.Progression T) Reason :=
      match (handler (.Read p)).typed with
      | .Ok raw => .Ok (.RawReply r.id raw)
      | .Err e => .Err e
    key = r.id ∧ out = (step, some (none, .Read p, .Borrowed), c.subscribed) ∧
    sent = attempted r.id out ∧
    immediate (.dispatched params key (.Read p) out sent) =
      some (r.id, .handler, match (handler (.Read p)).typed with
        | .Ok raw => .Ok (some raw)
        | .Err e => .Err e) := by
  obtain ⟨_, _, rfl, rfl, _, _, ran, _, _⟩ := route
  cases h : (handler (.Read p)).typed <;>
    simp [gate.invoke, gate.«using», core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, h] at ran <;>
    subst out <;> exact ⟨rfl, rfl, rfl, rfl⟩

def present : Budget.Attempt T → Budget.Attempt (Option T)
  | .Ok (tag, channel, body) => .Ok (tag, channel, ⟨body.id, some body.result⟩)
  | .Err e => .Err e

theorem readSent {key : Nat} {start q : V2.Writer.Queue} {calls : List (V2.Writer.Delta TrafficItem)}
    {w : writer.Writer} {rx : WriterProof.Outcome} {id : Std.I64}
    {raw : Raw} {encode : Raw → V2.Json} {frames : Frames}
    (sent : Sent (key := key) (start := start) (q := q) (calls := calls)
      w rx id .handler (.Ok (some raw)) (payload encode) frames)
    (len : Std.Usize) (measured : len.val = raw.raw.utf8ByteSize) (wide : Bool)
    (room : wide → UScalar.inBounds .Usize (raw.raw.utf8ByteSize + (V2.headerLen + 37))) :
    let writer := frames.writer w.max_frame
    ∃ cap actual, writer.reply_raw id raw len wide = ok (cap, actual) ∧
      cap.val = Budget.reserve raw.raw.utf8ByteSize wide ∧
      write writer id (.Ok (some raw)) = ok (present actual) ∧
      packet id (disposition w.max_frame.val (payload encode) id.val (.ok (some raw))).2
        (present actual) := by
  intro writer
  obtain ⟨out, _, _, prepared, matching, _⟩ := sent
  obtain ⟨cap, size, same⟩ := Budget.rawReply writer id raw len wide (by rw [measured]; exact room)
  have lift : write writer id (.Ok (some raw)) =
      (do let result ← gate.Writer.impl.reply writer id raw; ok (present result)) := by
    simp [write, gate.Writer.impl.reply, gate.Writer.send_reply]
    congr 1
    funext n
    split <;> simp [present]
  rw [lift] at prepared
  obtain ⟨actual, ran, equal⟩ := success.mp prepared
  rw [same, ran, bind_ok, ← measured]
  simp at equal
  subst out
  exact ⟨cap, actual, rfl, size, lift.trans prepared, matching⟩

def readParams (p : gate.proto.message.ReadParams) : inspect.proto.message.ReadParams :=
  ⟨p.session, p.scrollback,
    p.format.map fun | .Text => .Text | .Vt => .Vt | .Html => .Html,
    p.scope.map fun
      | .Screen => .Screen | .History => .History | .Alternate => .Alternate | .LastCommand => .LastCommand⟩

open ReadProof ReadDispatch

theorem readArgs (p : gate.proto.message.ReadParams) :
    request (readParams p) =
      ⟨p.session, p.scope.map fun
        | .Screen => .screen | .History => .history | .Alternate => .alternate | .LastCommand => .lastCommand,
       p.scrollback.map UScalar.val, p.format.map fun | .Text => .text | .Vt => .vt | .Html => .html⟩ := by
  rcases p with ⟨_, _, _ | (_ | _ | _), _ | (_ | _ | _ | _)⟩ <;> rfl

theorem readCoverage {d : Calls} {s : inspect.Session} {i : Inputs} (helpers : Helpers d i s)
    (r : inspect.Registry) (p : gate.proto.message.ReadParams) (a : gate.Answers Raw)
    (active : Bool) (w : gate.Writer) (id : Std.I64) {codec raw}
    (checked : Checked codec (ReadDispatch.call d r (readParams p))
      (V2.Read.read (request (readParams p)) (some (i.snapshot s)) i.engine (scrollback r) (budget r)))
    (success : ReadDispatch.call d r (readParams p) = ok (.Ok raw))
    (len : Std.Usize) (measured : len.val = raw.raw.utf8ByteSize) (wide : Bool)
    (room : wide → UScalar.inBounds .Usize (raw.raw.utf8ByteSize + (V2.headerLen + 37))) :
    ∃ v, V2.Read.read (request (readParams p)) (some (i.snapshot s)) i.engine (scrollback r) (budget r) = .ok v ∧
      codec v = .Ok raw ∧
      gate.invoke none active id (.Read p) {a with typed := .Ok raw} =
        ok (.Ok (.RawReply id raw), some (none, .Read p, .Borrowed), active) ∧
      ∀ enc : Raw → V2.Json, enc raw = V2.Payload.readObject v →
        let n := (V2.Payload.replyObject id.val (enc raw)).bytes
        Budget.Encoded w.reply n →
        (n > w.max_frame.val → Budget.Encoded w.error (Budget.oversizeError id.val).bytes) →
        ∃ cap out result, w.reply_raw id raw len wide = ok (cap, out) ∧
          cap.val = Budget.reserve raw.raw.utf8ByteSize wide ∧
          Budget.disposition out = some (id.val, result) ∧
          (match result with
           | .ok x => V2.Payload.result .send .read (enc x)
           | .error e => (V2.Payload.advertisedErrors .read).contains e) = decide (n ≤ w.max_frame.val) := by
  obtain ⟨t, model, encoded, _, shape⟩ := ReadProof.success helpers checked success
  refine ⟨_, model, encoded, ?_, ?_⟩
  · simp [gate.invoke, gate.«using», core.result.Result.Insts.CoreOpsTry.branch]
  intro enc same n supplied fail
  obtain ⟨out, result, run, decision, covered⟩ :=
    replyCoverage w id .read raw enc (same.symm ▸ shape) supplied fail
  obtain ⟨cap, size, eq⟩ := Budget.rawReply w id raw len wide (by rw [measured]; exact room)
  rw [eq, run, bind_ok, ← measured]
  refine ⟨cap, out, result, rfl, size, decision, ?_⟩
  cases result <;> simpa only [n, show listsSizeLimit .read = false by decide, Bool.false_eq_true, or_false] using covered

theorem readFailure {d : Calls} (r : inspect.Registry) (p : gate.proto.message.ReadParams)
    {codec view engine code msg}
    (checked : Checked codec (ReadDispatch.call d r (readParams p))
      (V2.Read.read (request (readParams p)) view engine (scrollback r) (budget r)))
    (failed : ReadDispatch.call d r (readParams p) = ok (.Err (code, msg)))
    (e : gate.proto.message.ErrorCode) (same : Admission.error e = ReadProof.error code)
    (req : Admission.Request) (active : Bool) (a : gate.Answers Raw) :
    let out : Returned Raw := (.Err (e, msg), some (none, .Read p, .Borrowed), active)
    V2.Dispatch.handlerFailure .read (Admission.error e) ∧
    gate.invoke none active req.id (.Read p) {a with typed := .Err (e, msg)} = ok out ∧
    gate.reject_request req (status out) = ok (some (req.id, (e, msg))) := by
  refine ⟨?_, ?_, rfl⟩
  · rw [same]
    rcases ReadProof.handlerFailure checked failed with h | h | h | h <;> rw [h] <;> rfl
  · simp [gate.invoke, gate.«using», core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end Operation

namespace Budget.Example
open WriterProof

def restored := V2.Payload.readObject ⟨"", 80, 24, none, 0, .restored, false⟩

theorem rawBoundary :
    let raw : Raw := ⟨restored.compact⟩
    let reply := V2.Payload.replyObject id.val restored
    raw.raw.utf8ByteSize = 62 ∧ reply.bytes = 80 ∧
    ∃ frames : Operation.Frames,
      Budget.frame .reply reply (bytes frames.reply) ∧
      Budget.frame .error (oversizeError id.val) (bytes frames.error) ∧
      (frames.writer 80#usize).reply_raw id raw 62#usize true =
        ok (128#usize, .Ok (.Reply, 0#u32, ⟨id, raw⟩)) ∧
      (frames.writer 79#usize).reply_raw id raw 62#usize true =
        ok (128#usize, .Err (false, .Error, 0#u32, ⟨some id, .LimitExceeded, "reply exceeds max_frame"⟩)) := by
  intro raw body
  have sizes : raw.raw.utf8ByteSize = 62 ∧ body.bytes = 80 := by
    simp [raw, body, restored, V2.Payload.readObject, id, V2.Payload.replyObject, V2.Json.bytes,
      V2.Json.compact, V2.Json.quoted, V2.Json.escaped, V2.Payload.statusName, V2.Payload.optionalField]
    decide +kernel
  have small : body.bytes ≤ 2048 := by omega
  have diagnostic : (oversizeError id.val).bytes ≤ 2048 := by have := lengths; omega
  let f := packet .error (oversizeError id.val) diagnostic
  let frames : Operation.Frames := ⟨packet .reply body small, f, f⟩
  refine ⟨sizes.1, sizes.2, frames, (shape .reply _ small).1, (shape .error _ diagnostic).1, ?_⟩
  have run (limit : Std.Usize) := Budget.reply (frames.writer limit) id raw
    (shape .reply body small).2 (fun _ => (shape .error _ diagnostic).2)
  have eq (limit : Std.Usize) := Budget.rawReply (frames.writer limit) id raw 62#usize true
    (by simp [V2.headerLen]; scalar_tac)
  obtain ⟨a, x, first⟩ := eq 80#usize
  obtain ⟨b, y, second⟩ := eq 79#usize
  have ax : a = 128#usize := UScalar.eq_of_val_eq x
  have bx : b = 128#usize := UScalar.eq_of_val_eq y
  rw [first, second, run, run, bind_ok, bind_ok, ax, bx, sizes.2, lengths.2.1]
  exact ⟨rfl, rfl⟩

end Budget.Example
