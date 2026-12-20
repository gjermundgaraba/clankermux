import V2.Serve
import WriterProof
import SnapshotTransferProof

open Aeneas Aeneas.Std Result
open V2.Serve V2.SnapshotTransfer SnapshotTransferProof
namespace WriterServeProof

def pulling (t : transfer.Task) : entry.Task :=
  ⟨⟨t.cursor.offset, t.cursor.marker⟩, t.max_frame, t.channel⟩

abbrev Close := core.result.Result transfer.Ending transfer.std.sync.mpsc.TryRecvError

def closing : Close → Option (Option transfer.Ending)
  | .Ok e => some (some e)
  | .Err .Disconnected => some none
  | .Err .Empty => none

def pending (t : transfer.Task) : Option Pending :=
  t.snapshot.map fun p => ⟨p.live_bytes.val, p.after_gap⟩

def poll : transfer.Pull → Pull
  | .Sent => .sent
  | .Wait d => .wait d
  | .Idle => .idle
  | .Gap => .gap

def ending : Option transfer.Ending → transfer.End
  | none => .Disconnected
  | some e => .Frame e

def perform (t : transfer.Task) : Next transfer.Ending → Result (transfer.Step × transfer.Task)
  | .stop e => ok (.Stop (ending e), t)
  | .sent => ok (.Sent, t)
  | .tooSlow => ok (.Stop (.Frame (.Error .TooSlow "")), t)
  | .awaitDrain => ok (.Drain, t)
  | .awaitWake deadline => ok (.Wake deadline, t)
  | .recover n => do
    let i ← UScalar.tryMk .U64 n
    ok (.Recover (some i), t)
  | .history => do
    let (_, u) ← t.send_snapshot_chunk
    ok (.History, u)

def before (w : writer.Writer) (t : transfer.Task) (close : Close) := do
  let pause ← w.over_high_water
  t.before_pull close pause

def after (w : writer.Writer) (t : transfer.Task) (pull : transfer.Pull) (load tx : Bool) := do
  let closed ← w.is_closed load tx
  t.after_pull pull closed

theorem gate (w : writer.Writer) (t : transfer.Task) (close : Close) :
    before w t close =
      match beforePull (closing close) (V2.Writer.paused w.queued.val) (pending t) with
      | none => ok (.Poll, t)
      | some step => perform t step := by
  simp [before, WriterProof.pause]
  rcases close with e | (_ | _)
  · rfl
  · cases h : V2.Writer.paused w.queued.val
    · have same :
          core.option.Option.is_some_and
            transfer.Task.before_pull.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PendingSnapshotBool
            t.snapshot () = t.priority := by
        simp only [transfer.Task.priority, core.option.Option.as_ref, bind_ok]
        rfl
      have due : (pending t).any (fun p => Server.historyDue p.liveBytes) =
          t.snapshot.any (fun p => Server.historyDue p.live_bytes.val) := by
        cases snap : t.snapshot <;> simp [pending, snap]
      by_cases forced : t.snapshot.any (fun p => Server.historyDue p.live_bytes.val) <;>
        simp [transfer.Task.before_pull, core.option.Option.as_ref, same, priority,
          beforePull, closing, due, forced, perform]
    · rfl
  · rfl

def RoomForHistory (t : transfer.Task) : Prop :=
  ∀ p, t.snapshot = some p →
    p.sent.val ≤ p.bytes.val.length ∧
    p.sent.val + min t.max_frame.val 65536 ≤ Std.Usize.max ∧
    t.writer.val.length + 2 ≤ Std.Usize.max

theorem branch (w : writer.Writer) (t : transfer.Task) (pull : transfer.Pull)
    (load tx : Bool) (room : RoomForHistory t) :
    after w t pull load tx =
      perform t (afterPull (pending t) (poll pull) (V2.Writer.closed load tx) t.cursor.offset.val) := by
  simp [after, WriterProof.closed]
  cases pull with
  | Sent => cases load <;> cases tx <;> rfl
  | Wait d => rfl
  | Idle =>
    cases h : t.snapshot with
    | none =>
      have no := (inactive t h 0#usize 0).1
      simp [transfer.Task.after_pull, poll, afterPull, pending, h, no, perform]
    | some p =>
      obtain ⟨valid, fits, space⟩ := room p h
      obtain ⟨_, _, _, call, _⟩ := chunk t p h valid fits space
      simp [transfer.Task.after_pull, poll, afterPull, pending, h, call, perform]
  | Gap =>
    have num : UScalar.tryMk .U64 t.cursor.offset.val = ok t.cursor.offset := by
      rw [checkedMk t.cursor.offset.hBounds]
      exact congrArg ok (UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq _))
    cases h : t.snapshot <;>
      simp [transfer.Task.after_pull, poll, afterPull, pending, h, core.option.Option.as_ref,
        core.option.Option.is_some_and,
        transfer.Task.after_pull.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PendingSnapshotBool.call_once,
        core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from,
        perform, num]
    split <;> simp [num]

def resolve : Signal transfer.Ending → Result (Option transfer.End)
  | .close e => do
      let v ← transfer.End.received e
      ok (some v)
  | _ => ok none

theorem winner {ready : Signal transfer.Ending → Prop} {step signal result}
    (wins : Wins ready step signal result) :
    ready signal ∧ resolve signal = ok (match result with
      | .stop e => some (ending e)
      | .retry => none) := by
  have got (e : Option transfer.Ending) : resolve (.close e) = ok (some (ending e)) := by
    cases e <;> simp [resolve, transfer.End.received, core.option.Option.map_or, ending,
      transfer.P.Insts.CoreOpsFunctionFnOnceTupleEndingEnd.call_once, transfer.End.Frame.constructor]
  cases wins <;> simp [*, show resolve (.notified) = ok none from rfl,
    show resolve (.drained) = ok none from rfl, show ∀ t, resolve (.timer t) = ok none from fun _ => rfl]

def eligible (w : writer.Writer) (t : transfer.Task) : Prop :=
  beforePull (E := transfer.Ending) none (V2.Writer.paused w.queued.val) (pending t) = none

theorem allowed {w t} (h : eligible w t) :
    before w t (.Err .Empty) = ok (.Poll, t) ∧ t.priority = ok false := by
  constructor
  · rw [gate, closing, h]
  · rw [priority]
    unfold eligible beforePull at h
    cases snap : t.snapshot <;> simp [pending, snap] at h ⊢
    split_ifs at h; simp_all

theorem afterOffer (w : writer.Writer) (t : transfer.Task) (f : WriterProof.Frame)
    (rx : WriterProof.Outcome) (room : w.queued.val + f.val.length ≤ Std.Usize.max)
    (limit : V2.Writer.highWater + 4 * w.max_frame.val ≤ Std.Usize.max)
    (high : V2.Writer.highWater < w.queued.val + f.val.length) :
    ∃ accepted out next, w.send f false rx WriterProof.blank = ok (accepted, out) ∧
      (next : writer.Writer).queued.val =
        (WriterProof.observed w.queued.val false accepted out).queued ∧
      next.max_frame = w.max_frame ∧ before next t (.Err .Empty) = ok (.Drain, t) := by
  obtain ⟨accepted, out, call, obs, _⟩ := WriterProof.offer w f false rx room limit
  obtain ⟨n, _, hn⟩ := checkedSum w.queued f.len (by scalar_tac) rfl
  refine ⟨accepted, out, ⟨w.max_frame, n⟩, call, ?_, rfl, ?_⟩
  · simp [obs, V2.Writer.send, WriterProof.bytes, hn]
  · simp [gate, beforePull, closing, V2.Writer.paused, hn, high, perform]

theorem recoveryGate (w : writer.Writer) (old : transfer.Task)
    (h : eligible w old) (room : RoomForHistory old) (load tx : Bool) :
    before w old (.Err .Empty) = ok (.Poll, old) ∧
    after w old .Gap load tx =
      if old.snapshot.any (·.after_gap) then ok (.Stop (.Frame (.Error .TooSlow "")), old)
      else ok (.Recover (some old.cursor.offset), old) := by
  refine ⟨(allowed h).1, ?_⟩
  rw [branch _ _ _ _ _ room]
  have num : UScalar.tryMk .U64 old.cursor.offset.val = ok old.cursor.offset := by
    rw [checkedMk old.cursor.offset.hBounds]
    exact congrArg ok (UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq _))
  cases snap : old.snapshot with
  | none => simp [afterPull, poll, pending, snap, perform, num]
  | some p => cases gap : p.after_gap <;> simp [afterPull, poll, pending, snap, gap, perform, num]

theorem restart {T : Type} (w : writer.Writer) (old fresh : transfer.Task) (b : Bytes) (session : T)
    (h : eligible w old) (prior : RoomForHistory old) (loss : old.snapshot.any (·.after_gap) = false)
    (room : Room b.slice 10#usize) (valid : readyEnd (octets b.val) ≠ none)
    (positive : 0 < fresh.max_frame.val)
    (fits : b.val.length + min fresh.max_frame.val 65536 ≤ Std.Usize.max)
    (space : fresh.writer.val.length + b.val.length + 3 ≤ Std.Usize.max) :
    let gap := some old.cursor.offset
    before w old (.Err .Empty) = ok (.Poll, old) ∧
    after w old .Gap false false = ok (.Recover gap, old) ∧
    ∃ r n u, transfer.boundary b = ok (.Ok r) ∧
      transfer.advertise b fresh.cursor session = ok (fresh.cursor, session, some n) ∧
      fresh.begin b r gap = ok u ∧ cut u = cut fresh ∧
      ∀ later : writer.Writer, later.over_high_water = ok false →
        before later u (.Err .Empty) = ok (.Poll, u) ∧
        after later u .Gap false false = ok (.Stop (.Frame (.Error .TooSlow "")), u) := by
  intro gap
  obtain ⟨ready, recover⟩ := recoveryGate w old h prior false false
  obtain ⟨r, n, out, chunks, scanned, adv, begin, _, count, legal⟩ :=
    start fresh b session gap room valid positive (by omega)
  refine ⟨ready, by simpa [loss] using recover, r, n, _, scanned, adv, begin, rfl, ?_⟩
  intro later next
  have le : r.val ≤ b.val.length := by simpa [image, octets] using (scanBounds legal.1).2
  have pause := ok_injective ((WriterProof.pause later).symm.trans next)
  let u := {fresh with writer := out, snapshot := some ⟨b, r, 0#usize, gap.isSome⟩}
  have can : eligible later u := by
    simp [eligible, beforePull, u, pending, Server.historyDue, pause]
  have safe : RoomForHistory u := by
    intro p active
    simp only [u, Option.some.injEq] at active
    subst p
    simp [u, le]
    omega
  exact recoveryGate later u can safe false false

def chunkPaused (w : writer.Writer) : Result Bool := do
  let pause ← w.over_high_water
  transfer.before_chunk pause

theorem chunkGate (w : writer.Writer) :
    chunkPaused w = ok (V2.Writer.paused w.queued.val) := by
  simp [chunkPaused, WriterProof.pause, transfer.before_chunk]
  cases V2.Writer.paused w.queued.val <;> rfl

theorem bootstrap (result : core.result.Result Unit transfer.End) :
    transfer.boot_result result = ok (match result with
      | .Err e => some e
      | .Ok _ => none) := by
  cases result <;> rfl

theorem interrupted {ready : Signal transfer.Ending → Prop} {e}
    (w : writer.Writer) (high : V2.Writer.highWater < w.queued.val)
    (available : ready (.close e)) :
    chunkPaused w = ok true ∧ Wins ready .awaitDrain (.close e) (.stop e) ∧
    ∃ stop, resolve (.close e) = ok (some stop) ∧
      transfer.boot_result (.Err stop) = ok (some (ending e)) := by
  have wins := Wins.pressureClose available
  exact ⟨by simp [chunkGate, V2.Writer.paused, high], wins, ending e,
    (winner wins).2, bootstrap _⟩

end WriterServeProof
