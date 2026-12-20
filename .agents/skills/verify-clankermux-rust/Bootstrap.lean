import V2.Client
import Held.Funs

open Aeneas Aeneas.Std Result client

namespace Bootstrap

variable {H : Type} (h : Handler H) (d : core.default.Default H)

def streamKind : V2.StreamFrame → client.proto.frame.FrameType
  | .output => .Output
  | .resized => .Resized
  | .exited => .Exited

def len (f : Frame) := f.payload.val.length

theorem limits :
    MAX_HELD_BYTES = ok 4194304#usize ∧ (4194304#usize).val = V2.Client.heldLimit ∧
    core.mem.size_of Frame = ok 40#usize := by
  refine ⟨?_, by unfold V2.Client.heldLimit; scalar_tac, rfl⟩
  have mul (x y z : Std.Usize) (eq : x.val * y.val = z.val) : x * y = ok z := by
    have spec := UScalar.mul_spec (x := x) (y := y) (by rw [eq]; scalar_tac)
    cases run : x * y <;> simp [run] at spec ⊢
    exact UScalar.eq_of_val_eq (by scalar_tac)
  simp only [MAX_HELD_BYTES, mul 4#usize 1024#usize 4096#usize (by scalar_tac),
    mul 4096#usize 1024#usize 4194304#usize (by scalar_tac), bind_ok]

include h d

theorem ending (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge) :
    s.end h d = ok {s with state := .Ended (match decoder.into with | .Ok t => some t | .Err _ => none)} := by
  cases i : decoder.into <;> simp [i, Attachment.end, core.mem.replace, boot, Decoder.into_terminal, core.result.Result.ok]

theorem immediate (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge)
    (frame : Frame) (tag : frame.header.frame_type = .Output)
    (empty : held.val = []) (emit after : Record) (res : core.result.Result Unit client.Error)
    (stream : s.stream h d frame emit = ok (res, s, after)) :
    s.handle h d frame emit = ok (res, s, after) := by
  rw [Attachment.handle]
  simp only [tag, boot]
  cases res <;> simp [alloc.vec.Vec.is_empty, empty, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, client.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,
    stream, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def staged {H : Type} (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (frame : Frame) (emit : Record) (h : Handler H) (d : core.default.Default H) :
    Result ((core.result.Result Unit client.Error) × (Attachment H) × Record) := do
  let width ← core.mem.size_of Frame
  let n ← alloc.vec.Vec.len frame.payload + width
  let cap ← MAX_HELD_BYTES
  let room ← cap - charge
  if n > room then
    let last ← s.end h d
    ok (.Err (.Desync ""), last, emit)
  else
    let bytes ← charge + n
    let v ← held.push frame
    ok (.Ok (), {s with state := .Bootstrapping decoder v bytes}, emit)

theorem pending (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge)
    (frame : Frame) {kind : V2.StreamFrame} (tag : frame.header.frame_type = streamKind kind)
    (hold : kind ≠ .output ∨ held.val ≠ []) (emit : Record) :
    s.handle h d frame emit = staged s decoder held charge frame emit h d := by
  rw [Attachment.handle]
  cases kind <;> by_cases e : held.val = [] <;>
    simp [e] at hold <;>
    simp [tag, streamKind, boot, staged, alloc.vec.Vec.is_empty, e, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, client.proto.frame.FrameType.Insts.CoreCmpPartialEqFrameType.eq,
      client.proto.frame.FrameType.read_discriminant, core.convert.IntoFrom.into,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from]

def lengths (v : alloc.vec.Vec Frame) := v.val.map len

theorem buffered {width : Std.Usize} (layout : core.mem.size_of Frame = ok width)
    (positive : 0 < width.val) (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge)
    (frame : Frame) {kind : V2.StreamFrame} (tag : frame.header.frame_type = streamKind kind)
    (recorded : charge.val = V2.Client.charge width.val (lengths held))
    (within : charge.val ≤ V2.Client.heldLimit)
    (available : len frame + width.val ≤ Std.Usize.max)
    (hold : kind ≠ .output ∨ held.val ≠ []) (emit : Record) :
    let choice := V2.Client.receive width.val (lengths held) kind (len frame)
    (choice = .overflow ∧
      s.handle h d frame emit = ok (.Err (.Desync ""),
        {s with state := .Ended (match decoder.into with | .Ok t => some t | .Err _ => none)}, emit)) ∨
    (choice = .defer ∧ ∃ next n,
      s.handle h d frame emit = ok (.Ok (), {s with state := .Bootstrapping decoder next n}, emit) ∧
      next.val = held.val ++ [frame] ∧
      n.val = V2.Client.charge width.val (lengths next) ∧ n.val ≤ V2.Client.heldLimit) := by
  intro choice
  have notNow : ¬(kind = .output ∧ lengths held = []) := by simp [lengths]; tauto
  have room : (len frame) + width.val ≤ UScalar.max .Usize := by scalar_tac
  obtain ⟨cost, plus, amount⟩ := specResult (UScalar.add_spec
    (x := alloc.vec.Vec.len frame.payload) (y := width) room)
  obtain ⟨left, minus, remain, _⟩ := specResult (UScalar.sub_spec
    (x := 4194304#usize) (y := charge) (by rw [limits.2.1]; exact within))
  change cost.val = len frame + _ at amount
  have compare : cost > left ↔ V2.Client.heldLimit < V2.Client.charge width.val (lengths held ++ [len frame]) := by
    rw [V2.Client.charged, ← recorded, ← limits.2.1]
    rw [← limits.2.1] at within
    scalar_tac
  simp only [choice, V2.Client.receive, ite_eq_right notNow, pending h d s decoder held charge boot frame tag hold,
    staged, layout, limits.1, plus, minus, bind_ok]
  by_cases over : cost > left
  · left
    simp [over, not_le.mpr (compare.mp over), ending h d s decoder held charge boot]
  right
  have fits := le_of_not_gt (mt compare.mpr over)
  have slots : held.val.length < Std.Usize.max := by
    unfold V2.Client.charge lengths at recorded
    have cells := Nat.le_mul_of_pos_right held.val.length positive
    simp only [List.length_map] at recorded
    rw [← limits.2.1] at within
    scalar_tac
  obtain ⟨next, push, list⟩ := specResult (alloc.vec.Vec.push_spec held frame slots)
  rw [V2.Client.charged, ← recorded, ← limits.2.1] at fits
  obtain ⟨n, add, val⟩ := specResult (UScalar.add_spec (x := charge) (y := cost) (by scalar_tac))
  have charged : n.val = V2.Client.charge width.val (lengths next) := by
    simp only [lengths, list, List.map_append, List.map_cons, List.map_nil, V2.Client.charged]
    change _ = V2.Client.charge width.val (lengths held) + _
    rw [← recorded]
    scalar_tac
  exact ⟨ite_eq_left (le_of_not_gt (mt compare.mpr over)), next, n, by simp [over, add, push], list,
    charged, by rw [← limits.2.1]; scalar_tac⟩

def succeeded {α : Type} : core.result.Result α Unit → Bool
  | .Ok _ => true
  | .Err _ => false

def exited (s : Attachment H) : Bool :=
  match s.session.map client.proto.message.Session.status with
  | some .Exited => true
  | _ => false

theorem finish (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge) :
    let outcome := V2.Client.finish decoder.terminal.isSome (succeeded decoder.drain)
      decoder.finished (succeeded decoder.into) (exited s)
    s.snapshot_end h d = ok (match outcome, decoder.into with
      | .stream, .Ok t => (.Ok held, {s with state := .Streaming t})
      | .ended, .Ok t => (.Ok held, {s with state := .Ended (some t)})
      | _, _ => (.Err (.Protocol ""), {s with state := .Opening})) := by
  rcases decoder with ⟨term, drain, finished, into⟩
  simp [Attachment.snapshot_end, boot, core.mem.replace,
    Decoder.impl.terminal, core.option.Option.as_mut, core.option.Option.is_none,
    Decoder.drain_pages, Decoder.impl.finished, Decoder.into_terminal, core.result.Result.map_err,
    V2.Client.finish, core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  cases term <;> simp
  cases drain <;> simp [succeeded, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    P.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once, engine,
    core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  cases finished <;> simp
  cases into <;> simp [
    Attachment.snapshot_end.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once,
    core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  unfold exited
  cases s.session with
  | none => simp [client.core.option.Option.as_ref, core.option.Option.map]
  | some x =>
    cases status : x.status <;> simp [client.core.option.Option.as_ref, core.option.Option.map, status,
      Attachment.snapshot_end.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0SessionStatus.call_once]

theorem rejectedEnd (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge)
    (frame : Frame) (tag : frame.header.frame_type = .SnapshotEnd)
    (rejected : V2.Client.finish decoder.terminal.isSome (succeeded decoder.drain)
      decoder.finished (succeeded decoder.into) (exited s) = .rejected) (emit : Record) :
    s.handle h d frame emit = ok (.Err (.Protocol ""), {s with state := .Opening}, emit) := by
  have result := finish h d s decoder held charge boot
  simp only [rejected] at result
  rw [Attachment.handle]
  simp [tag, result, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem unexpectedEnd (s : Attachment H)
    (outside : ∀ d v n, s.state ≠ .Bootstrapping d v n)
    (frame : Frame) (tag : frame.header.frame_type = .SnapshotEnd) (emit : Record) :
    s.handle h d frame emit = ok (.Err (.Protocol ""), s, emit) := by
  rw [Attachment.handle]
  cases mode : s.state
  case Bootstrapping d v n => exact (outside d v n mode).elim
  all_goals simp [tag, Attachment.snapshot_end, mode, core.convert.IntoFrom.into,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  all_goals rw [← mode]

theorem attempt (s : Attachment H) (frame : Frame) (emit : Record)
    (fits : emit.attempted.val.length < Std.Usize.max) :
    ∃ next : Record, s.stream h d frame emit = ok
      ((if next.error_at.map UScalar.val = some next.attempted.val.length then .Err (.Desync "")
      else .Ok ()), s, next) ∧ next.attempted.val = emit.attempted.val ++ [frame] ∧
      next.error_at = emit.error_at := by
  obtain ⟨more, pushed, items⟩ := specResult (alloc.vec.Vec.push_spec emit.attempted frame fits)
  have copy : alloc.vec.CloneVec.clone core.clone.CloneU8 frame.payload = ok frame.payload := by
    simp [alloc.vec.CloneVec.clone, Slice.clone, cloneBytes]
  refine ⟨⟨more, emit.error_at⟩, ?_, items, rfl⟩
  simp [Attachment.stream, copy, pushed, core.convert.IntoFrom.into,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  cases emit.error_at <;> simp
  split_ifs <;> first | rfl | scalar_tac

theorem firstOutput (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge)
    (frame : Frame) (tag : frame.header.frame_type = .Output) (empty : held.val = [])
    (emit : Record) (room : emit.attempted.val.length < Std.Usize.max) :
    (∀ width, V2.Client.receive width (lengths held) .output (len frame) = .dispatch) ∧
    ∃ next : Record, s.handle h d frame emit = ok
      ((if emit.error_at.map UScalar.val = some (emit.attempted.val.length + 1) then .Err (.Desync "")
      else .Ok ()), s, next) ∧ next.attempted.val = emit.attempted.val ++ [frame] := by
  obtain ⟨next, run, seen, idx⟩ := attempt h d s frame emit room
  simp only [idx, seen, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at run
  exact ⟨fun _ => (V2.Client.dispatch _ _ _ _).mpr ⟨rfl, by simp [lengths, empty]⟩,
    next, immediate h d s decoder held charge boot frame tag empty emit next _ run, seen⟩

def tagged (f : Frame) : Prop := ∃ k, f.header.frame_type = streamKind k

theorem direct (s : Attachment H) (t : Terminal H) (live : s.state = .Streaming t)
    (frame : Frame) (tag : tagged frame) (emit after : Record) (res : core.result.Result Unit client.Error)
    (stream : s.stream h d frame emit = ok (res, s, after)) :
    s.handle h d frame emit = ok (res, s, after) := by
  obtain ⟨k, kind⟩ := tag
  rw [Attachment.handle]
  cases k <;> cases res <;> simp [kind, streamKind, live, stream, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def endsAt (r : Record) (n total : Nat) : Prop :=
  match r.error_at with
  | none => total ≤ n
  | some i => i.val = r.attempted.val.length + n + 1

def replayResult (n total : Nat) : core.result.Result Unit client.Error :=
  if n < total then .Err (.Desync "") else .Ok ()

theorem replay (s : Attachment H) (t : Terminal H) (live : s.state = .Streaming t)
    (held : alloc.vec.into_iter.IntoIter Frame) (frames : List Frame) (read : held.val = frames)
    (tags : ∀ f ∈ frames, tagged f) (emit : Record)
    (room : emit.attempted.val.length + frames.length ≤ Std.Usize.max)
    (n : Nat) (ends : endsAt emit n frames.length) :
    ∃ next, Attachment.handle_loop h d held s emit =
        ok (replayResult n frames.length, s, next) ∧
      next.attempted.val = emit.attempted.val ++ V2.Client.replay frames n := by
  induction frames generalizing held emit n with
  | nil =>
    refine ⟨emit, ?_, by simp [V2.Client.replay]⟩
    simp only [Attachment.handle_loop.eq_def h d held, alloc.vec.into_iter.IteratorIntoIter.next]
    split <;> simp_all [replayResult]
  | cons f fs ih =>
    have taken : ∃ rest : alloc.vec.into_iter.IntoIter Frame,
        alloc.vec.into_iter.IteratorIntoIter.next held = ok (some f, rest) ∧ rest.val = fs := by
      simp [alloc.vec.into_iter.IteratorIntoIter.next]
      split <;> simp_all
      exact ⟨_, rfl, by simp⟩
    obtain ⟨rest, step, data⟩ := taken
    simp only [List.length_cons] at room ends
    obtain ⟨after, attempt, items, error⟩ := attempt h d s f emit (by omega)
    have run := direct h d s t live f (tags f (by simp)) emit after _ attempt
    have count : after.attempted.val.length = emit.attempted.val.length + 1 := by simp [items]
    simp only [Attachment.handle_loop.eq_def h d held, step, bind_ok]
    cases n with
    | zero =>
      have stopped : after.error_at.map UScalar.val = some after.attempted.val.length := by
        rw [error, count]
        unfold endsAt at ends
        cases err : emit.error_at <;> simp [err] at ends ⊢
        exact ends
      exact ⟨after, by simp [run, stopped, replayResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        by simp [V2.Client.replay, items]⟩
    | succ n =>
      have clear : after.error_at.map UScalar.val ≠ some after.attempted.val.length := by
        rw [error, count]
        unfold endsAt at ends
        cases err : emit.error_at <;> simp [err] at ends ⊢; omega
      have more : endsAt after n fs.length := by
        unfold endsAt at ends ⊢
        rw [error, count]
        cases err : emit.error_at <;> simp [err] at ends ⊢ <;> omega
      obtain ⟨next, go, seen⟩ := ih rest data (fun f mem => tags f (by simp [mem]))
        after (by omega) n more
      exact ⟨next, by simp [run, clear, core.result.Result.Insts.CoreOpsTry.branch, go, replayResult],
        by simp [seen, items, V2.Client.replay]⟩

theorem drain (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge)
    (frame : Frame) (tag : frame.header.frame_type = .SnapshotEnd)
    (t : Terminal H) (transfer : decoder.into = .Ok t)
    (visible : decoder.terminal.isSome) (drainOk : decoder.drain = .Ok ())
    (finished : decoder.finished) (active : exited s = false)
    (tags : ∀ f ∈ held.val, tagged f) (emit : Record)
    (empty : emit.attempted.val = []) (n : Nat) (ends : endsAt emit n held.val.length) :
    ∃ next, s.handle h d frame emit =
        ok (replayResult n held.val.length, {s with state := .Streaming t}, next) ∧
      next.attempted.val = V2.Client.replay held.val n := by
  let live := {s with state := .Streaming t}
  have complete := finish h d s decoder held charge boot
  simp only [visible, drainOk, transfer, finished, V2.Client.finish, active, succeeded,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte] at complete
  have room : emit.attempted.val.length + held.val.length ≤ Std.Usize.max := by
    rw [empty, List.length_nil, Nat.zero_add]
    change (alloc.vec.Vec.len held).val ≤ Std.Usize.max
    scalar_tac
  obtain ⟨next, run, calls⟩ :=
    replay h d live t rfl held held.val rfl tags emit room n ends
  refine ⟨next, ?_, by simpa [empty] using calls⟩
  rw [Attachment.handle]
  simp [tag, complete, core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.IntoIteratorVec.into_iter]
  exact (bind_ok (α := alloc.vec.into_iter.IntoIter Frame) held
    (fun it => Attachment.handle_loop h d it live emit)).trans run

def invalid {H : Type} : State H → Prop
  | .Opening | .Ended _ => True
  | _ => False

theorem inactive (s : Attachment H) (idle : invalid s.state) (frame : Frame)
    (tag : tagged frame) (emit : Record) :
    s.handle h d frame emit = ok (.Err (.Protocol ""), s, emit) := by
  obtain ⟨k, kind⟩ := tag
  rw [Attachment.handle]
  cases mode : s.state <;> simp [mode, invalid] at idle
  all_goals cases k <;> simp [kind, streamKind, core.fmt.rt.Argument.new_debug, core.fmt.Arguments.new, alloc.fmt.format, core.hint.must_use, core.fmt.rt.Argument, core.fmt.Arguments]

theorem rejectHeld (s : Attachment H) (idle : invalid s.state)
    (held : alloc.vec.into_iter.IntoIter Frame) (f : Frame) (fs : List Frame)
    (read : held.val = f :: fs) (tag : tagged f) (emit : Record) :
    Attachment.handle_loop h d held s emit = ok (.Err (.Protocol ""), s, emit) := by
  have next : ∃ rest : alloc.vec.into_iter.IntoIter Frame,
      alloc.vec.into_iter.IteratorIntoIter.next held = ok (some f, rest) := by
    simp [alloc.vec.into_iter.IteratorIntoIter.next]
    split <;> simp_all
    exact ⟨_, rfl⟩
  obtain ⟨rest, step⟩ := next
  simp only [Attachment.handle_loop.eq_def h d held, step, bind_ok]
  simp [inactive h d s idle f tag emit, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem completedExit (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.into_iter.IntoIter Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge)
    (frame : Frame) (tag : frame.header.frame_type = .SnapshotEnd)
    (t : Terminal H) (transfer : decoder.into = .Ok t)
    (visible : decoder.terminal.isSome) (drainOk : decoder.drain = .Ok ())
    (finished : decoder.finished) (ended : exited s)
    (tags : ∀ f ∈ held.val, tagged f) (emit : Record) :
    s.handle h d frame emit = ok ((if held.val = [] then .Ok () else .Err (.Protocol "")),
      {s with state := .Ended (some t)}, emit) := by
  have complete := finish h d s decoder held charge boot
  simp only [visible, drainOk, transfer, finished, V2.Client.finish, ended, succeeded,
    Bool.and_self, ↓reduceIte] at complete
  rw [Attachment.handle]
  simp [tag, complete, core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.IntoIteratorVec.into_iter]
  cases read : held.val with
  | nil =>
    have empty : ∀ (it : alloc.vec.into_iter.IntoIter Frame), it.val = [] →
        alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it) := by
      intro it e
      simp [alloc.vec.into_iter.IteratorIntoIter.next]
      split <;> simp_all
    simp [Attachment.handle_loop.eq_def h d held, empty held read]
  | cons head tail =>
    exact rejectHeld h d {s with state := .Ended (some t)} trivial held head tail read
      (tags _ (by simp [read])) emit

inductive Defers (emit : Record) : Attachment H → List Frame → Attachment H → Prop where
  | empty (s : Attachment H) : Defers emit s [] s
  | add {s m t : Attachment H} {f : Frame} {fs : List Frame}
      (step : s.handle h d f emit = ok (.Ok (), m, emit))
      (more : Defers emit m fs t) : Defers emit s (f :: fs) t

def QueueStart (prior : List Frame) : List Frame → Prop
  | [] => True
  | f :: _ => prior ≠ [] ∨ f.header.frame_type ≠ .Output

theorem accumulate {width : Std.Usize} (layout : core.mem.size_of Frame = ok width)
    (positive : 0 < width.val) (s : Attachment H) (decoder : Decoder H) (held : alloc.vec.Vec Frame)
    (charge : Std.Usize) (boot : s.state = .Bootstrapping decoder held charge)
    (recorded : charge.val = V2.Client.charge width.val (lengths held))
    (frames : List Frame) (tag : ∀ f ∈ frames, tagged f)
    (queue : QueueStart held.val frames)
    (fits : V2.Client.charge width.val ((held.val ++ frames).map len) ≤ V2.Client.heldLimit)
    (emit : Record) :
    ∃ t final cost, Defers h d emit s frames t ∧
      t.session = s.session ∧ t.state = .Bootstrapping decoder final cost ∧ final.val = held.val ++ frames ∧
      cost.val = V2.Client.charge width.val (lengths final) ∧
      t = {s with state := .Bootstrapping decoder final cost} := by
  induction frames generalizing s held charge with
  | nil => exact ⟨s, held, charge, .empty _, rfl, boot, by simp, recorded, by rw [← boot]⟩
  | cons f fs ih =>
    obtain ⟨kind, code⟩ := tag f (by simp)
    have hold : kind ≠ .output ∨ held.val ≠ [] := by
      simp only [QueueStart, code] at queue
      cases kind <;> simp [streamKind] at queue ⊢; tauto
    have growing : V2.Client.charge width.val (lengths held ++ [len f]) ≤ V2.Client.heldLimit := by
      unfold lengths V2.Client.charge at *
      simp [Nat.add_mul] at fits ⊢
      omega
    have prior := growing
    rw [V2.Client.charged, ← recorded] at prior
    have small : len f + width.val ≤ Std.Usize.max := by
      rw [← limits.2.1] at prior
      scalar_tac
    rcases buffered h d layout positive s decoder held charge boot f code recorded
        (by omega) small hold emit with fail | ⟨_, next, n, step, list, amount, _⟩
    · simp [V2.Client.receive, growing] at fail
      split at fail <;> simp_all
    have first : QueueStart next.val fs := by cases fs <;> simp [QueueStart, list]
    obtain ⟨t, final, cost, more, valid, state, content, val, unchanged⟩ :=
      ih {s with state := .Bootstrapping decoder next n} next n rfl amount (fun a mem => tag a (by simp [mem])) first
        (by simpa only [list, List.append_assoc, List.cons_append, List.nil_append] using fits)
    exact ⟨t, final, cost, .add step more, valid, state, by simp [content, list], val, unchanged⟩

theorem replayQueue {width : Std.Usize} (layout : core.mem.size_of Frame = ok width)
    (positive : 0 < width.val) (s : Attachment H) (decoder : Decoder H)
    (boot : s.state = .Bootstrapping decoder (.new _) 0#usize)
    (frame : Frame) (tag : frame.header.frame_type = .SnapshotEnd)
    (t : Terminal H) (transfer : decoder.into = .Ok t)
    (visible : decoder.terminal.isSome) (drainOk : decoder.drain = .Ok ())
    (finished : decoder.finished) (active : exited s = false)
    (frames : List Frame) (tags : ∀ f ∈ frames, tagged f) (queue : QueueStart [] frames)
    (fits : V2.Client.charge width.val (frames.map len) ≤ V2.Client.heldLimit)
    (emit : Record) (empty : emit.attempted.val = []) (n : Nat)
    (ends : endsAt emit n frames.length) :
    ∃ held next, Defers h d emit s frames held ∧ held.handle h d frame emit =
        ok (replayResult n frames.length, {held with state := .Streaming t}, next) ∧
      next.attempted.val = V2.Client.replay frames n := by
  obtain ⟨held, final, cost, deferred, valid, ready, read, _⟩ :=
    accumulate h d layout positive s decoder _ _ boot (by simp [V2.Client.charge, lengths]) frames tags
      (by simpa using queue) (by simpa using fits) emit
  have data : final.val = frames := by simpa using read
  have still : exited held = false := by
    unfold exited
    rw [valid]
    exact active
  obtain ⟨next, go, observed⟩ := drain h d held decoder final cost ready frame tag t
    transfer visible drainOk finished still (by rwa [data]) emit empty n (by rwa [data])
  exact ⟨held, next, deferred, by rwa [data] at go, by rwa [data] at observed⟩

namespace Example

private def session : client.proto.message.Session :=
  ⟨"a", "a", .Running, .new _, "/", some 1#u32, 80#u16, 24#u16, "", "", .Keep, "", none,
    none, 0#u64, 0#u64, .new _, none, none, none, ⟨.Latest, none⟩⟩

private def decoder : Decoder Unit := ⟨some (), .Ok (), true, .Ok ()⟩
private def opened (held : alloc.vec.Vec Frame) (n : Std.Usize) : Attachment Unit :=
  ⟨"one", 1024#usize, .Bootstrapping decoder held n, ⟨"one", 0#u64, 0#u64⟩, some session⟩

private def finish : Frame := ⟨⟨.SnapshotEnd, 1#u32, 0#u32⟩, .new _⟩
private def resize : Frame :=
  ⟨⟨.Resized, 1#u32, 40#u32⟩, ⟨toStr "{\"seq\":1,\"offset\":0,\"cols\":90,\"rows\":24}"⟩⟩
private def a : Frame :=
  ⟨⟨.Output, 1#u32, 9#u32⟩, .from
    [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,97#u8] (by scalar_tac)⟩
private def b : Frame :=
  ⟨⟨.Output, 1#u32, 9#u32⟩, .from
    [1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,98#u8] (by scalar_tac)⟩

private def frames : alloc.vec.Vec Frame := .from [resize, a, b] (by scalar_tac)

private def Attempts (failure : Option Std.Usize) (seen : List Frame)
    (res : core.result.Result Unit client.Error) : Prop :=
  ∃ held after, Defers ⟨⟩ ⟨ok ()⟩ ⟨.new _, failure⟩ (opened (.new _) 0#usize) frames.val held ∧
    Attachment.handle ⟨⟩ ⟨ok ()⟩ held finish ⟨.new _, failure⟩ =
      ok (res, {held with state := .Streaming ()}, after) ∧ after.attempted.val = seen

omit h d in
theorem replay :
    Attempts none [resize, a, b] (.Ok ()) ∧
    Attempts (some 2#usize) [resize, a] (.Err (.Desync "")) := by
  have tags : ∀ f ∈ frames.val, tagged f := by
    simp only [frames, alloc.vec.Vec.from_val, List.mem_cons, List.not_mem_nil, or_false]
    rintro f (rfl | rfl | rfl)
    · exact ⟨.resized, rfl⟩
    · exact ⟨.output, rfl⟩
    · exact ⟨.output, rfl⟩
  have room : V2.Client.charge 40 (frames.val.map len) ≤ V2.Client.heldLimit := by
    simp [V2.Client.charge, V2.Client.heldLimit, frames, len, resize, a, b, toStr]
    simp [alloc.vec.Vec.val]
    rw [ByteArray.length_toList]
    decide +kernel
  have tested (failure : Option Std.Usize) (n : Nat)
      (stop : endsAt ⟨.new _, failure⟩ n frames.val.length) :=
    replayQueue ⟨⟩ ⟨ok ()⟩ limits.2.2 (by scalar_tac) (opened (.new _) 0#usize) decoder rfl finish rfl ()
      rfl rfl rfl rfl rfl frames.val tags (by simp [frames, QueueStart, resize])
      room ⟨.new _, failure⟩ (by simp) n stop
  constructor
  · simpa [frames, Attempts, V2.Client.replay, replayResult] using
      tested none 3 (by simp [endsAt, frames])
  · simpa [frames, Attempts, V2.Client.replay, replayResult] using
      tested (some 2#usize) 1 (by simp [endsAt])

end Example
end Bootstrap
