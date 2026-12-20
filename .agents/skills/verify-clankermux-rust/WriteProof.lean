import WriteTurn.Funs
import V2.Write
import InputProof

open Aeneas Aeneas.Std Result pty_writer
open InputProof (octets Bytes)

namespace WriteProof

abbrev Writes := alloc.vec.Vec Bytes

def step : Step → V2.Input.Step
  | .Refused => .refused
  | .Closed => .closed
  | .Stall => .blocked
  | .Failed => .failed
  | .Written n => .wrote n.val

def count (event : Bool) := if event then 1#usize else 0#usize

def completion (sent : Bool) (callback : Nat × Bool) : pty_writer.Completion :=
  ⟨callback.1, count sent, callback.2⟩

theorem callbackFields (sent : Bool) (key : Nat) (available : Bool) :
    (completion sent (key, available)).key = key ∧
    (completion sent (key, available)).calls.val = (if sent then 1 else 0) ∧
    (completion sent (key, available)).open = available := by
  cases sent <;> simp [completion, count]

def log (v : Writes) := v.val.map octets

def loop (m : Writer) (bytes : Bytes) (off : Std.Usize) (sender : Option (Nat × Bool))
    (writes : List (List UInt8)) (completed : Bool) (rest : List Step) : Prop :=
  ∃ out : Writer,
    write_input_loop m bytes 0#usize (sender.map (completion false)) off =
      ok (out, count completed, sender.map (completion completed)) ∧
    out.steps.val.reverse = rest ∧ log out.writes = log m.writes ++ writes

theorem complete (m : Writer) (bytes : Bytes) (off : Std.Usize) (sender : Option (Nat × Bool))
    (endOfBytes : off.val = (octets bytes).length) :
    loop m bytes off sender [] true m.steps.val.reverse := by
  have done : ¬ off < alloc.vec.Vec.len bytes := by simp [octets] at endOfBytes; scalar_tac
  have plus : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨_, run, n⟩ := specResult (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  refine ⟨m, ?_, rfl, by simp⟩
  rw [write_input_loop.eq_def, ite_eq_right done]
  cases sender with
  | none => simp [pty_writer.drop, count, plus]
  | some callback =>
    rcases callback with ⟨key, openAck⟩
    cases openAck <;> simp [pty_writer.drop, pty_writer.Completion.send, completion, count, plus]

theorem append (bytes : Bytes) (off : Std.Usize) (writes : Writes)
    (left : off.val < (octets bytes).length) (room : writes.val.length < Std.Usize.max) :
    ∃ s v out,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
        bytes ⟨off⟩ = ok s ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v ∧
      writes.push v = ok out ∧
      out.val.length = writes.val.length + 1 ∧
      log out = log writes ++ [(octets bytes).drop off.val] := by
  simp [octets] at left
  obtain ⟨s, read, sub, _⟩ := specResult (alloc.vec.Vec.index_RangeFrom_spec bytes ⟨off⟩ (by scalar_tac))
  obtain ⟨v, copy, same⟩ := specResult (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by intros; rfl))
  obtain ⟨out, push, ordered⟩ := specResult (alloc.vec.Vec.push_spec writes v room)
  have ss : v.val = bytes.val.drop off.val := by change v.slice.val = _; rw [← same]; exact sub
  exact ⟨s, v, out, read, copy, push, by simp [ordered], by simp [log, octets, ordered, ss]⟩

theorem next (m : Writer) (s : Step) (ss : List Step) (front : m.steps.val.reverse = s :: ss) :
    ∃ v : alloc.vec.Vec Step, v.val.reverse = ss ∧
      pty_writer.alloc.vec.Vec.pop alloc.alloc.Global m.steps = ok (some s, v) := by
  have eq : m.steps.val = ss.reverse ++ [s] := by rw [← List.reverse_reverse m.steps.val, front]; simp
  exact ⟨.from ss.reverse (by have := m.steps.property; rw [eq] at this; simp_all; omega), by simp,
    by simp [pty_writer.alloc.vec.Vec.pop, eq]⟩

def after (s : Step) (m : Writer) (bytes : Bytes) (off : Std.Usize) (p : Std.Usize)
    (ack : Option pty_writer.Completion) (rest : alloc.vec.Vec Step) (out : Writes) :
    Result (Writer × Std.Usize × Option pty_writer.Completion) :=
  match s with
  | .Refused | .Closed => ok (⟨rest, m.writes⟩, p, ack)
  | .Failed => ok (⟨rest, out⟩, p, ack)
  | .Stall => write_input_loop ⟨rest, out⟩ bytes p ack off
  | .Written n =>
    match n.val with
    | 0 => ok (⟨rest, out⟩, p, ack)
    | _ => do let k ← off + n; write_input_loop ⟨rest, out⟩ bytes p ack k

theorem turn (m : Writer) (s : Step) (ss : List Step) (bytes : Bytes) (off : Std.Usize)
    (p : Std.Usize) (ack : Option pty_writer.Completion)
    (front : m.steps.val.reverse = s :: ss)
    (left : off.val < (octets bytes).length) (room : m.writes.val.length < Std.Usize.max) :
    ∃ v : alloc.vec.Vec Step, ∃ out : Writes, v.val.reverse = ss ∧
      out.val.length = m.writes.val.length + 1 ∧ log out = log m.writes ++ [(octets bytes).drop off.val] ∧
      write_input_loop m bytes p ack off = after s m bytes off p ack v out := by
  obtain ⟨v, rem, pop⟩ := next m s ss front
  obtain ⟨slice, copy, out, read, clone, push, len, ordered⟩ := append bytes off m.writes left room
  refine ⟨v, out, rem, len, ordered, ?_⟩
  have small : off < alloc.vec.Vec.len bytes := by simp [octets] at left; scalar_tac
  rw [write_input_loop.eq_def, ite_eq_left small]
  cases s <;> simp [after, Writer.writable, pop, core.option.Option.unwrap, Guard.ready,
    Readiness.is_write_closed, Guard.try_io,
    write_input.closure.Insts.CoreOpsFunctionFnOnceTupleFdResultUsizeTuple.call_once,
    Fd.get_ref, read, rustix.io.write, clone, push]
  case Written n =>
    cases n.val <;> rfl

theorem run (bytes : Bytes) {n steps writes finished}
    (valid : V2.Input.Run (octets bytes) n steps writes finished)
    (m : Writer) (off : Std.Usize) (sender : Option (Nat × Bool))
    (script rest : List Step) (program : m.steps.val.reverse = script ++ rest)
    (events : script.map step = steps) (pos : off.val = n)
    (room : m.writes.val.length + script.length ≤ Std.Usize.max) :
    loop m bytes off sender writes finished rest := by
  induction valid generalizing m off script with
  | complete =>
    simp at events; subst script; simp at program
    rw [← program]; exact complete m bytes off sender pos
  | stopped left stop =>
    cases script with
    | nil => simp at events
    | cons head tail =>
      simp at events; obtain ⟨rfl, rfl⟩ := events
      simp at room
      obtain ⟨v, out, rem, _, _, go⟩ := turn m head rest bytes off 0#usize
        (sender.map (completion false)) program (by omega) (by omega)
      refine ⟨⟨v, m.writes⟩, ?_, rem, by simp⟩
      rw [go]; cases head <;> simp [step] at stop <;> rfl
  | rejected left rejected =>
    cases script with
    | nil => simp at events
    | cons head tail =>
      simp at events; obtain ⟨rfl, rfl⟩ := events
      simp at room
      obtain ⟨v, out, rem, _, ordered, go⟩ := turn m head rest bytes off 0#usize
        (sender.map (completion false)) program (by omega) (by omega)
      refine ⟨⟨v, out⟩, ?_, rem, by simpa [pos] using ordered⟩
      rw [go]; cases head <;> simp [step] at rejected <;> simp [after, count, *]
  | blocked left _ ih =>
    cases script with
    | nil => simp at events
    | cons head tail =>
      simp at events; obtain ⟨first, suffix⟩ := events
      cases head <;> simp [step] at first
      simp at room
      obtain ⟨v, out, rem, len, ordered, go⟩ := turn m .Stall (tail ++ rest) bytes off
        0#usize (sender.map (completion false)) program (by omega) (by omega)
      obtain ⟨final, done, kept, logOk⟩ :=
        ih ⟨v, out⟩ off tail rem suffix pos (by simp; omega)
      refine ⟨final, go.trans done, kept, ?_⟩
      simpa [ordered, pos] using logOk
  | progress positive fits _ ih =>
    cases script with
    | nil => simp at events
    | cons head tail =>
      simp at events; obtain ⟨first, suffix⟩ := events
      cases head <;> simp [step] at first
      rename_i k
      simp at room
      obtain ⟨v, out, rem, len, ordered, go⟩ := turn m (.Written k) (tail ++ rest) bytes off
        0#usize (sender.map (completion false)) program (by omega) (by omega)
      have max : (octets bytes).length ≤ Std.Usize.max := by simp [octets]
      obtain ⟨next, add, sum⟩ := specResult (UScalar.add_spec (x := off) (y := k) (by scalar_tac))
      obtain ⟨final, done, kept, logOk⟩ :=
        ih ⟨v, out⟩ next tail rem suffix (by omega) (by simp; omega)
      refine ⟨final, ?_, kept, by simpa [ordered, pos] using logOk⟩
      rw [go, after]; cases h : k.val <;> first | omega | simp [add, done]

theorem write (bytes : Bytes) (m : Writer) (sender : Option (Nat × Bool))
    (script rest : List Step) (program : m.steps.val.reverse = script ++ rest)
    {writes : List (List UInt8)} {finished : Bool}
    (valid : V2.Input.Run (octets bytes) 0 (script.map step) writes finished)
    (room : m.writes.val.length + script.length ≤ Std.Usize.max) :
    ∃ out : Writer,
      write_input m bytes 0#usize (sender.map (completion false)) =
        ok (out, count finished, sender.map (completion finished)) ∧
      out.steps.val.reverse = rest ∧ log out.writes = log m.writes ++ writes ∧
      (finished → (script.map (V2.Input.accepted ∘ step)).sum = bytes.val.length) := by
  obtain ⟨out, ran, left, ordered⟩ :=
    run bytes valid m 0#usize sender script rest program rfl (by scalar_tac) room
  refine ⟨out, ran, left, ordered, ?_⟩
  intro completed
  subst finished
  simpa [octets] using V2.Input.total valid

structure Received where
  bytes : Bytes
  script : List Step
  sender : Option (Nat × Bool)

def receipt (r : Received) : V2.Input.Receipt :=
  ⟨octets r.bytes, r.script.map step, r.sender.map Prod.fst⟩

theorem receiptFields (r : Received) (writes : Writes) :
    (receipt r).bytes.map UInt8.toBitVec = r.bytes.val.map (fun x => x.bv) ∧
    (receipt r).ack = r.sender.map Prod.fst ∧
    (receipt r).ready.map (fun e => (e.ctorIdx, V2.Input.accepted e)) =
      r.script.map (fun e => (e.ctorIdx, match e with | .Written n => n.val | _ => 0)) ∧
    (log writes).map (List.map UInt8.toBitVec) =
      writes.val.map (fun v => v.val.map (fun x => x.bv)) := by
  refine ⟨(InputProof.unitFields r.bytes none).1, rfl, ?_, ?_⟩
  · rw [receipt, List.map_map]
    apply List.map_congr_left
    intro e _
    cases e <;> rfl
  rw [log, List.map_map]
  exact List.map_congr_left fun v _ => (InputProof.unitFields v none).1

def invoke (u : Received) (before after : Writer) (success : Bool) : Prop :=
  write_input before u.bytes 0#usize (u.sender.map (completion false)) =
    ok (after, count success, u.sender.map (completion success))

inductive Sequence : List Received → Writer → Writer → List (Option Nat) → Prop where
  | empty (w) : Sequence [] w w []
  | failure {u w w'} (stop : invoke u w w' false) : Sequence [u] w w' []
  | next {u rest w w' out acks} (first : invoke u w w' true)
      (more : Sequence rest w' out acks) :
      Sequence (u :: rest) w out (u.sender.map Prod.fst :: acks)

theorem ordered (rs : List Received) (m : Writer) {writes acks}
    (served : V2.Input.Served (rs.map receipt) writes acks)
    (program : m.steps.val.reverse = rs.flatMap Received.script)
    (room : m.writes.val.length + m.steps.val.length ≤ Std.Usize.max) :
    ∃ out, Sequence rs m out acks ∧ out.steps.val = [] ∧
      log out.writes = log m.writes ++ writes := by
  induction rs generalizing m writes acks with
  | nil =>
    cases served
    exact ⟨m, .empty m, by simpa using program, by simp⟩
  | cons u rest ih =>
    simp only [List.map_cons] at served
    simp only [List.flatMap_cons] at program
    have bound := congrArg List.length program
    simp at bound
    generalize r : List.map receipt rest = tail at served
    cases served with
    | failure stopped =>
      simp at r; subst rest; simp at bound
      obtain ⟨final, ran, left, logged, _⟩ := write u.bytes m u.sender u.script [] program stopped (by omega)
      exact ⟨final, .failure ran, by simpa using left, logged⟩
    | next success more =>
      rw [← r] at more
      obtain ⟨next, ran, left, logged, _⟩ :=
        write u.bytes m u.sender u.script _ program success (by omega)
      have ready := V2.Input.bound success
      have used := congrArg List.length logged
      have remain := congrArg List.length left
      simp [log, receipt] at ready used remain
      obtain ⟨final, tail, done, logged'⟩ := ih next more left (by omega)
      exact ⟨final, .next ran tail, done, by rw [logged', logged, List.append_assoc]⟩

namespace Example

private def ab : Bytes := .from [97#u8, 98#u8] (by scalar_tac)
private def cd : Bytes := .from [99#u8, 100#u8] (by scalar_tac)
private def first : Received := ⟨ab, [.Written 1#usize, .Stall, .Written 1#usize], some (13, false)⟩
private def last : Received := ⟨cd, [.Written 1#usize, .Failed], some (91, true)⟩
private def master : Writer := ⟨.from [.Failed, .Written 1#usize, .Written 1#usize, .Stall,
    .Written 1#usize] (by scalar_tac), .new _⟩

theorem retry :
    ∃ out, Sequence [first, last] master out [some 13] ∧ out.steps.val = [] ∧
      log out.writes = [[97, 98], [98], [98], [99, 100], [100]] := by
  have completed : V2.Input.Run (receipt first).bytes 0 (receipt first).ready
      [[97, 98], [98], [98]] true := by
    have start : receipt first = ⟨[97, 98], [.wrote 1, .blocked, .wrote 1], some 13⟩ := by
      simp [receipt, first, ab, step, octets]
    rw [start]
    exact .progress (by decide) (by decide) (.blocked (by decide) (.progress (by decide) (by decide) .complete))
  have failed : V2.Input.Run (receipt last).bytes 0 (receipt last).ready
      [[99, 100], [100]] false := by
    have start : receipt last = ⟨[99, 100], [.wrote 1, .failed], some 91⟩ := by
      simp [receipt, last, cd, step, octets]
    rw [start]
    exact .progress (by decide) (by decide) (.rejected (by decide) (.inl rfl))
  exact ordered [first, last] master (.next completed (.failure failed))
    (by simp [master, first, last]) (by simp [master, alloc.vec.Vec.new]; scalar_tac)

end Example

end WriteProof
