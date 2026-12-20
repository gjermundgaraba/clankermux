import ClientReply
import Output

open Aeneas Aeneas.Std Result client_step
open ClientReply (deliver ended ending visible retain)

namespace NativeReceive

variable {H : Type} (h : Handler H) (d : core.default.Default H)

attribute [local simp] client_step.alloc.string.String.Insts.CoreConvertFromShared0Str.from
  Rendezvous.bytesRoundtrip core.fmt.rt.Argument core.fmt.Arguments
  core.fmt.rt.Argument.new_display core.fmt.Arguments.new
  alloc.fmt.format client_step.core.hint.must_use
  client_step.core.result.Result.Insts.CoreOpsTry.branch borrow
  Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

@[simp] private theorem plain (T : Type) : @Loan.mutable T ordinary = false := rfl
@[simp] private theorem loan : @Loan.mutable (Terminal H) mutableTerminal = true := rfl

include h d

theorem marker (s : Attachment H) (seq offset : Std.U64)
    (room : s.cursor.marker.val < Std.U64.max) :
    s.check_marker h d seq offset =
      if offset = s.cursor.offset ∧ seq.val = s.cursor.marker.val + 1 then
        ok (.Ok (), {s with cursor := {s.cursor with marker := seq}})
      else ok (.Err (.Desync ""), s) := by
  obtain ⟨i, add, val⟩ := checkedSum s.cursor.marker (1#u64)
    (n := s.cursor.marker.val + 1) (by scalar_tac) rfl
  have pos : offset = s.cursor.offset ↔ offset.val = s.cursor.offset.val :=
    ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩
  simp [Attachment.check_marker, add, val, pos, ite_and]

theorem exit (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (tag : f.header.frame_type = .Exited)
    (seq off : Std.U64) (e : client.proto.message.Exit)
    (parsed : p.exited f.payload = .ok (seq,off,e)) (pos : off = s.cursor.offset)
    (next : seq.val = s.cursor.marker.val + 1) :
    s.stream h d f seen p =
      ok (.Ok (), {ending s with cursor := {s.cursor with marker := seq}},
        seen ++ [(Action.Exited e,retain s.state,s.session)]) := by
  have room : s.cursor.marker.val < Std.U64.max := by scalar_tac
  have check := marker h d s seq off room
  rw [ite_eq_left ⟨pos,next⟩] at check
  simp [Attachment.stream,tag,Frame.exited,parsed,check,ended,deliver,ending]
  rfl

theorem malformed (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (msg : String)
    (fail : (f.header.frame_type = .Resized ∧ p.resized f.payload = .error msg) ∨
            (f.header.frame_type = .Exited ∧ p.exited f.payload = .error msg)) :
    s.stream h d f seen p = ok (.Err (.Protocol msg), s, seen) := by
  rcases fail with ⟨tag,bad⟩ | ⟨tag,bad⟩ <;> simp [Attachment.stream,tag,Frame.resized,Frame.exited,bad]

theorem desync (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (seq off : Std.U64)
    (body : (f.header.frame_type = .Resized ∧ ∃ c r, p.resized f.payload = .ok (seq,off,c,r)) ∨
            (f.header.frame_type = .Exited ∧ ∃ e, p.exited f.payload = .ok (seq,off,e)))
    (room : s.cursor.marker.val < Std.U64.max)
    (bad : ¬ (off = s.cursor.offset ∧ seq.val = s.cursor.marker.val + 1)) :
    s.stream h d f seen p = ok (.Err (.Desync ""), s, seen) := by
  have check := marker h d s seq off room
  rw [ite_eq_right bad] at check
  rcases body with ⟨tag,c,r,eq⟩ | ⟨tag,e,eq⟩ <;>
    simp [Attachment.stream,tag,Frame.resized,Frame.exited,eq,check]

def returned (s : Attachment H) (t : Option (Terminal H)) : Attachment H :=
  {s with state := match s.state with
    | .Opening => .Opening
    | .Streaming old => .Streaming (t.getD old)
    | .Bootstrapping dec fs n => .Bootstrapping {dec with terminal := t} fs n
    | .Ended _ => .Ended t}

theorem terminal (s : Attachment H) :
    s.term h d = ok (visible s.state, returned s) := by
  cases q : s.state <;> simp [Attachment.term,State.term,Decoder.impl.terminal,
    core.option.Option.as_mut,q,visible]
  all_goals funext x; cases x <;> simp [returned,q]

omit h d in
theorem writeback (s : Attachment H) (t next : Terminal H) (was : visible s.state = some t) :
    visible (returned s (some next)).state = some next := by
  cases q : s.state <;> simp [q,returned,visible] at was ⊢

theorem size (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (tag : f.header.frame_type = .Resized)
    (seq off : Std.U64) (cols rows : Std.U16)
    (parsed : p.resized f.payload = .ok (seq,off,cols,rows)) (pos : off = s.cursor.offset)
    (next : seq.val = s.cursor.marker.val + 1) (t : Terminal H)
    (has : visible s.state = some t) (done : Bool) (v : H)
    (result : t.size t.value cols rows 0#u32 0#u32 = (done,v)) :
    let updated := {t with value := v, calls := t.calls ++ [Applied.resize cols rows 0#u32 0#u32 done]}
    let after := returned {s with cursor := {s.cursor with marker := seq}} (some updated)
    s.stream h d f seen p =
      if done then ok (.Ok (),after,seen ++ [(Action.Resized cols rows,some updated,s.session)])
      else ok (.Err (.Protocol "engine"),after,seen) := by
  intro updated after
  have room : s.cursor.marker.val < Std.U64.max := by scalar_tac
  have check := marker h d s seq off room
  rw [ite_eq_left ⟨pos,next⟩] at check
  have seenAfter := writeback {s with cursor := {s.cursor with marker := seq}} t updated has
  cases done <;>
    simp [Attachment.stream,tag,Frame.resized,parsed,check,terminal,has,Terminal.resize,result,
      core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once,engine,deliver,
      seenAfter,updated,after]
  rfl

omit h d in
private theorem deref (p : Payload) : alloc.vec.Vec.deref p = p.slice := by
  apply Slice.ext
  simp [alloc.vec.Vec.deref]
  rfl

omit h d in
private theorem inert (s : Attachment H) (has : visible s.state = none) : returned s none = s := by
  cases s with
  | mk _ _ state _ _ =>
    cases state with
    | Bootstrapping dec fs n => cases dec; simp_all [visible,returned]
    | _ => simp_all [visible,returned]

theorem idle (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (tag : f.header.frame_type = .Resized)
    (seq off : Std.U64) (cols rows : Std.U16)
    (parsed : p.resized f.payload = .ok (seq,off,cols,rows)) (pos : off = s.cursor.offset)
    (next : seq.val = s.cursor.marker.val + 1) (has : visible s.state = none) :
    s.stream h d f seen p =
      ok (.Ok (),{s with cursor := {s.cursor with marker := seq}},seen ++ [(Action.Resized cols rows,none,s.session)]) := by
  have room : s.cursor.marker.val < Std.U64.max := by scalar_tac
  have check := marker h d s seq off room
  rw [ite_eq_left ⟨pos,next⟩] at check
  have same := inert {s with cursor := {s.cursor with marker := seq}} has
  simp [Attachment.stream,tag,Frame.resized,parsed,check,terminal,has,same,deliver]

attribute [local simp] client_step.core.option.Option.ok_or_else _root_.core.option.Option.ok_or_else

theorem short (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (tag : f.header.frame_type = .Output)
    (bad : V2.parseOutput (f.payload.val.map U8.bv) = none) :
    s.stream h d f seen p = ok (.Err (.Protocol "short OUTPUT"),s,seen) := by
  obtain ⟨r,read,same⟩ := parseOutputV2 f.payload.slice
  rw [show V2.parseOutput (f.payload.slice.val.map U8.bv) = none from bad] at same
  cases r with
  | some => simp at same
  | none =>
    simp [Attachment.stream,tag,deref,client_step.proto.frame.parse_output,read,
      Attachment.stream.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once]

theorem offset (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (tag : f.header.frame_type = .Output)
    (off : Std.U64) (bytes : Slice Std.U8)
    (parsed : _root_.proto.frame.parse_output f.payload.slice = ok (some (off,bytes)))
    (bad : off ≠ s.cursor.offset) :
    s.stream h d f seen p = ok (.Err (.Desync ""),s,seen) := by
  have ne : off.val ≠ s.cursor.offset.val := fun eq => bad (UScalar.eq_of_val_eq eq)
  simp [Attachment.stream,tag,deref,client_step.proto.frame.parse_output,parsed,ne]

theorem absent (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (tag : f.header.frame_type = .Output)
    (bytes : Slice Std.U8)
    (parsed : _root_.proto.frame.parse_output f.payload.slice = ok (some (s.cursor.offset,bytes)))
    (has : visible s.state = none) :
    s.stream h d f seen p = ok (.Err (.Protocol "OUTPUT before the terminal exists"),s,seen) := by
  simp [Attachment.stream,tag,deref,client_step.proto.frame.parse_output,parsed,terminal,has,inert s has,
    Attachment.stream.closure_1.Insts.CoreOpsFunctionFnOnceTupleError.call_once]

theorem output (s : Attachment H) (f : Frame) (p : Decode)
    (seen : Calls Action (Terminal H)) (tag : f.header.frame_type = .Output)
    (bytes : Slice Std.U8)
    (parsed : _root_.proto.frame.parse_output f.payload.slice = ok (some (s.cursor.offset,bytes)))
    (t : Terminal H) (has : visible s.state = some t)
    (next : Std.U64) (total : next.val = s.cursor.offset.val + bytes.val.length) :
    let updated := {t with value := t.update t.value bytes.val, calls := t.calls ++ [Applied.write bytes.val]}
    let after := {returned s (some updated) with cursor := {s.cursor with offset := next}}
    s.stream h d f seen p =
      ok (.Ok (),after,seen ++ [(Action.Output ⟨bytes⟩,some updated,s.session)]) := by
  intro updated after
  obtain ⟨i,add,val⟩ := checkedSum s.cursor.offset (UScalar.cast .U64 bytes.len)
    next.hBounds (by simp [total])
  rw [UScalar.eq_of_val_eq val] at add
  have copy : alloc.slice.Slice.to_vec core.clone.CloneU8 bytes = ok ⟨bytes⟩ := by
    have spec := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 bytes (by intros; rfl)
    cases e : alloc.slice.Slice.to_vec core.clone.CloneU8 bytes <;> simp_all
  have seenAfter := writeback s t updated has
  have cur : (returned s (some updated)).cursor = s.cursor := rfl
  simp [Attachment.stream,tag,deref,client_step.proto.frame.parse_output,parsed,terminal,has,
    Terminal.vt_write,lift,updated,cur,add,copy,deliver,seenAfter,after]
  rfl
end NativeReceive
