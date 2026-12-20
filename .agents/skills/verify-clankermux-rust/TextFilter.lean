import TextFilter.Funs
import ReadCharges
import V2.Tail

open Aeneas Aeneas.Std Result text_filter text_filter.proto.message
namespace TailCaller

def View (actual : Result (core.result.Result Tail (ErrorCode × String)))
    (expected : Except V2.ErrorCode V2.Tail.Page) : Prop :=
  match expected with
  | .ok p => ∃ t, actual = ok (.Ok t) ∧
    t.text = p.text ∧ t.start_offset.val = p.startOffset ∧ t.next_offset.val = p.nextOffset ∧
      t.complete = p.complete ∧ t.truncated = p.truncated
  | .error .invalidRequest => ∃ msg, actual = ok (.Err (.InvalidRequest, msg))
  | .error .limitExceeded => ∃ msg, actual = ok (.Err (.LimitExceeded, msg))
  | .error _ => False

theorem requested (p : TailParams) (frame : Std.U64) :
    let max := (p.max_bytes.map UScalar.val).getD V2.tailMaxBytes
    if max = 0 then ∃ msg, limit p frame = ok (.Err (.InvalidRequest, msg))
    else ∃ n b, limit p frame = ok (.Ok (n, b)) ∧ n.val = max ∧
      b.val = V2.cap frame.val Std.Usize.max - 4096 := by
  have defaultLimit : TAIL_MAX_BYTES = ok 65536#u64 := by
    unfold TAIL_MAX_BYTES
    have spec := UScalar.mul_spec (x := 64#u64) (y := 1024#u64) (by scalar_tac)
    cases eq : 64#u64 * 1024#u64 <;> simp [eq] at spec ⊢
    exact UScalar.eq_of_val_eq (by scalar_tac)
  obtain ⟨n, cap, bound⟩ : ∃ n, proto.limits.cap frame = ok n ∧
      n.val = min frame.val Std.Usize.max := markerCap frame
  rcases p with ⟨id, after, m⟩
  cases m <;> simp [limit, defaultLimit, core.option.Option.unwrap_or, lift, cap, REPLY_MARGIN,
    core.num.Usize.saturating_sub, satVal, V2.tailMaxBytes, V2.cap, bound,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, core.convert.IntoFrom.into]
  split_ifs <;> simp_all [satVal]

theorem parkedPage (p : TailParams) (stop : Std.U64) :
    View (parked p stop) (V2.Tail.parked p.after.val stop.val) := by
  simp [View, parked, V2.Tail.parked, past_end,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, core.convert.IntoFrom.into,
    alloc.string.String.new]
  split_ifs <;> simp_all

theorem livePage (p : TailParams) (stop retained : Std.U64) (f : Filter) (r : Ran)
    (room : UScalar.inBounds .U64 (max p.after.val retained.val + r.consumed.val)) :
    View (live p stop retained f r)
      (if stop.val < p.after.val then .error .invalidRequest else
        V2.Tail.reply p.after.val (max p.after.val retained.val) stop.val
          ⟨f.out, r.consumed.val, r.unfinished⟩) := by
  let start := core.cmp.impls.OrdU64.max p.after retained
  obtain ⟨next, sum, nv⟩ := checkedSum start (UScalar.cast .U64 r.consumed) room
    (by simp [start])
  unfold start at sum
  have zero : r.consumed = 0#usize ↔ r.consumed.val = 0 :=
    ⟨by intro h; simp [h], fun h => UScalar.eq_of_val_eq h⟩
  have same : next = stop ↔ next.val = stop.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  simp only [live, lift, bind_ok, past_end, alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    core.convert.IntoFrom.into, sum, V2.Tail.reply, same, zero]
  split_ifs <;> simp_all [View]
  omega

def state (p : Filter) : V2.Tail.Text :=
  ⟨p.out, p.previous.map (fun b => b.val.toUInt8), p.skip_cut, p.utf8.val.map (fun b => b.val.toUInt8)⟩

theorem cost (p : Filter) (ch : Char)
    (room : UScalar.inBounds .Usize (p.json.val + V2.Json.charBytes ch)) :
    ∃ q, p.emit ch = ok q ∧ q.json.val = p.json.val + V2.Json.charBytes ch ∧
      state q = (state p).emit ch ∧ q.vt = p.vt := by
  obtain ⟨len, charge, size⟩ := ReadCharges.charLen ch
  obtain ⟨n, inc, nv⟩ := checkedSum p.json len room (by rw [size])
  simp [Filter.emit, text_filter.proto.frame.json_char_len, charge, inc, nv, state, V2.Tail.Text.emit,
    text_filter.alloc.string.String.push]

theorem emit (p : Filter) (ch : Char)
    (charged : p.json.val = V2.Json.textBytes p.out)
    (room : UScalar.inBounds .Usize (p.json.val + V2.Json.charBytes ch)) :
    ∃ q, p.emit ch = ok q ∧ state q = (state p).emit ch ∧ q.vt = p.vt ∧
      q.json.val = V2.Json.textBytes q.out := by
  obtain ⟨q, call, paid, view, vt⟩ := cost p ch room
  have text : q.out = p.out.push ch := congrArg V2.Tail.Text.value view
  refine ⟨q, call, view, vt, ?_⟩
  rw [paid, charged, text, String.push_eq_append, V2.Json.appendText]
  simp [V2.Json.textBytes]

theorem interrupt (p : Filter)
    (charged : p.json.val = V2.Json.textBytes p.out)
    (room : UScalar.inBounds .Usize (p.json.val + 3)) :
    ∃ q, p.interrupt '�' = ok q ∧ state q = (state p).interrupt ∧ q.vt = p.vt ∧
      q.json.val = V2.Json.textBytes q.out := by
  rw [Filter.interrupt, alloc.vec.Vec.is_empty, bind_ok]
  split
  · rename_i empty
    have nil : p.utf8.val = [] := List.eq_nil_of_length_eq_zero (by simpa using empty)
    simp [state, nil, V2.Tail.Text.interrupt, V2.Tail.Text.resolve, charged]
  · rename_i pending
    have nonempty : p.utf8.val ≠ [] := by simpa using pending
    let cleared := { p with utf8 := alloc.vec.Vec.new Std.U8 }
    obtain ⟨q, call, view, vt, paid⟩ := emit cleared '�' charged room
    unfold cleared at call
    simp only [alloc.vec.Vec.clear, bind_ok, call]
    refine ⟨{ q with skip_cut := false }, rfl, ?_, vt, paid⟩
    change { state q with cut := false } = _
    rw [view]
    simp [V2.Tail.Text.interrupt, V2.Tail.Text.resolve, state, nonempty, cleared, alloc.vec.Vec.new]

end TailCaller
