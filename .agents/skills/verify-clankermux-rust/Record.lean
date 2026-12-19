import LogRefinement

open Aeneas Aeneas.Std Result logcheck logcheck.proto.message
namespace Record
set_option maxHeartbeats 1000000

abbrev Reply (α : Type) := Result (core.result.Result α (proto.message.ErrorCode × String))

def Rejects {α : Type} (r : Reply α) (e : V2.ErrorCode) : Prop :=
  ∃ code msg, r = ok (.Err (code, msg)) ∧ Follow.error code = some e

def Checked (m : Option log.Marker) (path : std.path.Path) (r : Reply (Completion × std.fs.File)) : Prop :=
  match V2.Log.completed (Follow.marker m) (Follow.file path) with
  | .error e => Rejects r e
  | .ok expected =>
    ∃ c bytes damage, Follow.completion c = expected ∧
      path = .Ok ⟨.Ok c.offset, bytes, damage⟩ ∧
      r = ok (.Ok (c, ⟨.Ok c.offset, bytes, damage⟩))

local macro "checkLog" : tactic => `(tactic|
  simp [Checked, Follow.marker, Follow.file, V2.Log.completed, Follow.completion, Rejects, Follow.error,
    Except.bind, Bind.bind, Except.pure, Pure.pure, throw, throwThe, MonadExceptOf.throw,
    Follow.directory, log.completed, core.option.Option.ok_or_else,
    log.completed.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
    core.convert.IntoFrom.into, logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    log.completion, log.Path.join, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str,
    std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref, «open», std.fs.File.metadata,
    std.fs.Metadata.len, log.internal, P.Insts.CoreOpsFunctionFnOnceTupleTPairErrorCodeString.call_once,
    bind_tc_eq, bind_ok, *])

theorem completed (id : String) (bound : id.toByteArray.size ≤ Std.U32.max)
    (m : Option log.Marker) (path : std.path.Path) :
    Checked m path (log.completed (Follow.directory id m path) (toStr id bound)) := by
  have room : id.utf8ByteSize ≤ Std.U32.max := by simpa using bound
  match m with
  | none | some .Missing | some .Invalid => checkLog
  | some (.Found c) =>
    by_cases bad : c.incomplete = true
    · match path with
      | .Err _ | .Ok ⟨.Err _, _, _⟩ | .Ok ⟨.Ok _, _, _⟩ => checkLog
    · match path with
      | .Err _ | .Ok ⟨.Err _, _, _⟩ => checkLog
      | .Ok ⟨.Ok len, bytes, damage⟩ =>
        by_cases same : len = c.offset
        · subst len; checkLog
        · have diff : len.val ≠ c.offset.val := mt UScalar.eq_of_val_eq same
          checkLog

abbrev execute :=
  read.record.closure.Insts.CoreOpsFunctionFnOnceTupleResultRecordedPairErrorCodeString.call_once

theorem launch (registry : read.Registry) (p : proto.message.RecordParams) (ran : read.Ran) :
    let limit := p.max_bytes.getD 65536#u64
    if V2.Log.validLimit limit.val then
      read.record registry p ran = execute (registry, p, limit, ran) ()
    else Rejects (read.record registry p ran) .invalidRequest := by
  obtain ⟨s, a, m⟩ := p
  cases m <;> simp [V2.Log.validLimit, V2.tailMaxBytes, read.record, Follow.maxBytes, lift, core.option.Option.unwrap_or,
    core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    core.cmp.impls.PartialOrdU64.le, logcheck.blocking, execute, Rejects, Follow.error,
    core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, logcheck.alloc.fmt.format, core.hint.must_use,
    core.fmt.rt.Argument, core.fmt.Arguments, bind_ok]
  split_ifs <;> simp_all
  rename_i high _
  simp [Nat.not_le.mpr high]

def Selected (expected : V2.Exit × V2.Log.Window) (frame : Std.U64)
    (r : read.proto.Recorded) : Prop :=
  let input := r.tail.text
  let w := expected.2
  let request := w.input (V2.cap frame.val Std.Usize.max - 4096)
  Follow.status r.exit = expected.1 ∧ r.offset.val = w.nextOffset ∧
    r.tail.start_offset.val = w.startOffset ∧ r.tail.next_offset.val = w.nextOffset ∧
    r.tail.truncated = w.truncated ∧ r.tail.complete = true ∧
    input.previous.map Follow.byte = request.previous ∧ input.data.val.map Follow.byte = request.bytes ∧
    input.cut = request.skipPartial ∧ input.complete = request.final ∧
    input.max.val = request.maxBytes ∧ input.budget.val = request.budget

def Conforms (frame : Std.U64) (r : Reply read.proto.Recorded)
    (spec : Except V2.ErrorCode (V2.Exit × V2.Log.Window)) : Prop :=
  match spec with
  | .error e => Rejects r e
  | .ok expected => ∃ actual, r = ok (.Ok actual) ∧ Selected expected frame actual

private theorem frameLimit (i : Std.U64) :
    ∃ j, proto.limits.cap i = ok j ∧ j.val = min i.val Std.Usize.max := by
  simp only [proto.limits.cap, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    core.num.tryFromUScalar]
  split
  · rename_i fits
    have value := UScalar.cast_inBounds_spec .Usize i fits
    simp only [lift, WP.spec_ok] at value
    rw [UScalar.max_USize_eq] at fits
    simp [core.result.Result.unwrap_or, value, min_eq_left fits]
  · rename_i big
    rw [UScalar.max_USize_eq] at big
    simp [core.result.Result.unwrap_or, core.num.Usize.MAX, UScalar.ofNatCore_val_eq,
      min_eq_right (Nat.le_of_not_ge big)]

private theorem context (start stop : Std.U64) (s : Slice Std.U8)
    (ordered : start.val ≤ stop.val) (size : s.val.length = stop.val - (start.val - 1)) :
    let width := if start.val = 0 then 0 else 1
    ∃ previous data,
      core.slice.Slice.split_at s (core.convert.num.FromUsizeBool.from (start > 0#u64)) =
        ok (previous, data) ∧
      previous.val = s.val.take width ∧ data.val = s.val.drop width := by
  by_cases zero : start.val = 0
  · simp [zero, core.convert.num.FromUsizeBool.from, core.slice.Slice.split_at]
  · have room : 1 ≤ s.val.length := by omega
    have pos : 0 < start.val := by omega
    simp [zero, pos, core.convert.num.FromUsizeBool.from, core.slice.Slice.split_at, room]

private theorem exactRead (after stop limit : Std.U64) (bytes : List Std.U8)
    (d : Option (Slice Std.U8)) (valid : V2.Log.validLimit limit.val)
    (live : after.val ≤ stop.val) :
    let start := core.cmp.impls.OrdU64.max after (core.num.U64.saturating_sub stop limit)
    let pos := core.num.U64.saturating_sub start 1#u64
    let contents := if d.isSome then none else some (bytes.map Follow.byte)
    start.val = V2.Log.first after.val stop.val limit.val ∧ start.val ≤ stop.val ∧
    ∃ raw n v r t, stop - pos = ok raw ∧ proto.limits.cap raw = ok n ∧
      alloc.vec.from_elem core.clone.CloneU8 0#u8 n = ok v ∧
      std.os.unix.fs.FileExt.read_exact_at.default std.fs.File.Insts.StdOsUnixFsFileExt
        ⟨.Ok stop, bytes, d⟩ v.slice pos = ok (r, t) ∧
      match V2.Log.read contents (start.val - 1) stop.val with
      | some result => r = .Ok () ∧ t.val.map Follow.byte = result ∧
          t.val.length = stop.val - (start.val - 1)
      | none => r = .Err "" := by
  intro start pos contents
  have count : start.val + min (stop.val - after.val) limit.val = stop.val :=
    Follow.startVal stop after limit live
  have whereAt : pos.val = start.val - 1 := Follow.saturated start 1#u64
  have cap : limit.val ≤ 65536 := valid.2
  refine ⟨by unfold V2.Log.first; omega, by omega, ?_⟩
  obtain ⟨raw, n, v, diff, capped, hv, size⟩ := Follow.sizeBuffer stop pos (by omega) (by omega)
  obtain ⟨r, t, read, res⟩ :=
    Follow.readStatus pos pos stop bytes d v.slice size (by omega) Iff.rfl
  refine ⟨raw, n, v, r, t, diff, capped, hv, read, ?_⟩
  split at res
  · rw [res.1, res.2]
    by_cases empty : pos.val = stop.val
    · simp [V2.Log.read, empty, whereAt.symm]
    · rename_i success
      obtain ⟨rfl, fits⟩ := success.resolve_left empty
      simp [V2.Log.read, contents, empty, fits, whereAt.symm]
  · rename_i failed
    have nonempty := mt Or.inl failed
    cases d with
    | some _ => simp [V2.Log.read, contents, whereAt.symm, nonempty, res]
    | none =>
      have short : ¬stop.val ≤ bytes.length := fun fits => failed (Or.inr ⟨rfl, fits⟩)
      simp [V2.Log.read, contents, whereAt.symm, nonempty, short, res]

private theorem deref (d : Option log.Path) :
    core.option.Option.as_deref (core.ops.deref.DerefBoxInst log.Path) d = ok d := by
  cases d <;> simp [core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]

local macro "runRecord" : tactic => `(tactic|
  simp [execute, read.record.closure.Insts.CoreOpsFunctionFnOnceTupleResultRecordedPairErrorCodeString.call_once,
    Follow.registry, deref,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    P.Insts.CoreOpsFunctionFnOnceTupleTPairErrorCodeString.call_once, log.internal,
    read.past_end, core.convert.IntoFrom.into, logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    lift, -core.cmp.impls.OrdU64.max_val, alloc.vec.Vec.deref_mut, bind_ok, bind_tc_eq, *])

theorem selection (m : Option log.Marker) (path : std.path.Path) (frame : Std.U64)
    (p : proto.message.RecordParams) (bound : p.session.toByteArray.size ≤ Std.U32.max)
    (ran : read.Ran) :
    Conforms frame (read.record (Follow.registry p.session m path frame) p ran)
      (V2.Log.finishRecord
        (V2.Log.record (Follow.marker m) (Follow.file path) p.after.val (p.max_bytes.map UScalar.val))
        ran.consumed.val) := by
  have launched := launch (Follow.registry p.session m path frame) p ran
  have room : p.session.utf8ByteSize ≤ Std.U32.max := by simpa using bound
  let limit := p.max_bytes.getD 65536#u64
  have unwrap : (p.max_bytes.map UScalar.val).getD 65536 = limit.val := by
    unfold limit
    cases p.max_bytes <;> rfl
  unfold V2.Log.finishRecord V2.Log.record
  rw [V2.tailMaxBytes, unwrap]
  by_cases valid : V2.Log.validLimit limit.val
  · rw [ite_eq_left valid] at launched
    change _ = execute (_, p, limit, ran) () at launched
    rw [launched, ite_eq_right (not_not.mpr valid)]
    have checked := completed p.session bound m path
    unfold Checked at checked
    cases gate : V2.Log.completed (Follow.marker m) (Follow.file path) <;> rw [gate] at checked
    · obtain ⟨code, msg, rejected, status⟩ := checked
      simp only [Except.bind, Bind.bind, Conforms]
      refine ⟨code, msg, ?_, status⟩
      runRecord
    · obtain ⟨c, bytes, damage, rfl, rfl, ready⟩ := checked
      simp only [Except.bind, Bind.bind, Except.pure, Pure.pure, Follow.file, Follow.completion]
      by_cases past : c.offset.val < p.after.val
      · simp [V2.Log.window, Except.bind, Bind.bind, throw, throwThe, MonadExceptOf.throw, past, Conforms, Rejects, Follow.error]
        runRecord
      · obtain ⟨startEq, order, raw, n, v, r, t, diff, capped, hv, fetched, res⟩ :=
          exactRead p.after c.offset limit bytes damage valid (by omega)
        let start := core.cmp.impls.OrdU64.max p.after (core.num.U64.saturating_sub c.offset limit)
        simp only [V2.Log.window, gt_iff_lt, past, ↓reduceIte, startEq.symm]
        split at res
        · rename_i result good
          obtain ⟨rfl, content, size⟩ := res
          obtain ⟨prev, data, splitAt, prevVal, dataVal⟩ := context start c.offset t order size
          obtain ⟨cap, maxFrame, budget⟩ := frameLimit frame
          rw [good]
          runRecord
          have returned : alloc.vec.Vec.deref ⟨t⟩ = t := by
            apply Slice.ext; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
          simp [start, -core.cmp.impls.OrdU64.max_val, startEq] at splitAt prevVal dataVal
          simp [returned, splitAt, core.slice.Slice.first, core.option.OptionShared0T.copied,
            read.Filter.new, read.Filter.run, Array.make, Conforms, Pure.pure, Except.pure,
            Selected, V2.Log.Window.input, Rejects, Follow.error, alloc.vec.Vec.val, ← content,
            prevVal, dataVal, -core.cmp.impls.OrdU64.max_val, ← List.map_take,
            core.num.Usize.saturating_sub, read.REPLY_MARGIN]
          split_ifs <;> simp [Follow.saturated, V2.cap, budget, -core.cmp.impls.OrdU64.max_val, startEq,
            dataVal] <;> simp_all
        · rename_i short
          rw [short]
          simp [Conforms, Rejects, Follow.error, throw, throwThe, MonadExceptOf.throw]
          runRecord
  · rw [ite_eq_right valid] at launched
    rw [ite_eq_left valid]
    exact launched

namespace Example

def id := "00000000-0000-4000-8000-000000000001"
def done := some (log.Marker.Found ⟨.Code 7#i32, 4#u64, false, false⟩)
def bytes := [65#u8, 13#u8, 10#u8, 255#u8]
def params : proto.message.RecordParams := ⟨id, 1#u64, some 2#u64⟩
def saved : std.path.Path := .Ok ⟨.Ok 4#u64, bytes, none⟩

private theorem fits : params.session.toByteArray.size ≤ Std.U32.max := by
  rw [U32.max_eq]
  decide

theorem crlf :
    ∃ actual,
      read.record (Follow.registry id done saved 8192#u64) params ⟨2#usize⟩ = ok (.Ok actual) ∧
      Selected (.code 7, ⟨some 13, [10, 255], 2, 4, true⟩) 8192#u64 actual := by
  have h := selection done saved 8192#u64 params fits ⟨2#usize⟩
  exact h

theorem overBudget :
    Rejects (read.record (Follow.registry id done saved 4097#u64) params ⟨1#usize⟩) .internal := by
  exact selection done saved 4097#u64 params fits ⟨1#usize⟩

theorem damaged :
    let file : std.path.Path := .Ok ⟨.Ok 4#u64, bytes, some (toStr "XYZ")⟩
    Rejects (read.record (Follow.registry id done file 8192#u64) params ⟨2#usize⟩) .internal := by
  intro file
  exact selection done file 8192#u64 params fits ⟨2#usize⟩

theorem missing :
    Rejects (read.record (Follow.registry id (some .Missing) saved 8192#u64) params ⟨2#usize⟩)
      .noSuchSession :=
  selection (some .Missing) saved 8192#u64 params fits ⟨2#usize⟩

end Example
end Record
