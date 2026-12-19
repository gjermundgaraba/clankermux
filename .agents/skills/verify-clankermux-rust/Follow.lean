import Log.Funs
open Aeneas Aeneas.Std Result logcheck logcheck.proto.message
set_option maxHeartbeats 1000000
namespace Follow

def Allowed (p : proto.message.FollowParams) : Prop :=
  1 ≤ (p.max_bytes.getD 65536#u64).val ∧ (p.max_bytes.getD 65536#u64).val ≤ 65536 ∧
    (p.timeout_ms.getD 0#u64).val ≤ 300000

theorem maxBytes : proto.message.TAIL_MAX_BYTES = ok 65536#u64 := by
  unfold proto.message.TAIL_MAX_BYTES
  have spec := UScalar.mul_spec (x := 64#u64) (y := 1024#u64) (by scalar_tac)
  cases eq : 64#u64 * 1024#u64 <;> simp [eq] at spec ⊢
  exact UScalar.eq_of_val_eq (by scalar_tac)

theorem parameters (p : proto.message.FollowParams) :
    (Allowed p ∧ logcheck.guard p = ok (.Ok (p.max_bytes.getD 65536#u64))) ∨
    (¬Allowed p ∧ ∃ msg, logcheck.guard p = ok (.Err (.InvalidRequest, msg))) := by
  obtain ⟨s, a, t, m⟩ := p
  cases m <;> cases t <;> simp [Allowed, logcheck.guard, maxBytes, lift, core.option.Option.unwrap_or,
    core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    core.cmp.impls.PartialOrdU64.le, core.convert.IntoFrom.into,
    logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from]
  all_goals repeat' split_ifs <;> simp_all

theorem exitCopies (status : logcheck.proto.message.Exit) :
    logcheck.proto.message.Exit.Insts.CoreCloneClone.clone status = ok status := by
  cases status <;> simp [logcheck.proto.message.Exit.Insts.CoreCloneClone.clone,
    alloc.string.String.Insts.CoreCloneClone.clone]

def unavailable (c : Option Completion) (after : Std.U64) : Progress :=
  ⟨c.map (·.exit), "", after, after, true, c.any (·.unsaved)⟩

local macro "logSimp" : tactic => `(tactic|
    simp [progress, core.option.Option.as_ref, core.option.Option.map, core.option.Option.is_some_and,
      alloc.string.String.new, core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, logcheck.alloc.fmt.format,
      core.hint.must_use, std.path.Path.join, std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
      «open», std.fs.File.metadata, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, std.fs.Metadata.len, logcheck.core.option.Option.map_or,
      progress.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompletionExit.call_once,
      progress.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0CompletionBool.call_once,
      progress.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0CompletionU64.call_once,
      exitCopies, logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      internal, P.Insts.CoreOpsFunctionFnOnceTupleErrorPairErrorCodeString.call_once,
      progress.closure_3.Insts.CoreOpsFunctionFnOnceTupleCompletionBool.call_once,
      lift, unavailable, core.fmt.rt.Argument, core.fmt.Arguments, bind_tc_eq, bind_ok, *])

theorem missing (id : Str) (c : Option Completion) (after cap : Std.U64) (err : String) :
    progress (.Err err) id c after cap = ok (.Ok (unavailable c after)) := by
  cases c <;> logSimp

theorem metadata (id : Str) (c : Option Completion) (after cap : Std.U64) (err : String)
    (bytes : List Std.U8) (d : Option (Slice Std.U8)) :
    progress (.Ok ⟨.Err err, bytes, d⟩) id c after cap = ok (.Err (.Internal, err)) := by
  cases c <;> logSimp

def limit (c : Option Completion) (len : Std.U64) := (c.map (·.offset)).getD len

theorem past (id : Str) (c : Option Completion) (after cap len : Std.U64)
    (bytes : List Std.U8) (d : Option (Slice Std.U8))
    (h : (limit c len).val < after.val) :
    ∃ err, progress (.Ok ⟨.Ok len, bytes, d⟩) id c after cap =
      ok (.Err (.InvalidRequest, err)) := by
  cases c <;> simp [limit] at h <;>
    logSimp

theorem mismatch (id : Str) (c : Completion) (after cap len : Std.U64)
    (bytes : List Std.U8) (d : Option (Slice Std.U8))
    (live : after.val ≤ c.offset.val) (bad : len.val ≠ c.offset.val) :
    progress (.Ok ⟨.Ok len, bytes, d⟩) id (some c) after cap =
      ok (.Ok (unavailable (some c) after)) := by
  have notPast := not_lt.mpr live
  logSimp

theorem sizeBuffer (len first : Std.U64) (okStart : first.val ≤ len.val)
    (small : len.val - first.val ≤ 65537) :
    ∃ raw n v, len - first = ok raw ∧ proto.limits.cap raw = ok n ∧
      alloc.vec.from_elem core.clone.CloneU8 0#u8 n = ok v ∧
      v.val.length = len.val - first.val := by
  obtain ⟨raw, diff, val⟩ : ∃ raw, len - first = ok raw ∧ raw.val = len.val - first.val := by
    obtain ⟨raw, diff⟩ : ∃ raw, len - first = ok raw := by
      change ∃ raw, UScalar.sub len first = ok raw
      simp [UScalar.sub, not_lt.mpr okStart]
    have v := UScalar.sub_equiv len first
    rw [diff, Result.match.ok] at v
    exact ⟨raw, diff, by omega⟩
  have fits : raw.val ≤ UScalar.max .Usize := by scalar_tac
  have value := UScalar.cast_inBounds_spec .Usize raw fits
  simp only [lift, WP.spec_ok] at value
  obtain ⟨n, cap, nv⟩ : ∃ n, proto.limits.cap raw = ok n ∧ n.val = raw.val := by
    simp [proto.limits.cap, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      core.num.tryFromUScalar, fits, core.result.Result.unwrap_or, value]
  have hv := alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 n rfl
  cases h : alloc.vec.from_elem core.clone.CloneU8 0#u8 n <;> rw [h] at hv <;> simp at hv
  rename_i v
  exact ⟨raw, n, v, diff, cap, h, by simp [hv.1, nv, val]⟩

theorem saturated {t : UScalarTy} (x y : UScalar t) :
    (UScalar.saturating_sub x y).val = x.val - y.val := by
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) x.hBounds)

theorem startVal (len after cap : Std.U64) (h : after.val ≤ len.val) :
    (core.cmp.impls.OrdU64.max after (core.num.U64.saturating_sub len cap)).val +
      min (len.val - after.val) cap.val = len.val := by
  rw [core.cmp.impls.OrdU64.max_val, core.num.U64.saturating_sub, saturated]
  omega

def delivered (c : Option Completion) (first len : Std.U64) (bytes : List Std.U8) : Progress :=
  ⟨c.map (·.exit), payload ((bytes.take len.val).drop first.val), first,
   len, c.any (·.incomplete), c.any (·.unsaved)⟩

theorem readStatus (after first len : Std.U64) (bytes : List Std.U8)
    (d : Option (Slice Std.U8)) (s : Slice Std.U8)
    (size : s.val.length = len.val - first.val)
    (order : first.val ≤ len.val) (zero : first.val = len.val ↔ after.val = len.val) :
    ∃ r t,
      std.os.unix.fs.FileExt.read_exact_at.default std.fs.File.Insts.StdOsUnixFsFileExt
        ⟨.Ok len, bytes, d⟩ s first = ok (r, t) ∧
      (if after.val = len.val ∨ d = none ∧ len.val ≤ bytes.length then
          r = .Ok () ∧ t.val = (bytes.take len.val).drop first.val
        else r = .Err "") := by
  cases d with
  | none =>
    simp [std.os.unix.fs.FileExt.read_exact_at.default, std.fs.File.Insts.StdOsUnixFsFileExt.read_at,
      size, List.drop_take, UScalar.ofNatCore_val_eq]
    split
    · simp_all; omega
    · simp_all; omega
  | some v =>
    by_cases h : first.val = len.val
    · have emp : s.val = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [std.os.unix.fs.FileExt.read_exact_at.default, std.fs.File.Insts.StdOsUnixFsFileExt.read_at,
        emp, h, zero.mp h]
    · have ne : s.val.length ≠ 0 := by omega
      simp [std.os.unix.fs.FileExt.read_exact_at.default, std.fs.File.Insts.StdOsUnixFsFileExt.read_at,
        ne, mt zero.mpr h]

theorem delivery (id : Str) (c : Option Completion) (after cap len : Std.U64)
    (bytes : List Std.U8) (d : Option (Slice Std.U8))
    (current : limit c len = len) (live : after.val ≤ len.val)
    (valid : 1 ≤ cap.val ∧ cap.val ≤ 65536) :
    ∃ first : Std.U64, first.val + min (len.val - after.val) cap.val = len.val ∧
    progress (.Ok ⟨.Ok len, bytes, d⟩) id c after cap =
      ok (.Ok (if after.val = len.val ∨ d = none ∧ len.val ≤ bytes.length then
        delivered c first len bytes else unavailable c after)) := by
  let first := core.cmp.impls.OrdU64.max after (core.num.U64.saturating_sub len cap)
  have pos : first.val + min (len.val - after.val) cap.val = len.val := startVal len after cap live
  refine ⟨first, pos, ?_⟩
  obtain ⟨raw, n, v, diff, capped, hv, size⟩ := sizeBuffer len first (by omega) (by omega)
  have notPast := not_lt.mpr live
  obtain ⟨r, t, read, res⟩ := readStatus after first len bytes d v.slice size (by omega) (by omega)
  unfold first at diff read
  cases c <;> simp [limit] at current <;> logSimp <;>
    simp [alloc.vec.Vec.deref_mut, read]
  all_goals
    split at res
    · rename_i good
      rw [ite_eq_left good]
      simp [res.1, core.result.Result.is_err, base64.engine.general_purpose.Engine.encode,
        delivered, alloc.vec.Vec.val, res.2, first]
    · rename_i bad
      simp [res, core.result.Result.is_err, bad]

theorem payloadBytes (b : List Std.U8) :
    (payload b).toList.map Char.toNat = b.map UScalar.val := by
  simp only [payload, String.toList_ofList, List.map_map]
  apply List.map_congr_left
  intro x _
  have h : Nat.isValidChar x.val := Or.inl (by scalar_tac)
  simp [Char.ofNat, h]

namespace Example

def done : Completion := ⟨.Code 7#i32, 4#u64, true, true⟩
def bytes := [65#u8, 66#u8, 67#u8, 68#u8]

theorem lastTwo :
    progress (.Ok ⟨.Ok 4#u64, bytes, none⟩) (toStr "job") (some done) 1#u64 2#u64 =
      ok (.Ok ⟨some (.Code 7#i32), "CD", 2#u64, 4#u64, true, true⟩) := by
  obtain ⟨start, pos, h⟩ := delivery (toStr "job") (some done) 1#u64 2#u64 4#u64
    bytes none rfl (by decide) (by decide)
  have startTwo : start = 2#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  rw [h, startTwo]
  rfl

theorem signal :
    progress (.Err "missing") (toStr "job") (some ⟨.Signal "TERM", 4#u64, false, false⟩) 1#u64 2#u64 =
      ok (.Ok ⟨some (.Signal "TERM"), "", 1#u64, 1#u64, true, false⟩) :=
  missing _ _ _ _ _

theorem failed :
    progress (.Ok ⟨.Ok 4#u64, bytes, some (toStr "XY")⟩) (toStr "job") none 2#u64 2#u64 =
      ok (.Ok ⟨none, "", 2#u64, 2#u64, true, false⟩) := by
  obtain ⟨_, _, h⟩ := delivery (toStr "job") none 2#u64 2#u64 4#u64
    bytes (some (toStr "XY")) rfl (by decide) (by decide)
  rw [h]
  rfl

theorem empty :
    progress (.Ok ⟨.Ok 4#u64, bytes, some (toStr "XY")⟩) (toStr "job") none 4#u64 2#u64 =
      ok (.Ok ⟨none, "", 4#u64, 4#u64, false, false⟩) := by
  obtain ⟨start, pos, h⟩ := delivery (toStr "job") none 4#u64 2#u64 4#u64
    bytes (some (toStr "XY")) rfl (by decide) (by decide)
  have atEnd : start = 4#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  rw [h, atEnd]
  rfl

theorem truncated :
    progress (.Ok ⟨.Ok 2#u64, [65#u8, 66#u8], none⟩) (toStr "job") (some done) 3#u64 2#u64 =
      ok (.Ok ⟨some (.Code 7#i32), "", 3#u64, 3#u64, true, true⟩) :=
  mismatch _ _ _ _ _ _ _ (by decide) (by decide)

theorem pastRecorded :
    ∃ err, progress (.Ok ⟨.Ok 6#u64, bytes, none⟩) (toStr "job") (some done) 5#u64 2#u64 =
      ok (.Err (.InvalidRequest, err)) :=
  past _ _ _ _ _ _ _ (by decide)

end Example
end Follow
