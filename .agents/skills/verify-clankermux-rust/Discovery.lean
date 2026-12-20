import Ref.Funs
import V2.Discovery

open Aeneas Aeneas.Std Result serde_json.value

namespace Discovery

private theorem strip (pre s t : Str) :
    SharedBStr.Insts.CoreStrPatternPattern.strip_prefix_of pre s = ok (some t) ↔
    s.val = pre.val ++ t.val := by
  unfold SharedBStr.Insts.CoreStrPatternPattern.strip_prefix_of
  constructor
  · split
    · rintro h
      simp only [ok.injEq] at h
      have e := Option.some.inj h
      subst t
      rename_i hpre
      have e := (List.take_append_drop pre.val.length s.val).symm
      rw [hpre] at e
      simpa only [Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using e
    · simp
  · intro h
    rw [ite_eq_left (by simp [h])]
    apply congrArg ok
    apply congrArg some
    apply Slice.ext
    simp only [Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at *
    simp [h]

private theorem append (s n : String) (hs hn) :
    (toStr s hs).val = (toStr "#/$defs/").val ++ (toStr n hn).val ↔
      s = V2.Payload.refPath n := by
  simp only [toStr, RustString.bytes, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse, V2.Payload.refPath]
  constructor
  · intro eq
    have e := congrArg (List.map (fun b : Std.U8 => UInt8.ofNat b.val)) eq
    simp only [List.map_append, List.map_map, Function.comp_def] at e
    apply String.toByteArray_inj.mp
    apply ByteArray.ext
    apply _root_.Array.toList_inj.mp
    change List.map (fun b : UInt8 => UInt8.ofNat b.toNat) _ =
      List.map (fun b : UInt8 => UInt8.ofNat b.toNat) _ ++
        List.map (fun b : UInt8 => UInt8.ofNat b.toNat) _ at e
    simpa [String.toByteArray_append] using e
  · rintro rfl
    simp [String.toByteArray_append]


def textAt (v : Value) : Option String := do
  let .object fields := v | none
  let some (.text s) := fields (toStr "$ref") | none
  some s

theorem lookup (v : Value) (j : V2.Json)
    (field : textAt v = (j.field? "$ref").bind V2.Json.string?)
    (fits : ∀ s ∈ textAt v, s.toByteArray.size ≤ Std.U32.max) :
    ∃ result, proto.catalog.ref_name v = ok result ∧
      ∀ (target : String) (bound : target.toByteArray.size ≤ Std.U32.max),
        result = some (toStr target bound) ↔ V2.Payload.refers j target := by
  unfold V2.Payload.refers
  simp only [← field]
  simp only [proto.catalog.ref_name, proto.serde_json.value.Value.get,
    proto.Shared0T.Insts.Serde_jsonValueIndexIndex.index_into,
    Str.Insts.Serde_jsonValueIndexIndex.index_into]
  cases v with
  | text | integer | other => simp [textAt, proto.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | object fields =>
    cases h : fields (toStr "$ref") with
    | none => simp [textAt, h, proto.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    | some x =>
      cases x <;> simp [textAt, h, proto.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, Value.as_str] at *
      simp [alloc.string.String.as_str, fits]
      rename_i s
      have total : ∃ o, SharedBStr.Insts.CoreStrPatternPattern.strip_prefix_of
          (toStr "#/$defs/") (toStr s fits) = ok o := by
        unfold SharedBStr.Insts.CoreStrPatternPattern.strip_prefix_of
        split <;> exact ⟨_, rfl⟩
      obtain ⟨o, eq⟩ := total
      refine ⟨o, eq, fun t ht => ?_⟩
      rw [← append s t fits ht, ← strip, eq, ok.injEq]

end Discovery
