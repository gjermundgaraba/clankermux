import TextFilter
import Search
import V2.Buffered

open Aeneas Aeneas.Std Result text_filter
namespace TailCaller

private noncomputable def start (p : Filter) (b : Std.U8) : Result Filter := do
  if p.skip_cut then
    if b.val = 10 then ok { p with previous := some b, skip_cut := false } else ok p
  else
    let q := { p with previous := some b }
    if b.val = 10 ∧ p.previous = some 13#u8 then ok q
    else if b.val = 10 ∨ b.val = 13 then q.emit '\n'
    else if b.val = 9 then q.emit '\t'
    else if b.val < 32 ∨ b.val = 127 then ok q
    else if b.val < 127 then q.emit (Char.ofNat b.val)
    else if 194 ≤ b.val ∧ b.val ≤ 244 then
      let v ← alloc.vec.Vec.push p.utf8 b
      ok { q with utf8 := v }
    else q.emit '�'

private theorem prev (p : Option Std.U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 p (some 13#u8) =
      ok (decide (p = some 13#u8)) := by
  cases p <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.impls.PartialEqU8.eq]

private theorem startEmpty (p : Filter) (b : Std.U8) (empty : p.utf8.val = []) :
    p.ground b '�' '\x80' '\x9f' = start p b := by
  unfold Filter.ground
  rw [ alloc.vec.Vec.is_empty, bind_ok, ite_eq_left (by simp [empty])]
  simp only [start,text_filter.core.option.Option.replace,ascii,bind_ok,prev]
  split
  · split
    · rfl
    · rename_i _ bad
      rw [ite_eq_right (show b.val ≠ 10 from fun h => bad (UScalar.eq_of_val_eq h))]
  · split
    · simp [UScalar.val]
    · simp [UScalar.val]
    · simp [UScalar.val]
    · rename_i _ notLF notCR notTab
      have l : b.val ≠ 10 := fun h => notLF (UScalar.eq_of_val_eq h)
      have c : b.val ≠ 13 := fun h => notCR (UScalar.eq_of_val_eq h)
      have t : b.val ≠ 9 := fun h => notTab (UScalar.eq_of_val_eq h)
      simp [l,c,t]

      split
      · rw [ite_eq_left (by omega)]
      · split
        · rfl
        · rename_i _ ne
          have del : b.val ≠ 127 := fun h => ne (UScalar.eq_of_val_eq h)
          split_ifs <;> first | rfl | omega

private def Updated (call : Result Filter) (wanted : V2.Tail.Text) (p : Filter) : Prop :=
  ∃ q, call = ok q ∧ state q = wanted ∧ q.vt = p.vt ∧ q.json.val = V2.Json.textBytes q.out

private theorem previous (o : Option Std.U8) :
    o.map (fun x => x.val.toUInt8) = some 13 ↔ o = some 13#u8 := by
  cases o with
  | none => simp
  | some v =>
    simp only [Option.map_some,Option.some.injEq]
    exact ⟨fun eq => UScalar.eq_of_val_eq ((Wait.byteValue v).symm.trans (congrArg UInt8.toNat eq)),
      by intro h; rw [h];rfl⟩

theorem previousCR (o : Option Std.U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 o (some 13#u8) =
      ok (decide (o.map (fun x => x.val.toUInt8) = some 13)) := by
  simp only [prev, previous]

private theorem freshStart (p : Filter) (b : Std.U8) (empty : p.utf8.val = [])
    (paid : p.json.val = V2.Json.textBytes p.out) (room : p.json.val + 6 ≤ Std.Usize.max) :
    Updated (start p b) ((state p).start b.val.toUInt8) p := by
  let fresh := { p with previous := some b }
  have append (c : Char) : Updated (fresh.emit c)
      ({ state p with previous := some b.val.toUInt8 }.emit c) p := by
    have := (V2.Json.charBounds c).2
    exact emit fresh c paid (by unfold fresh; scalar_tac)
  have freshView : Updated (ok fresh) { state p with previous := some b.val.toUInt8 } p :=
    ⟨fresh,rfl,rfl,rfl,paid⟩
  have equal (i : UInt8) : b.val.toUInt8 = i ↔ b.val = i.toNat := by
    rw [← UInt8.toNat_inj]; change (Wait.byte b).toNat = _ ↔ _; rw [Wait.byteValue]
  simp [start,V2.Tail.Text.start,show (state p).cut = p.skip_cut from rfl,equal,
    show ((state p).previous = some 13 ↔ p.previous = some 13#u8) from previous p.previous,
    Bool.and_eq_true,UInt8.lt_iff_toNat_lt,UInt8.le_iff_toNat_le]
  split
  · split
    · exact ⟨_,rfl,rfl,rfl,paid⟩
    · exact ⟨p,rfl,rfl,rfl,paid⟩
  · split
    · exact freshView
    · split
      · exact append _
      · split
        · exact append _
        · split
          · exact freshView
          · split
            · exact append _
            · split
              · simp [alloc.vec.Vec.push,empty,Updated,state,show 1 ≤ Std.U32.max by scalar_tac,paid]
              · exact append _


private theorem inputStart (p : Filter) (b : Std.U8) (empty : p.utf8.val = [])
    (paid : p.json.val = V2.Json.textBytes p.out) (room : p.json.val + 6 ≤ Std.Usize.max) :
    ∃ q, p.ground b '�' '\x80' '\x9f' = ok q ∧ state q = (state p).input b.val.toUInt8 ∧
      q.vt = p.vt ∧ q.json.val = V2.Json.textBytes q.out := by
  rw [startEmpty p b empty, V2.Tail.Text.input]
  simp only [show (state p).partialBytes = [] by simp [state,empty]]
  exact freshStart p b empty paid room


private theorem skipByte (p : Filter) (b : Std.U8) (carry : p.utf8.val ≠ [])
    (paid : p.json.val = V2.Json.textBytes p.out) (room : p.json.val + 9 ≤ Std.Usize.max)
    (non : ¬ (128 ≤ b.val ∧ b.val ≤ 191)) :
    Updated (p.ground b '�' '\x80' '\x9f') ((state p).resolve.start b.val.toUInt8) p := by
  let cleared := { p with utf8 := alloc.vec.Vec.new Std.U8 }
  obtain ⟨q,call,cost,view,vt⟩ := TailCaller.cost cleared '�' (by
    have h : V2.Json.charBytes '�' = 3 := rfl
    unfold cleared
    scalar_tac)
  have qout : q.out = p.out.push '�' := congrArg V2.Tail.Text.value view
  have qpaid : q.json.val = V2.Json.textBytes q.out := by
    rw [cost, qout, String.push_eq_append, V2.Json.appendText]
    simp [V2.Json.textBytes,cleared,paid]
  have qempty : q.utf8.val = [] := by
    have := congrArg V2.Tail.Text.partialBytes view
    simpa [state,V2.Tail.Text.emit,cleared,alloc.vec.Vec.new] using this
  have stateq : state q = (state p).resolve := by
    rw [view]
    simp [state,V2.Tail.Text.resolve,carry,cleared,alloc.vec.Vec.new]
  have qroom : q.json.val + 6 ≤ Std.Usize.max := by
    rw [cost]
    change p.json.val + 3 + 6 ≤ _
    omega
  rw [← stateq]
  change ∃ _, _ ∧ _ ∧ _ ∧ _
  have step := inputStart q b qempty qpaid qroom
  simp only [V2.Tail.Text.input,show (state q).partialBytes = [] by simp [state,qempty]] at step
  have same : p.ground b '�' '\x80' '\x9f' = q.ground b '�' '\x80' '\x9f' := by
    unfold Filter.ground
    unfold cleared at call
    simp [alloc.vec.Vec.is_empty, carry, qempty, core.ops.range.RangeInclusive.new,
      core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdU8.le,
      call,alloc.vec.Vec.clear]
    by_cases lo : 128 ≤ b.val
    · simp [lo,show ¬ b.val ≤ 191 by omega]
    · simp [lo]
  rw [same,← show q.vt = p.vt from vt]
  exact step

private theorem c1 (c : Char) :
    core.ops.range.RangeInclusive.contains _root_.text_filter.Char.Insts.CoreCmpPartialOrdChar
      _root_.text_filter.Char.Insts.CoreCmpPartialOrdChar _root_.text_filter.Char.Insts.CoreCmpPartialOrdChar
      ⟨'\x80','\x9f',false⟩ c = ok (decide (128 ≤ c.toNat ∧ c.toNat < 160)) := by
  simp [core.ops.range.RangeInclusive.contains,core.cmp.PartialOrd.le_body,
    text_filter.Char.Insts.CoreCmpPartialOrdChar.partial_cmp,compare_lt_iff_lt]
  split
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  · simp [show ¬128 ≤ c.toNat by omega]

private theorem isCarry (b : Std.U8) :
    b.val.toUInt8.isUTF8ContinuationByte = decide (128 ≤ b.val ∧ b.val ≤ 191) := by
  have bytes : ∀ i : Fin 256, i.val.toUInt8.isUTF8ContinuationByte =
      decide (128 ≤ i.val ∧ i.val ≤ 191) := by decide +kernel
  exact bytes ⟨b.val,by scalar_tac⟩

private def width (n : Nat) : Nat := if n < 224 then 2 else if n < 240 then 3 else 4

private theorem carryByte (p : Filter) (b x : Std.U8) (xs : List Std.U8)
    (pending : p.utf8.val = x :: xs) (lead : 194 ≤ x.val)
    (fits : xs.length + 2 ≤ width x.val)
    (paid : p.json.val = V2.Json.textBytes p.out) (room : p.json.val + 9 ≤ Std.Usize.max)
    (carry : 128 ≤ b.val ∧ b.val ≤ 191) :
    Updated (p.ground b '�' '\x80' '\x9f') ((state p).input b.val.toUInt8) p := by
  have len : xs.length ≤ 2 := by unfold width at fits;split_ifs at fits <;> omega
  have push : ∃ v, alloc.vec.Vec.push p.utf8 b = ok v ∧ v.val = x :: xs ++ [b] := by
    simp [alloc.vec.Vec.push,pending,show xs.length + 1 + 1 ≤ Std.U32.max by scalar_tac]
  obtain ⟨v,push,veq⟩ := push
  have idx : v.index_usize 0#usize = ok x := by simp [alloc.vec.Vec.index_usize,veq]
  have bounds : UScalar.inBounds .Usize (width x.val) := by unfold width;split_ifs <;> scalar_tac
  have need :
      (if 194 ≤ x.val then
        if x.val ≤ 223 then ok 2#usize
        else if 224 ≤ x.val then if x.val ≤ 239 then ok 3#usize else ok 4#usize else ok 4#usize
      else if 224 ≤ x.val then if x.val ≤ 239 then ok 3#usize else ok 4#usize else ok 4#usize) =
      ok (UScalar.ofNatCore _ bounds) := by
    apply Eq.trans _ (rfl : ok (UScalar.ofNatCore _ bounds) = _)
    split_ifs <;> congr 1 <;> apply UScalar.eq_of_val_eq <;> simp [width] <;> split_ifs <;> omega
  have good : b.val.toUInt8.isUTF8ContinuationByte := by simp [isCarry,carry]
  unfold Filter.ground
  simp only [alloc.vec.Vec.is_empty,bind_ok]
  rw [ite_eq_right (by simp [pending])]
  have test :
      core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU8 core.cmp.PartialOrdU8
        core.cmp.PartialOrdU8 ⟨128#u8,191#u8,false⟩ b = ok true := by
    simp [core.ops.range.RangeInclusive.contains,core.cmp.impls.PartialOrdU8.le,carry]
  have leadWidth :
      (if x.val.toUInt8 < 224 then 2 else if x.val.toUInt8 < 240 then 3 else 4) = width x.val := by
    simp [UInt8.lt_iff_toNat_lt,width]
  have partials : (state p).partialBytes =
      x.val.toUInt8 :: xs.map (fun n => n.val.toUInt8) := by simp [state,pending]
  have sz : ((state p).partialBytes ++ [b.val.toUInt8]).length = xs.length + 2 := by simp [partials]
  simp only [core.ops.range.RangeInclusive.new,bind_ok,test,↓reduceIte,push]
  simp [idx,need]
  rw [V2.Tail.Text.input]
  simp only [partials,good,Bool.not_true,Bool.false_eq_true,↓reduceIte,leadWidth]

  rw [partials] at sz
  simp only [sz]
  have eq : alloc.vec.Vec.len v = UScalar.ofNatCore _ bounds ↔ xs.length + 2 = width x.val := by
    constructor
    · intro h
      have := congrArg UScalar.val h
      simpa [UScalar.ofNatCore_val_eq bounds,veq] using this
    · intro h
      apply UScalar.eq_of_val_eq
      simpa [UScalar.ofNatCore_val_eq bounds,veq] using h
  simp [alloc.vec.Vec.len] at eq
  simp only [eq]
  by_cases complete : xs.length + 2 = width x.val
  · rw [ite_eq_left complete, ite_eq_right (by omega)]
    have bytes : (alloc.vec.Vec.deref v).val = (x :: xs) ++ [b] := by simp [alloc.vec.Vec.deref,veq]
    let o := (((state p).partialBytes ++ [b.val.toUInt8]).toByteArray.utf8DecodeChar? 0)
    have actual : decode (alloc.vec.Vec.deref v) = ok o := by simp [o,decode,bytes,partials]
    rw [actual,bind_ok]
    have selected : core.option.Option.unwrap_or o '�' = o.getD '�' := by cases o <;> rfl
    simp only [selected,lift,bind_ok,alloc.vec.Vec.clear,c1,decide_eq_true_eq]
    let cleared := { p with utf8 := alloc.vec.Vec.new Std.U8 }
    let value := o.getD '�'
    have known : (((x.val.toUInt8 :: xs.map (fun n => n.val.toUInt8)) ++ [b.val.toUInt8]).toByteArray.utf8DecodeChar? 0).getD '�' = value := by
      simp [value,o,partials]
    simp only [known]
    split
    · exact ⟨_,rfl,rfl,rfl,paid⟩
    · exact emit cleared value paid (by
        have := (V2.Json.charBounds value).2
        unfold cleared
        scalar_tac)
  · rw [ite_eq_right complete,ite_eq_left (by omega)]
    exact ⟨_,rfl,by simp [state,veq],rfl,paid⟩


theorem input (p : Filter) (b : Std.U8) (buffer : (state p).Buffered)
    (paid : p.json.val = V2.Json.textBytes p.out) (room : p.json.val + 9 ≤ Std.Usize.max) :
    ∃ q, p.ground b '�' '\x80' '\x9f' = ok q ∧ state q = (state p).input b.val.toUInt8 ∧
      q.vt = p.vt ∧ q.json.val = V2.Json.textBytes q.out ∧ (state q).Buffered := by
  suffices update : Updated (p.ground b '�' '\x80' '\x9f') ((state p).input b.val.toUInt8) p by
    obtain ⟨q,call,view,vt,cost⟩ := update
    exact ⟨q,call,view,vt,cost,view.symm ▸ V2.Tail.Text.buffered (state p) b.val.toUInt8 buffer⟩
  cases pending : p.utf8.val with
  | nil => exact inputStart p b pending paid (by omega)
  | cons x xs =>
    simp [V2.Tail.Text.Buffered,state,pending,UInt8.le_iff_toNat_le,UInt8.lt_iff_toNat_lt] at buffer
    by_cases carry : 128 ≤ b.val ∧ b.val ≤ 191
    · exact carryByte p b x xs pending buffer.1 buffer.2.2 paid room carry
    · have resumed : (state p).input b.val.toUInt8 = (state p).resolve.start b.val.toUInt8 := by
        rw [V2.Tail.Text.input]
        simp only [show (state p).partialBytes = x.val.toUInt8 :: xs.map (fun n => n.val.toUInt8)
          by simp [state,pending],isCarry,decide_eq_false carry]
        rfl
      rw [resumed]
      exact skipByte p b (by simp [pending]) paid room carry

end TailCaller
