import KeyEvent.Funs
import V2.KeyEvent

open Aeneas Aeneas.Std Result key_event V2.Client.KeyEvent

namespace KeyEventProof

abbrev raw (s : Slice Std.U8) := s.val.map U8.bv

private theorem splitLength (sep : BitVec 8) (xs acc ys : V2.WireBytes)
    (mem : ys ∈ List.splitOnPPrepend (· == sep) xs acc) :
    ys.length ≤ xs.length + acc.length := by
  induction xs generalizing acc with
  | nil => simp at mem; simp [mem]
  | cons a rest ih =>
    rw [List.splitOnPPrepend_cons_eq_ite] at mem
    split at mem
    · rcases List.mem_cons.mp mem with h|h
      · simp [h]
      · have := ih [] h
        simp at this ⊢
        omega
    · have := ih (a :: acc) mem
      simp at this ⊢
      omega

theorem fieldAt (s : Str) (sep : BitVec 8) (i : Nat) :
    let parts := (raw s).splitOn sep
    ∃ x, Parts.next (parts.drop i) = ok (x,parts.drop (i+1)) ∧
      x.map (fun st : Str => raw st) = parts[i]? := by
  simp only [Parts.next,List.head?_drop,List.tail_drop]
  cases he : ((raw s).splitOn sep)[i]? with
  | none => exact ⟨none,rfl,rfl⟩
  | some xs =>
    have bound := splitLength sep (raw s) [] xs (List.mem_of_getElem? he)
    simp [raw] at bound
    have h : xs.length ≤ Std.Usize.max := by scalar_tac
    refine ⟨some (chars xs h),by simp [h],?_⟩
    rw [Option.map_some]
    simp [chars,raw,Function.comp_def]

private theorem digits (xs : V2.WireBytes) :
    decimal xs = ((gate.decimal (xs.map fun b => Char.ofNat b.toNat)).filter (· < 2^32)) := by
  unfold decimal
  generalize xs.map (fun b => Char.ofNat b.toNat) = text
  dsimp only
  split <;> simp [gate.decimal] <;> split <;> simp_all

def event (k : KittyKey × Std.U32) : Event := ⟨⟨k.1.code.val,k.1.mods.val⟩,k.2.val⟩

theorem number (s : Str) :
    ∃ x, core.str.Str.parse U32.Insts.CoreStrTraitsFromStrParseIntError s = ok x ∧
      (match x with | .Ok b => some b.val | .Err _ => none) = decimal (raw s) := by
  rw [digits]
  simp only [raw, List.map_map, Function.comp_def, core.str.Str.parse,
    U32.Insts.CoreStrTraitsFromStrParseIntError.from_str]
  split
  · exact ⟨_,rfl,by simp_all⟩
  · split
    · exact ⟨_,rfl,by simp_all [Option.filter]; omega⟩
    · exact ⟨_,rfl,by simp_all [Option.filter]⟩

theorem introducer (s : Slice Std.U8) :
    ∃ x, core.slice.Slice.strip_prefix (key_event.Array.Insts.CoreSliceSlicePattern Std.U8 2#usize)
      core.cmp.PartialEqU8 s (Array.make 2#usize [27#u8,91#u8]) = ok x ∧
      x.map raw = if (raw s).take 2 == [27,91] then some ((raw s).drop 2) else none := by
  simp only [core.slice.Slice.strip_prefix,Array.Insts.CoreSliceSlicePattern.as_slice,bind_ok]
  refine ⟨_,rfl,?_⟩
  change (if ((s.val.take 2).map U8.bv == [27,91]) then
    some (Slice.from (s.val.drop 2) (by simp; scalar_tac)) else none).map raw = _
  simp only [raw,← List.map_take]
  split <;> simp [raw]

theorem terminator (s : Slice Std.U8) :
    ∃ x, core.slice.Slice.strip_suffix (key_event.Array.Insts.CoreSliceSlicePattern Std.U8 1#usize)
      core.cmp.PartialEqU8 s (Array.make 1#usize [117#u8]) = ok x ∧
      x.map raw = if (raw s).getLast? == some 117 then some (raw s).dropLast else none := by
  simp only [core.slice.Slice.strip_suffix,Array.Insts.CoreSliceSlicePattern.as_slice,bind_ok]
  refine ⟨_,rfl,?_⟩
  change (if ((s.val.drop (s.val.length-1)).map U8.bv == [117]) then
    some (Slice.from (s.val.take (s.val.length-1)) (by simp; scalar_tac)) else none).map raw = _
  have last (xs : V2.WireBytes) : xs.drop (xs.length-1) = xs.getLast?.toList := by
    induction xs using List.reverseRecOn <;> simp
  have eq : (s.val.drop (s.val.length-1)).map U8.bv = (raw s).getLast?.toList := by
    rw [← last]
    simp [raw]
  rw [eq]
  cases (raw s).getLast? with
  | none => simp
  | some b =>
    simp only [Option.toList_some,beq_iff_eq,List.cons.injEq, Option.some.injEq,and_true]
    split <;> simp [raw,List.dropLast_eq_take]

private theorem empty (s : Str) :
    key_event.Str.Insts.CoreCmpPartialEqStr.eq s (toStr "") = ok (raw s).isEmpty := by
  simp only [key_event.Str.Insts.CoreCmpPartialEqStr.eq,toStr]
  cases e : s.val <;> simp [raw,e]

theorem maskValue (n : Std.U32) :
    (core.num.U32.saturating_sub n 1#u32 &&& ~~~ (64#u32 ||| 128#u32)).val =
      (n.val - 1) &&& 0xffffff3f := by
  rw [UScalar.val_and]
  congr 1
  change (BitVec.ofNat 32 (max 0 (n.val - 1))).toNat = _
  simp [Nat.mod_eq_of_lt (by scalar_tac : n.val - 1 < 4294967296)]

theorem parsed (s : Slice Std.U8) :
    ∃ x, kitty_event s = ok x ∧ x.map event = parse (raw s) := by
  unfold kitty_event parse
  obtain ⟨_|front,hf,hb⟩ := introducer s
  · simp only [hf,bind_ok,core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    split at hb <;> simp_all [guard]
  split at hb
  case isFalse => contradiction
  have first : raw front = (raw s).drop 2 := Option.some.inj hb
  rename_i head
  simp only [hf,bind_ok,core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,head,guard,ite_true,pure_bind,
    ← first]
  obtain ⟨_|body,hs,he⟩ := terminator front
  · split at he <;> simp_all [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  split at he
  case isFalse => contradiction
  have last : raw body = (raw front).dropLast := Option.some.inj he
  rename_i tail
  simp only [hs,tail,← last,ite_true,pure_bind,bind_ok,payload,
    delivery.core.str.converts.from_utf8]
  have utf8 : delivery.bytes body =
      ⟨((raw body).map (fun b => UInt8.ofNat b.toNat)).toArray⟩ := by
    simp only [delivery.bytes,raw,List.map_map,Function.comp_def]; rfl
  rw [utf8]
  split
  case isFalse =>
    rename_i invalid
    simp only [guard,ite_eq_right invalid]
    simp [core.result.Result.ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  rename_i valid
  simp only [guard,valid,ite_true,pure_bind,core.result.Result.ok,bind_ok]
  have fields (s : Str) : key_event.split s ';' = ok (((raw s).splitOn 59).drop 0) := rfl
  have parts (s : Str) : key_event.split s ':' = ok (((raw s).splitOn 58).drop 0) := rfl
  erw [fields body,bind_ok]
  simp only [parts,bind_ok]
  obtain ⟨_|codes,field1,p1⟩ := fieldAt body 59 0
  · erw [field1,← p1]
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  erw [field1,← p1]
  simp only [uncurry,bind_ok,Option.map_some,Option.bind_eq_bind,Option.bind_some]
  obtain ⟨_|firstCode,field2,p2⟩ := fieldAt codes 58 0
  · erw [field2,← p2]
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  erw [field2,← p2]
  simp only [uncurry,bind_ok,Option.map_some,Option.bind_some]
  obtain ⟨code|err,num,n⟩ := number firstCode
  case Err =>
    rw [← n]
    simp [num,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  rw [← n]
  simp only [num,bind_ok,Option.bind_some]
  obtain ⟨_|mods,field3,p3⟩ := fieldAt body 59 1
  · erw [field3,← p3]
    simp only [uncurry,bind_ok,Option.map_none]
    exact ⟨_,rfl,rfl⟩
  erw [field3,← p3]
  simp only [uncurry,bind_ok,Option.map_some,modifiers,Option.bind_eq_bind]
  obtain ⟨_|mask,field4,p4⟩ := fieldAt mods 58 0
  · erw [field4,← p4]
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  erw [field4,← p4]
  simp only [uncurry,bind_ok,Option.map_some,Option.bind_some]
  rw [empty,bind_ok]
  split
  case' isFalse =>
    obtain ⟨value|err,numMask,nm⟩ := number mask
    case Err =>
      rw [← nm]
      simp [numMask,core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    rw [← nm]
    simp only [numMask,bind_ok,lift,Option.bind_some]
  all_goals
    obtain ⟨_|extra,field5,p5⟩ := fieldAt mods 58 1
    · erw [field5,← p5]
      simp only [uncurry,bind_ok,Option.map_none,core.option.Option.map_or,lift]
      refine ⟨_,rfl,?_⟩
      first | rfl | simp [event]; exact maskValue _
    erw [field5,← p5]
    simp only [uncurry,bind_ok,Option.map_some,core.option.Option.map_or,
      kitty_event.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StrOptionU32.call_once]
    obtain ⟨kind|err,k,kn⟩ := number extra
    case Err =>
      rw [← kn]
      simp [k,core.result.Result.ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    rw [← kn]
    simp only [k,bind_ok,core.result.Result.ok,lift,Option.bind_some]
    refine ⟨_,rfl,?_⟩
    first | rfl | simp [event]; exact maskValue _

theorem classified (s : Slice Std.U8) :
    ∃ x, kitty_key s = ok x ∧ x.map (fun k => Key.mk k.code.val k.mods.val) = key (raw s) ∧
      kitty_release s = ok (release (raw s)) := by
  obtain ⟨_|⟨k,kind⟩,call,result⟩ := parsed s
  · refine ⟨none,?_,?_,?_⟩ <;>
      simp [key,release,← result,kitty_key,kitty_release,call,
        entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.option.Option.is_some_and]
  simp only [key,release,← result,kitty_key,kitty_release,call,bind_ok,
    entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    entry.core.bool.Bool.then_some,core.option.Option.is_some_and,
    kitty_release.closure.Insts.CoreOpsFunctionFnOnceTuplePairKittyKeyU32Bool.call_once,
    KITTY_RELEASE,Option.map_some,Option.bind_eq_bind,Option.bind_some,event]
  by_cases h : kind = 3#u32
  · subst kind
    exact ⟨none,by simp,by simp [guard],by simp⟩
  · have ne : kind.val ≠ 3 := by scalar_tac
    refine ⟨some k,?_,?_,?_⟩ <;> simp [h,ne,guard]

end KeyEventProof
