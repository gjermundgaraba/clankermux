import KeyRoute.Funs
import KeyEventProof
import KeyScanProof
import V2.KeyRoute

open Aeneas Aeneas.Std Result key_route V2.Client.KeyRoute
open alloc.vec
open KeyEventProof (raw)

namespace KeyRouteProof

abbrev Bytes := Vec Std.U8
abbrev Chunk := Slice Std.U8

private theorem singleton (s : Chunk) (x : Std.U8) :
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s (Array.make 1#usize [x]) =
      ok (decide (raw s = [x.bv])) := by
  unfold Slice.Insts.CoreCmpPartialEqArray.eq
  cases h : s.val with
  | nil => simp [core.slice.cmp.PartialEqSlice.eq,raw,h]
  | cons b rest =>
    cases rest with
    | cons => simp [core.slice.cmp.PartialEqSlice.eq,raw,h]
    | nil =>
      have same : b.bv = x.bv ↔ b = x := by
        cases b; cases x; simp
      simp [core.slice.cmp.PartialEqSlice.eq,raw,h,same,List.allM]
      split <;> rename_i e
      · rw [UScalar.eq_of_val_eq e]; simp; rfl
      · have ne : b ≠ x := by rintro rfl; contradiction
        rw [decide_eq_false ne]; rfl

theorem codepoint (b : Std.U8) :
    ∃ n, kitty_ctrl_codepoint b = ok n ∧ n.val = V2.Client.KeyRoute.control b.bv := by
  unfold kitty_ctrl_codepoint V2.Client.KeyRoute.control
  simp only [UScalar.bv_toNat]
  by_cases first : 1 ≤ b.val ∧ b.val ≤ 26
  · obtain ⟨n,add,h⟩ := checkedSum b 96#u8 (by scalar_tac) rfl
    simp [first,add,h]
  by_cases second : 27 ≤ b.val ∧ b.val ≤ 31
  · obtain ⟨n,add,h⟩ := checkedSum b 64#u8 (by scalar_tac) rfl
    have a : 1 ≤ b.val := by omega
    have z : ¬ b.val ≤ 26 := by omega
    simp [second,a,z,add,h]
  rcases show b.val = 0 ∨ 31 < b.val by omega with zero|high
  · have eq : b = 0#u8 := UScalar.eq_of_val_eq zero
    subst b; refine ⟨32#u32,?_,rfl⟩
    exact bind_ok 32#u8 (fun v => ok (core.convert.num.FromU32U8.from v))
  by_cases del : b.val = 127
  · have eq : b = 127#u8 := UScalar.eq_of_val_eq del
    subst b; refine ⟨63#u32,?_,rfl⟩
    exact bind_ok 63#u8 (fun v => ok (core.convert.num.FromU32U8.from v))
  have a : 1 ≤ b.val := by omega
  have z : ¬ b.val ≤ 26 := by omega
  have h : 27 ≤ b.val := by omega
  simp [a,z,h,not_le.mpr high,del,show b.val ≠ 0 by omega]
  cases b with
  | mk bits =>
    change 31 < bits.toNat at high
    change ¬ bits.toNat = 127 at del
    split <;> simp_all

private def decoded (k : vt.KittyKey) : V2.Client.KeyEvent.Key :=
  ⟨k.code.val,k.mods.val⟩

theorem observed (s : Chunk) :
    ∃ x, vt.kitty_key s = ok x ∧ x.map decoded = V2.Client.KeyEvent.key (raw s) ∧
      vt.kitty_release s = ok (V2.Client.KeyEvent.release (raw s)) := by
  obtain ⟨x,h,r,c⟩ := KeyEventProof.classified s
  refine ⟨_,by simp only [vt.kitty_key,h,bind_ok]; rfl,?_,c⟩
  rw [Option.map_map]
  exact r

private theorem compare (x : Option vt.KittyKey) (a b : Std.U32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      vt.KittyKey.Insts.CoreCmpPartialEqKittyKey x (some ⟨a,b⟩) =
    ok (decide (x.map decoded = some ⟨a.val,b.val⟩)) := by
  cases x with
  | none => rfl
  | some k =>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,vt.KittyKey.Insts.CoreCmpPartialEqKittyKey.eq,
      decoded]
    split <;> simp_all
    exact ⟨by rintro rfl; rfl,UScalar.eq_of_val_eq⟩

theorem armed (s : Shell) (unit : Chunk) :
    s.is_prefix unit = ok (shortcut s.opts.detach_key.bv (raw unit)) := by
  obtain ⟨x,k,key,_⟩ := observed unit
  obtain ⟨code,call,n⟩ := codepoint s.opts.detach_key
  simp only [Shell.is_prefix,Shared0Slice.Insts.CoreCmpPartialEqArray.eq,singleton,
    shortcut,bind_ok,k,call,compare,key,n,KITTY_CTRL]
  split <;> simp_all

def unitSize (v : vt.RouteSpan) (endPos i : Std.Usize) : Result Std.Usize :=
  match v with
  | .Sequence n => ok n
  | .Plain _ => ok 1#usize
  | .Incomplete => endPos - i

private theorem next (bytes : Bytes) (strings : Bool) (i : Std.Usize)
    (inside : i.val < bytes.val.length) :
    let xs := (bytes.val.drop i.val).map U8.bv
    ∃ part tag n j unit,
      Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes ⟨i⟩ = ok part ∧
      vt.scan part strings = ok tag ∧
      unitSize tag bytes.len i = ok n ∧
      i + n = ok j ∧
      Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨i,j⟩ = ok unit ∧
      i.val < j.val ∧ j.val ≤ bytes.val.length ∧
      raw unit = xs.take (width strings xs) ∧
      (bytes.val.drop j.val).map U8.bv = xs.drop (width strings xs) := by
  intro xs
  have ne : xs ≠ [] := by simp [xs]; omega
  obtain ⟨part,suffix,rest⟩ : ∃ part,
      Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes ⟨i⟩ = ok part ∧
      part.val = bytes.val.drop i.val := by
    unfold Vec.val at inside
    simp [Vec.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,Vec.val,inside.le]
  obtain ⟨tag,call,view⟩ := KeyScanProof.classify part strings
  rw [rest] at view
  have h : ∃ t n, vt.scan part strings = ok t ∧ unitSize t bytes.len i = ok n ∧ n.val = width strings xs := by
    unfold width
    rw [show V2.Client.KeyScan.scan strings xs = _ from view.symm]
    cases tag with
    | Plain len => exact ⟨.Plain len,1#usize,by simp [vt.scan,call],rfl,rfl⟩
    | Sequence len => exact ⟨.Sequence len,len,by simp [vt.scan,call],rfl,rfl⟩
    | Incomplete =>
      obtain ⟨n,sub,len⟩ := specResult (UScalar.sub_spec (x := bytes.len) (y := i) (by scalar_tac))
      exact ⟨.Incomplete,n,by simp [vt.scan,call],sub,by simp [KeyScanProof.view,xs,len]⟩
  obtain ⟨t,n,scan,size,count⟩ := h
  have possible := advances strings xs ne
  have fits : i.val + n.val ≤ bytes.val.length := by
    have length : xs.length = bytes.val.length - i.val := by simp [xs]
    omega
  obtain ⟨j,add,sum⟩ := checkedSum i n (by scalar_tac) rfl
  have get : ∃ unit, Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      bytes ⟨i,j⟩ = ok unit ∧ unit.val = (bytes.val.drop i.val).take n.val := by
    unfold Vec.val at fits
    simp [Vec.index,core.slice.index.SliceIndexRangeUsizeSlice.index,Vec.val,List.slice,sum,fits]
  obtain ⟨unit,get,unitEq⟩ := get
  refine ⟨part,t,n,j,unit,suffix,scan,size,add,get,by omega,by omega,?_,?_⟩
  · rw [← count]; simp [raw,unitEq,xs]
  · rw [← count]; simp [sum,xs]

def contents (v : Bytes) := v.val.map U8.bv

def held : Option Bytes → Nat
  | none => 0
  | some v => v.val.length

def Routed (opts : key_route.Options) (call : Result (KeyAction × Shell))
    (result : Decision) :=
  ∃ action final, call = ok (action,final) ∧ final.opts = opts ∧
    match action with
    | .Detach b => result = .detach (contents b) ∧ final.armed = none
    | .Send b => result = .proceed ⟨final.armed.map contents,contents b⟩

private theorem extend (out : Bytes) (xs : Chunk)
    (fits : out.val.length + xs.val.length ≤ Std.Usize.max) :
    ∃ v, Vec.extend_from_slice core.clone.CloneU8 out xs = ok v ∧
      v.val = out.val ++ xs.val := by
  unfold Vec.val at fits
  simp [Vec.extend_from_slice, cloneBytes, fits, Vec.val, Vec.from]

private theorem onCall {α : Type} {opts call output} {run : α → Result (KeyAction × Shell)}
    (n : α) (eq : call = ok n) (r : Routed opts (run n) output) :
    Routed opts (Aeneas.Std.bind call run) output := by rw [eq,bind_ok]; exact r

theorem walk (s : Shell) (bytes : Bytes) (strings : Bool) (out : Bytes) (i : Std.Usize)
    (room : out.val.length + held s.armed + (bytes.val.length - i.val) ≤ Std.Usize.max) :
    Routed s.opts (s.route_loop bytes strings out i)
      (route s.opts.detach_key.bv strings ⟨s.armed.map contents,contents out⟩
        ((bytes.val.drop i.val).map U8.bv)) := by
  rw [Shell.route_loop,route]
  by_cases inside : i.val < bytes.val.length
  · have active : i < bytes.len := inside
    have ne : (bytes.val.drop i.val).map U8.bv ≠ [] := by simp; omega
    obtain ⟨part,tag,n,j,unit,suffix,scan,size,add,get,lt,within,span,rest⟩ :=
      next bytes strings i inside
    have len : unit.val.length + (bytes.val.length - j.val) = bytes.val.length - i.val := by
      have hu := congrArg List.length span
      have hr := congrArg List.length rest
      let tail := (bytes.val.drop i.val).map U8.bv
      have equal := congrArg List.length (List.take_append_drop (width strings tail) tail)
      rw [List.length_append,← hu,← hr] at equal
      simp only [raw,tail,List.length_map,List.length_drop] at equal
      omega
    unfold unitSize at size
    simp only [ite_eq_left active,suffix,scan,bind_ok,
      dite_eq_right ne,← span,← rest]
    apply onCall n
    · cases tag <;> exact size
    simp only [bind_ok,add,get,core.option.Option.take]
    cases h : s.armed with
    | none =>
      simp only [armed,bind_ok,Option.map_none,step]
      split
      · obtain ⟨v,copy,same⟩ := specResult (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 unit
          (by intro x _; rfl))
        rw [copy,bind_ok]
        have eq : v.val = unit.val := by simp [same,Vec.val]
        have run := walk {s with armed := some v} bytes strings out j (by
          simp only [h,held,eq] at room ⊢
          omega)
        simpa only [contents,Option.map_some,eq,raw] using! run
      · obtain ⟨v,append,eq⟩ := extend out unit (by omega)
        simp only [append,bind_ok]
        have run := walk {s with armed := none} bytes strings v j (by
          simp only [held,eq,List.length_append]
          omega)
        simpa only [contents,Option.map_none,eq,List.map_append,raw] using! run
    | some prior =>
      obtain ⟨k,key,observedKey,release⟩ := observed unit
      apply onCall _ release
      simp only [Option.map_some,step]
      simp only [h,held] at room
      by_cases up : V2.Client.KeyEvent.release (raw unit) = true
      · obtain ⟨v,append,eq⟩ := extend prior unit (by omega)
        simp only [ite_eq_left up,append,bind_ok]
        have run := walk {s with armed := some v} bytes strings out j (by
          simp only [held,eq,List.length_append]
          omega)
        simpa only [contents,Option.map_some,eq,List.map_append,raw] using! run
      simp only [ite_eq_right up,singleton,bind_ok,key,lift,compare,observedKey,armed,quit,
        show (100#u8).bv = 100 from rfl]
      by_cases d : raw unit = [100]
      · simp only [d,decide_true,Bool.true_or,ite_true]
        exact ⟨.Detach out,{s with armed := none},rfl,rfl,rfl,rfl⟩
      have c : (core.convert.num.FromU32U8.from 100#u8).val = 100 := rfl
      simp only [decide_eq_false d,Bool.false_or,Bool.false_eq_true,ite_false,c,
        show (0#u32).val = 0 from rfl]
      by_cases kitty : V2.Client.KeyEvent.key (raw unit) = some ⟨100,0⟩
      · simp only [decide_eq_true kitty,ite_true]
        exact ⟨.Detach out,{s with armed := none},rfl,rfl,rfl,rfl⟩
      simp only [decide_eq_false kitty,Bool.false_eq_true,ite_false]
      by_cases again : shortcut s.opts.detach_key.bv (raw unit) = true
      · obtain ⟨v,append,eq⟩ := extend out unit (by omega)
        simp only [ite_eq_left again,bind_ok,append]
        have run := walk {s with armed := none} bytes strings v j (by
          simp only [held,eq,List.length_append]
          omega)
        simpa only [contents,Option.map_none,eq,List.map_append,raw] using! run
      · have same : prior.deref.val = prior.val := by simp [Vec.deref,Vec.val]
        obtain ⟨v,append,eq⟩ := extend out prior.deref (by rw [same]; omega)
        obtain ⟨w,append',eq'⟩ := extend v unit (by simp only [eq,List.length_append,same]; omega)
        simp only [ite_eq_right again,append,bind_ok,append']
        have run := walk {s with armed := none} bytes strings w j (by
          simp only [held,eq',eq,same,List.length_append]
          omega)
        simpa only [contents,Option.map_none,eq',eq,same,List.map_append,raw] using! run
  · have done : ¬ i < bytes.len := inside
    have empty := List.drop_eq_nil_of_le (show bytes.val.length ≤ i.val by omega)
    simp only [ite_eq_right done,empty,List.map_nil]
    exact ⟨_,_,rfl,rfl,rfl⟩
termination_by bytes.val.length - i.val
decreasing_by all_goals omega

theorem process (s : Shell) (bytes : Bytes) (strings : Bool)
    (room : held s.armed + bytes.val.length ≤ Std.Usize.max) :
    Routed s.opts (s.route bytes strings)
      (route s.opts.detach_key.bv strings ⟨s.armed.map contents,[]⟩ (contents bytes)) := by
  rw [Shell.route]
  have run := walk s bytes strings (Vec.with_capacity Std.U8 bytes.len) 0#usize (by
    simpa [Vec.with_capacity] using room)
  simpa [Vec.with_capacity,contents] using run

end KeyRouteProof
