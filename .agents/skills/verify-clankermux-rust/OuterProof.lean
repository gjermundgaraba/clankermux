import Proof
import V2.Outer
import Outer.Funs
open Aeneas Aeneas.Std Result
open V2.Client.Outer

namespace OuterProof
open outer alloc.collections.vec_deque

abbrev Bytes := alloc.vec.Vec Std.U8
abbrev Queue := VecDeque (vt.Shape × Nat) alloc.alloc.Global

def signature : vt.Shape → Shape
  | .Csi flag middle last => .csi (flag.map U8.bv) (middle.val.map U8.bv) last.bv
  | .Osc n => .osc (n.val.map U8.bv)
  | .Dcs tag => .dcs (tag.val.map U8.bv)
  | .Apc kind => .apc (kind.map U8.bv)

def view (x : vt.Shape × Nat) := (signature x.1,x.2)
def pending (s : Expect) := s.expected.items.map view

theorem arm (s : Expect) (q : vt.Shape) (now : Nat) :
    ∃ next, Expect.arm s q now = ok next ∧
      next.passthrough = s.passthrough ∧
      pending next = V2.Client.Outer.arm s.passthrough (pending s) (signature q) now := by
  cases enabled : s.passthrough <;>
    simp [Expect.arm,enabled,V2.Client.Outer.arm,pending,VecDeque.push_back,view]

theorem callbacks (s : Expect) (now : Nat) :
    ∃ size color, Expect.size s now = ok (none,size) ∧ Expect.color_scheme s now = ok (none,color) ∧
      pending size = V2.Client.Outer.arm s.passthrough (pending s) (.csi none [] 116) now ∧
      pending color = V2.Client.Outer.arm s.passthrough (pending s) (.csi (some 63) [] 110) now := by
  obtain ⟨size,got,_,reply⟩ := arm s (.Csi none (alloc.vec.Vec.new _) 116#u8) now
  obtain ⟨color,seen,_,status⟩ := arm s (.Csi (some 63#u8) (alloc.vec.Vec.new _) 110#u8) now
  exact ⟨size,color,by simp [Expect.size,got],by simp [Expect.color_scheme,seen],reply,status⟩

def recentOnly (now : Nat) (xs : List (vt.Shape × Nat)) :=
  xs.filter (fun x => now - x.2 < 2000000000)

def expired (s : Expect) (now : Nat) :=
  {s with expected := {s.expected with items := recentOnly now s.expected.items}}

private theorem keep (items : List (vt.Shape × Nat)) (now : Nat) :
    recent.keep Expect.expire.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairShapeInstantBool
      items now = ok (recentOnly now items) := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q,t⟩
    simp [recent.keep,recentOnly,List.filter_cons,Expect.expire.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairShapeInstantBool,
      Expect.expire.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairShapeInstantBool.call_mut,
      std.time.Instant.Insts.CoreOpsArithSubInstantDuration.sub,EXPIRY,core.time.Duration.from_secs,
      core.cmp.PartialOrd.lt.trait_default,core.cmp.PartialOrd.lt.default,core.cmp.PartialOrd.lt_body,
      core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp,compare_lt_iff_lt] at ih ⊢
    rw [ih];by_cases h : now - t < 2000000000 <;> simp [h]

theorem expire (s : Expect) (now : Nat) :
    Expect.expire s now = ok (expired s now) ∧ pending (expired s now) = live now (pending s) := by
  constructor
  · simp [Expect.expire,outer.alloc.collections.vec_deque.VecDeque.retain,
      recent.alloc.collections.vec_deque.VecDeque.retain,keep,expired]
  · simp [expired,pending,recentOnly,live,List.filter_map];rfl

private theorem byte (x y : Std.U8) : x.bv = y.bv ↔ x = y := by
  constructor
  · intro h
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat h)
  · exact (congrArg U8.bv)

private theorem allEq (xs ys : List Std.U8) (len : xs.length = ys.length) :
    (xs.zip ys).allM (fun x => core.cmp.PartialEqU8.eq x.1 x.2) =
      ok (decide (xs.map U8.bv = ys.map U8.bv)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all;rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      have recurse := ih ys (by simpa using len)
      simp only [List.zip_cons_cons,List.allM,recurse,List.map_cons,List.cons.injEq,byte]
      by_cases h : a = b <;> simp [h,core.cmp.impls.PartialEqU8.eq];rfl

private theorem vec (x y : Bytes) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 x y =
      ok (decide (x.val.map U8.bv = y.val.map U8.bv)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · rename_i h
    exact allEq _ _ h
  · rename_i h
    have diff : x.val.map U8.bv ≠ y.val.map U8.bv := by
      intro same
      exact h (by simpa using congrArg List.length same)
    simp [diff]

private theorem opt (x y : Option Std.U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 x y =
      ok (decide (x.map U8.bv = y.map U8.bv)) := by
  cases x <;> cases y <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.impls.PartialEqU8.eq,byte]

theorem equal (x y : vt.Shape) :
    vt.Shape.Insts.CoreCmpPartialEqShape.eq x y = ok (decide (signature x = signature y)) := by
  cases x <;> cases y <;>
    simp [vt.Shape.Insts.CoreCmpPartialEqShape.eq,vt.Shape.read_discriminant,signature,vec,opt,
      core.cmp.impls.PartialEqU8.eq,byte,lift]
  split <;> simp_all
  split <;> simp_all

private abbrev predicate := Expect.filter.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairShapeInstantBool

private theorem locate (items : List (vt.Shape × Nat)) (q : vt.Shape) :
    ∃ rest, recent.locate predicate items q =
      ok (items.findIdx? (fun e => decide (signature e.1 = signature q)),rest) := by
  induction items with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨rest,ih⟩ := ih
    rcases x with ⟨key,t⟩
    by_cases h : signature key = signature q
    · exact ⟨xs,by simp [recent.locate,List.findIdx?_cons,predicate,h,equal,
        Expect.filter.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairShapeInstantBool.call_mut]⟩
    · exact ⟨rest,by simp [recent.locate,List.findIdx?_cons,predicate,h,equal,ih,
        Expect.filter.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairShapeInstantBool.call_mut]⟩

private theorem erase (items : List (vt.Shape × Nat)) (q : vt.Shape) :
    consume (signature q) (items.map view) =
      (items.findIdx? (fun e => decide (signature e.1 = signature q))).map
        (fun i => (items.eraseIdx i).map view) := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : signature x.1 = signature q
    · simp [List.findIdx?_cons,view,consume,h]
    · simp [List.findIdx?_cons,view,consume,h,ih,Function.comp_def]

theorem position (q : vt.Shape) (s : Queue) (room : s.items.length ≤ Std.Usize.max) :
    ∃ hit, Expect.filter.closure_1.Insts.CoreOpsFunctionFnOnceTupleShapeOptionUsize.call_once s q = ok hit ∧
      consume (signature q) (s.items.map view) = hit.map (fun i => (s.items.eraseIdx i.val).map view) := by
  obtain ⟨_,search⟩ := locate s.items q
  rw [erase]
  cases found : s.items.findIdx? (fun e => decide (signature e.1 = signature q)) with
  | none =>
    rw [found] at search
    simp [Expect.filter.closure_1.Insts.CoreOpsFunctionFnOnceTupleShapeOptionUsize.call_once,
      VecDeque.iter,outer.core.iter.traits.iterator.Iterator.position.default,
      recent.core.iter.traits.iterator.Iterator.position.default,search,predicate] at search ⊢
  | some i =>
    rw [found] at search
    obtain ⟨lt,_,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    have fits : UScalar.inBounds .Usize i := by scalar_tac
    simp [Expect.filter.closure_1.Insts.CoreOpsFunctionFnOnceTupleShapeOptionUsize.call_once,
      VecDeque.iter,outer.core.iter.traits.iterator.Iterator.position.default,
      recent.core.iter.traits.iterator.Iterator.position.default,search,predicate,checkedMk fits,
      UScalar.ofNatCore_val_eq fits] at search ⊢

private abbrev filterStrings := Expect.filter.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairShapeInstantBool
private abbrev expectsStrings := Expect.expects_string.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairShapeInstantBool

private theorem seek (items : List (vt.Shape × Nat)) :
    ∃ rest, seekValue filterStrings items () = ok (strings (items.map view),rest) ∧
      seekValue expectsStrings items () = ok (strings (items.map view),rest) := by
  induction items with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨rest,f,g⟩ := ih
    rcases x with ⟨q,t⟩
    refine ⟨if isString (signature q) then xs else rest,?_⟩
    cases q <;> simp [strings,seekValue,view,signature,isString,vt.Shape.is_string,f,g,filterStrings,
      expectsStrings,Expect.filter.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairShapeInstantBool.call_mut,
      Expect.expects_string.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairShapeInstantBool.call_mut] at f g ⊢

theorem expects (s : Expect) (now : Nat) :
    Expect.expects_string s now = ok (strings (live now (pending s)),expired s now) := by
  obtain ⟨_,_,seen⟩ := seek (expired s now).expected.items
  rw [← (expire s now).2]
  simp [Expect.expects_string,(expire s now).1,pending,
    VecDeque.iter,outer.core.iter.traits.iterator.Iterator.any.default,seen,expectsStrings] at seen ⊢

abbrev Source := Sensor vt.Scan vt.Shape
abbrev Chunk := Slice Std.U8
abbrev Unit := V2.Client.Outer.UnitData

def segment (data : Chunk) (i n : Std.Usize) (q : Option vt.Shape) : Unit :=
  ⟨((data.val.drop i.val).take n.val).map U8.bv,q.map signature⟩

inductive Scanned (source : Source) (data : Chunk) (mode : Bool) : Std.Usize → List Unit → Prop where
  | finished (i : Std.Usize) (done : i.val = data.val.length) : Scanned source data mode i []
  | tail (i : Std.Usize) (more : i.val < data.val.length)
      (stop : source.scan (data.val.drop i.val) mode = .Incomplete) :
      Scanned source data mode i [⟨(data.val.drop i.val).map U8.bv,none⟩]
  | plain (i n j : Std.Usize) (rest) (more : i.val < data.val.length)
      (scan : source.scan (data.val.drop i.val) mode = .Plain n)
      (next : j.val = i.val + n.val) (within : j.val ≤ data.val.length)
      (later : Scanned source data mode j rest) :
      Scanned source data mode i (segment data i n none :: rest)
  | seq (i n j : Std.Usize) (rest) (more : i.val < data.val.length)
      (scan : source.scan (data.val.drop i.val) mode = .Sequence n)
      (next : j.val = i.val + n.val) (within : j.val ≤ data.val.length)
      (later : Scanned source data mode j rest) :
      Scanned source data mode i
        (segment data i n (source.shape ((data.val.drop i.val).take n.val)) :: rest)

private theorem range (data : Chunk) (i n j : Std.Usize)
    (next : j.val = i.val + n.val) (within : j.val ≤ data.val.length) :
    ∃ unit, i + n = ok j ∧
      core.slice.index.SliceIndexRangeUsizeSlice.index ⟨i,j⟩ data = ok unit ∧
      unit.val = (data.val.drop i.val).take n.val := by
  have h := UScalar.add_spec (x := i) (y := n) (by scalar_tac)
  obtain ⟨k,hk,eq⟩ := specResult h
  have same : k = j := UScalar.eq_of_val_eq (by omega)
  subst k
  simp [hk,core.slice.index.SliceIndexRangeUsizeSlice.index,next,(show i.val+n.val ≤ data.val.length by omega),List.slice]

private theorem suffix (data : Chunk) (i : Std.Usize) (within : i.val < data.val.length) :
    ∃ unit, core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨i⟩ data = ok unit ∧
      unit.val = data.val.drop i.val := by
  simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index,within.le]

private theorem append (out : Bytes) (xs : Chunk)
    (fits : out.val.length + xs.val.length ≤ Std.Usize.max) :
    ∃ v, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out xs = ok v ∧
      v.val = out.val ++ xs.val := by
  unfold alloc.vec.Vec.val at fits
  simp [alloc.vec.Vec.extend_from_slice, cloneBytes, fits, alloc.vec.Vec.val, alloc.vec.Vec.from]

open V2.Client.Outer (filter)

theorem applyFilter (data : Chunk) (source : Source) (mode : Bool) (i : Std.Usize) (units : List Unit)
    (s : Queue) (out : Bytes) (space : s.items.length ≤ Std.Usize.max)
    (small : out.val.length ≤ i.val) (runs : Scanned source data mode i units) :
    ∃ queue bytes, Expect.filter_loop s data source mode out i = ok (queue,bytes) ∧
      (queue.items.map view,bytes.val.map U8.bv) = filter (s.items.map view) (out.val.map U8.bv) units := by
  induction runs generalizing s out with
  | finished i done =>
    rw [Expect.filter_loop]
    simp [done,filter]
  | tail i more stop =>
    obtain ⟨slice,read,bytes⟩ := suffix data i more
    obtain ⟨v,added,exactBytes⟩ := append out slice (by rw [bytes,List.length_drop];scalar_tac)
    rw [Expect.filter_loop]
    simp [more,read,SensorScanShape.scan,bytes,stop,added,exactBytes,filter]
  | plain i n j rest more scan next within _ ih =>
    obtain ⟨slice,read,bytes⟩ := suffix data i more
    obtain ⟨chunk,plus,part,value⟩ := range data i n j next within
    have sz : chunk.val.length ≤ n.val := by simp [value]
    obtain ⟨v,added,exactBytes⟩ := append out chunk (by scalar_tac)
    obtain ⟨q,b,ran,pair⟩ := ih s v space (by rw [exactBytes,List.length_append];omega)
    rw [Expect.filter_loop]
    refine ⟨q,b,?_,?_⟩
    · simp [more,read,SensorScanShape.scan,bytes,scan,plus,part,added,ran]
    · simpa [filter,exactBytes,value,segment] using pair
  | seq i n j rest more scan next within _ ih =>
    obtain ⟨slice,read,bytes⟩ := suffix data i more
    obtain ⟨chunk,plus,part,value⟩ := range data i n j next within
    have sz : chunk.val.length ≤ n.val := by simp [value]
    have step : ∃ hit, outer.core.option.Option.and_then
        Expect.filter.closure_1.Insts.CoreOpsFunctionFnOnceTupleShapeOptionUsize
        (source.shape chunk.val) s = ok hit ∧
        ((source.shape chunk.val).map signature).bind (fun x => consume x (s.items.map view)) =
          hit.map (fun k => (s.items.eraseIdx k.val).map view) := by
      cases source.shape chunk.val with
      | none => exact ⟨none,rfl,rfl⟩
      | some q => exact position q s space
    obtain ⟨hit,found,erase⟩ := step
    rw [Expect.filter_loop]
    cases hit with
    | none =>
      obtain ⟨v,added,exactBytes⟩ := append out chunk (by scalar_tac)
      obtain ⟨q,b,ran,pair⟩ := ih s v space (by rw [exactBytes,List.length_append];omega)
      refine ⟨q,b,?_,?_⟩
      · simp [more,read,SensorScanShape.scan,bytes,scan,plus,part,SensorScanShape.shape,found,added,ran]
      · simpa [segment,filter,← value,erase,exactBytes] using pair
    | some k =>
      obtain ⟨q,b,ran,pair⟩ := ih {s with items := s.items.eraseIdx k.val} out
        ((List.eraseIdx_sublist _ _).length_le.trans space) (by omega)
      refine ⟨q,b,?_,?_⟩
      · simp [more,read,SensorScanShape.scan,bytes,scan,plus,part,SensorScanShape.shape,found,ran,
          outer.alloc.collections.vec_deque.VecDeque.remove,recent.alloc.collections.vec_deque.VecDeque.remove]
      · simpa [segment,filter,← value,erase] using pair

theorem bypass (s : Expect) (data : Chunk) (source : Source) (now : Nat)
    (empty : live now (pending s) = []) :
    ∃ bytes, Expect.filter s data source now = ok (bytes,expired s now) ∧ bytes.val = data.val := by
  obtain ⟨v,copy,same⟩ := specResult (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 data (by intros; rfl))
  rw [← (expire s now).2] at empty
  simp [pending] at empty
  exact ⟨v,by simp [Expect.filter,(expire s now).1,outer.alloc.collections.vec_deque.VecDeque.is_empty,
    empty,copy],congrArg Slice.val same.symm⟩

theorem sending (s : Expect) (data : Chunk) (source : Source) (now : Nat) (units : List Unit)
    (room : s.expected.items.length ≤ Std.Usize.max)
    (present : live now (pending s) ≠ [])
    (scan : Scanned source data (strings (live now (pending s))) 0#usize units) :
    ∃ bytes next, Expect.filter s data source now = ok (bytes,next) ∧
      next.passthrough = s.passthrough ∧
      (pending next,bytes.val.map U8.bv) = filter (live now (pending s)) [] units := by
  rw [← (expire s now).2] at present scan ⊢
  let q := (expired s now).expected
  have small : q.items.length ≤ Std.Usize.max := List.filter_sublist.length_le.trans room
  obtain ⟨_,seen,_⟩ := seek q.items
  obtain ⟨queue,bytes,ran,result⟩ := applyFilter data source _ 0#usize units q
    (alloc.vec.Vec.with_capacity _ (Slice.len data)) small (by simp [alloc.vec.Vec.with_capacity]) scan
  refine ⟨bytes,{expired s now with expected := queue},?_,rfl,result⟩
  simp [pending] at present
  unfold q at seen ran
  simp [Expect.filter,(expire s now).1,outer.alloc.collections.vec_deque.VecDeque.is_empty,
    present,VecDeque.iter,outer.core.iter.traits.iterator.Iterator.any.default,seen,filterStrings,
    ran,pending] at seen ran ⊢

theorem learn (s : Expect) (data : Chunk) (source : Source) (i : Std.Usize) (units : List Unit)
    (enabled : s.passthrough = true) (runs : Scanned source data true i units) :
    ∃ next, Expect.write_pty_loop s data source i = ok next ∧ next.passthrough = true ∧
      pending next = remember source.time i.val (pending s) units := by
  induction runs generalizing s with
  | finished i done =>
    rw [Expect.write_pty_loop]
    simp [done,enabled,remember]
  | tail i more stop =>
    obtain ⟨slice,read,bytes⟩ := suffix data i more
    rw [Expect.write_pty_loop]
    simp [more,read,SensorScanShape.scan,bytes,stop,enabled,remember]
  | plain i n j rest more scan next within _ ih =>
    obtain ⟨slice,read,bytes⟩ := suffix data i more
    obtain ⟨_,plus,_⟩ := range data i n j next within
    obtain ⟨state,ran,active,exactState⟩ := ih s enabled
    rw [Expect.write_pty_loop]
    refine ⟨state,?_,active,?_⟩
    · simp [more,read,SensorScanShape.scan,bytes,scan,plus,ran]
    · simpa [segment,remember,List.length_take,Nat.min_eq_left (show n.val ≤ data.val.length-i.val by omega),next] using exactState
  | seq i n j rest more scan next within _ ih =>
    obtain ⟨slice,read,bytes⟩ := suffix data i more
    obtain ⟨chunk,plus,part,value⟩ := range data i n j next within
    have size : chunk.val.length = n.val := by
      simp [value,List.length_take,Nat.min_eq_left (show n.val ≤ data.val.length-i.val by omega)]
    rw [Expect.write_pty_loop]
    cases status : source.shape chunk.val with
    | none =>
      obtain ⟨state,ran,active,exactState⟩ := ih s enabled
      refine ⟨state,?_,active,?_⟩
      · simp [more,read,SensorScanShape.scan,bytes,scan,plus,part,SensorScanShape.shape,status,ran]
      · simpa [segment,remember,← value,status,size,next] using exactState
    | some q =>
      obtain ⟨updated,added,pass,after⟩ := arm s q (source.time i.val)
      obtain ⟨state,ran,active,exactState⟩ := ih updated (pass.trans enabled)
      refine ⟨state,?_,active,?_⟩
      · simp [more,read,SensorScanShape.scan,bytes,scan,plus,part,SensorScanShape.shape,status,
          SensorScanShape.time,added,ran]
      · simpa [segment,remember,← value,status,size,next,after,V2.Client.Outer.arm,enabled] using exactState

theorem responses (s : Expect) (data : Chunk) (source : Source) (units : List Unit)
    (runs : s.passthrough → Scanned source data true 0#usize units) :
    ∃ next, Expect.write_pty s data source = ok next ∧ next.passthrough = s.passthrough ∧
      pending next = if s.passthrough then remember source.time 0 (pending s) units else pending s := by
  cases enabled : s.passthrough with
  | false => simp [Expect.write_pty,enabled]
  | true =>
    obtain ⟨next,ran,pass,result⟩ := learn s data source _ units enabled (runs enabled)
    exact ⟨next,by simp [Expect.write_pty,enabled,ran],pass,by simpa using result⟩

end OuterProof
