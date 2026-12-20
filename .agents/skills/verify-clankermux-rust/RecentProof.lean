import Recent.Funs
import Proof
import V2.Recent

open Aeneas Aeneas.Std Result
open alloc.collections.vec_deque recent
namespace RecentProof

abbrev Queue (K V : Type) := VecDeque (Entry K V) alloc.alloc.Global

variable {K V : Type}

def view (e : Entry K V) : V2.Recent.Item K V := ⟨e.key, e.revision.val, e.value, e.bytes.val⟩

def weight (xs : List (Entry K V)) := (xs.map (fun e => e.bytes.val)).sum

def Fits (q : Queue K V) : Prop := q.items.length ≤ 8 ∧ weight q.items ≤ 8388608

theorem empty (K V : Type) : Fits (⟨[],0⟩ : Queue K V) := by simp [Fits, weight]

theorem initial (V : Type) (d : core.cmp.Eq K) :
    Recent.new V d = ok (⟨[], 0⟩ : Queue K V) ∧ Fits (⟨[], 0⟩ : Queue K V) := by
  refine ⟨?_, empty K V⟩
  simp [Recent.new, std.sync.poison.mutex.Mutex.Insts.CoreDefaultDefault.default,
    VecDequeTGlobal.Insts.CoreDefaultDefault.default, VecDequeTGlobal.new]

theorem sub {p q : Queue K V} (fits : Fits q) (h : p.items.Sublist q.items) : Fits p := by
  refine ⟨h.length_le.trans fits.1, Nat.le_trans ?_ fits.2⟩
  unfold weight
  exact List.Sublist.sum_le_sum (h.map (fun e => e.bytes.val)) (fun x _ => Nat.zero_le x)

def strEq : core.cmp.Eq String :=
  ⟨{eq := alloc.string.String.Insts.CoreCmpPartialEqString.eq}, fun _ => ok ()⟩

variable [DecidableEq K]

structure Agrees (d : core.cmp.Eq K) : Prop where
  equal (x y : K) : d.partialEqInst.eq x y = ok (decide (x = y))
  different (x y : K) : d.partialEqInst.ne x y = ok (decide (x ≠ y))

theorem strings : Agrees strEq := by
  constructor <;> intro x y <;> by_cases he : x = y <;>
    simp [strEq, alloc.string.String.Insts.CoreCmpPartialEqString.eq, he]

open core.iter.traits.iterator.Iterator

private abbrev predicate (V : Type) (d : core.cmp.Eq K) :=
  get.closure.Insts.CoreOpsFunctionFnMutTupleShared0EntryBool V d

theorem search {d : core.cmp.Eq K} (law : Agrees d) (items : List (Entry K V)) (key : K) :
    ∃ rest, locate (predicate V d) items key = ok (items.findIdx? (fun e => decide (e.key = key)), rest) := by
  induction items with
  | nil => exact ⟨[], by simp [locate]⟩
  | cons e items ih =>
    obtain ⟨rest, ih⟩ := ih
    by_cases yes : e.key = key
    · exact ⟨items, by simp [locate, List.findIdx?_cons, predicate, yes, law.equal,
        get.closure.Insts.CoreOpsFunctionFnMutTupleShared0EntryBool.call_mut, core.cmp.impls.PartialEqShared.eq]⟩
    · exact ⟨rest, by simp [locate, List.findIdx?_cons, predicate, yes, law.equal,
        get.closure.Insts.CoreOpsFunctionFnMutTupleShared0EntryBool.call_mut, core.cmp.impls.PartialEqShared.eq, ih]⟩

theorem absent {d : core.cmp.Eq K} (law : Agrees d) (q : Queue K V) (key : K) (rev : Std.U64)
    (miss : q.items.findIdx? (fun e => decide (e.key = key)) = none) :
    recent.get d q key rev = ok (none, q) := by
  obtain ⟨_, call⟩ := search law q.items key
  rw [miss] at call
  simp [recent.get, VecDeque.iter, recent.core.iter.traits.iterator.Iterator.position.default, call,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem lookup {d : core.cmp.Eq K} (law : Agrees d) (q : Queue K V) (key : K) (rev : Std.U64)
    (room : q.items.length ≤ Std.Usize.max) {i : Nat}
    (found : q.items.findIdx? (fun e => decide (e.key = key)) = some i) :
    ∃ e ∈ q.items, e.key = key ∧ q.items[i]? = some e ∧
      recent.get d q key rev = ok (if e.revision = rev then (some e.value, q)
        else (none, { q with items := q.items.eraseIdx i })) := by
  obtain ⟨lt, same, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have fits : UScalar.inBounds .Usize i := by scalar_tac
  obtain ⟨_, call⟩ := search law q.items key
  rw [found] at call
  refine ⟨q.items[i], List.getElem_mem lt, of_decide_eq_true same, List.getElem?_eq_getElem lt, ?_⟩
  have pos := UScalar.ofNatCore_val_eq fits
  by_cases current : q.items[i].revision = rev <;>
    simp [recent.get, VecDeque.iter, recent.core.iter.traits.iterator.Iterator.position.default, call, checkedMk fits,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      recent.alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index, pos, lt, current,
      recent.alloc.collections.vec_deque.VecDeque.remove, recent.alloc.sync.Arc.Insts.CoreCloneClone.clone]
  exact fun eq => current (by scalar_tac)

theorem query {d : core.cmp.Eq K} (law : Agrees d) (q : Queue K V) (key : K) (rev : Std.U64)
    (bound : Fits q) :
    ∃ value next, recent.get d q key rev = ok (value,next) ∧ next.items.Sublist q.items ∧
      V2.Recent.get (q.items.map view) key rev.val = (value, next.items.map view) ∧
      ∀ v, value = some v → next = q ∧ ∃ e ∈ q.items, e.key = key ∧ e.revision = rev ∧ e.value = v := by
  unfold V2.Recent.get
  rw [List.findIdx?_map]
  rw [show ((fun e : V2.Recent.Item K V => decide (e.key = key)) ∘ view) =
    (fun e : Entry K V => decide (e.key = key)) from rfl]
  cases h : q.items.findIdx? (fun e => decide (e.key = key)) with
  | none => exact ⟨_, _, absent law q key rev h, List.Sublist.refl _, rfl, by simp⟩
  | some i =>
    have room : q.items.length ≤ Std.Usize.max := by have := bound.1; scalar_tac
    obtain ⟨e,mem,eq,atIndex,call⟩ := lookup law q key rev room h
    simp only [List.getElem?_map, atIndex, Option.map_some]
    by_cases same : e.revision = rev
    · rw [ite_eq_left same] at call
      exact ⟨_, _, call, List.Sublist.refl _, by simp [view, same], by
        rintro _ h; cases h; exact ⟨rfl,e,mem,eq,same,rfl⟩⟩
    · rw [ite_eq_right same] at call
      have stale : e.revision.val ≠ rev.val := fun h => same (UScalar.eq_of_val_eq h)
      exact ⟨_, _, call, List.eraseIdx_sublist _ _, by simp [view, stale, List.eraseIdx_map], by simp⟩

private abbrev differs (V : Type) (d : core.cmp.Eq K) :=
  insert.closure.Insts.CoreOpsFunctionFnMutTupleShared1EntryBool V d

theorem retained {d : core.cmp.Eq K} (law : Agrees d) (items : List (Entry K V)) (key : K) :
    keep (differs V d) items key = ok (items.filter (fun e => decide (e.key ≠ key))) := by
  induction items with
  | nil => rfl
  | cons e items ih =>
    simp [keep, differs, insert.closure.Insts.CoreOpsFunctionFnMutTupleShared1EntryBool.call_mut,
      law.different, ih, List.filter_cons]

private abbrev cost (V : Type) (d : core.cmp.Eq K) :=
  insert.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0EntryUsize V d

private abbrev iterator (V : Type) (d : core.cmp.Eq K) :=
  recent.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (recent.alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      (Entry K V)) (cost V d)

omit [DecidableEq K] in
theorem total (d : core.cmp.Eq K) (items : List (Entry K V)) (n : Std.Usize)
    (bound : n.val + weight items ≤ Std.Usize.max) :
    Usize.sumFrom (iterator V d) ⟨items, ()⟩ n = UScalar.tryMk .Usize (n.val + weight items) := by
  induction items generalizing n with
  | nil =>
    rw [Usize.sumFrom, loop.eq_def]
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      weight, checkedMk n.hBounds]
    apply UScalar.eq_of_val_eq; rw [UScalar.ofNatCore_val_eq]
  | cons e items ih =>
    change n.val + (e.bytes.val + weight items) ≤ Std.Usize.max at bound
    rw [Usize.sumFrom, loop.eq_def]
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      insert.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0EntryUsize.call_mut]
    have next : UScalar.inBounds .Usize (n.val + e.bytes.val) := by scalar_tac
    rw [show n + e.bytes = ok (UScalar.ofNatCore _ next) by exact checkedMk next, bind_ok]
    have step := ih (UScalar.ofNatCore _ next) (by rw [UScalar.ofNatCore_val_eq]; omega)
    rw [UScalar.ofNatCore_val_eq, Nat.add_assoc] at step
    simpa [Usize.sumFrom, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      insert.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0EntryUsize.call_mut, weight] using step

omit [DecidableEq K] in
theorem weightView (xs : List (Entry K V)) : V2.Recent.weight (xs.map view) = weight xs := by
  simp [V2.Recent.weight, weight, Function.comp_def, view]

omit [DecidableEq K] in
theorem evict (xs : List (Entry K V)) (cut incoming : Nat) (n : Std.Usize)
    (bound : xs.length ≤ 8) (small : incoming ≤ 8388608) (sum : n.val = incoming + weight xs) :
    ∃ ys, insert_loop 8388608#usize ⟨xs, cut⟩ n = ok ⟨ys,cut⟩ ∧ ys.Sublist xs ∧
      ys.map view = V2.Recent.suffix (8388608 - incoming) (xs.map view) := by
  induction xs generalizing n with
  | nil =>
    refine ⟨[], ?_, List.Sublist.refl _, rfl⟩
    rw [insert_loop, loop.eq_1]
    simp [weight] at sum
    simp [insert_loop.body, ENTRIES, VecDeque.len, checkedMk (by scalar_tac : UScalar.inBounds .Usize 0),
      sum, Nat.not_lt.mpr small]
  | cons e xs ih =>
    change n.val = incoming + (e.bytes.val + weight xs) at sum
    have count : UScalar.inBounds .Usize (xs.length + 1) := by simp at bound; scalar_tac
    have viewSize : V2.Recent.weight (view e :: xs.map view) = e.bytes.val + weight xs :=
      weightView (e :: xs)
    by_cases ready : xs.length + 1 ≤ 7 ∧ n.val ≤ 8388608
    · refine ⟨_, ?_, List.Sublist.refl _, ?_⟩
      · rw [insert_loop, loop.eq_1]
        simp [insert_loop.body, ENTRIES, VecDeque.len, checkedMk count, Nat.not_lt.mpr ready.2,
          show ¬8 ≤ xs.length + 1 by omega]
      · simp [V2.Recent.suffix, ready.1, viewSize, show e.bytes.val + weight xs ≤ 8388608 - incoming by omega]
    · have step : ∃ y, n - e.bytes = ok y ∧ y.val = incoming + weight xs := by
        obtain ⟨y,eq,h⟩ := checkedDiff n e.bytes (by omega)
        exact ⟨y,eq,by omega⟩
      obtain ⟨y,sub,val⟩ := step
      obtain ⟨ys,rest,sublist,last⟩ := ih y (by simp at bound; omega) val
      refine ⟨ys, ?_, sublist.cons e, ?_⟩
      · unfold insert_loop at *
        rw [loop.eq_1]
        by_cases full : 8 ≤ xs.length + 1
        · simpa [insert_loop.body, ENTRIES, VecDeque.len, checkedMk count, full,
            VecDeque.pop_front, core.option.Option.unwrap, sub] using rest
        · have heavy : 8388608 < n.val := by omega
          simpa [insert_loop.body, ENTRIES, VecDeque.len, checkedMk count, full, heavy,
            VecDeque.pop_front, core.option.Option.unwrap, sub] using rest
      · simp [V2.Recent.suffix, viewSize, last]
        omega
private theorem maxBytes : MAX_BYTES = ok (8388608#usize) := by
  have first : (8#usize) * (1024#usize) = ok (8192#usize) := by
    change UScalar.tryMk .Usize ((8#usize).val * (1024#usize).val) = _
    exact checkedMk (by scalar_tac)
  rw [MAX_BYTES, first, bind_ok]
  exact checkedMk (by scalar_tac)

omit [DecidableEq K] in
theorem valid (q : Queue K V) : Fits q ↔ V2.Recent.Fits (q.items.map view) := by
  simp [Fits, V2.Recent.Fits, weightView]

theorem publish {d : core.cmp.Eq K} (law : Agrees d)
    (q : Queue K V) (key : K) (rev : Std.U64) (v : V) (size : Std.Usize) (bound : Fits q) :
    ∃ next, recent.insert d q key rev v size = ok (v,next) ∧ Fits next ∧
      next.items ⊆ q.items ++ [⟨key,rev,v,size⟩] ∧
      next.items.map view = V2.Recent.insert (q.items.map view) ⟨key,rev.val,v,size.val⟩ := by
  let fresh : Entry K V := ⟨key,rev,v,size⟩
  by_cases small : size.val ≤ 8388608
  · let xs := q.items.filter (fun e => decide (e.key ≠ key))
    have smaller : xs.Sublist q.items := List.filter_sublist
    have h := sub (p := ⟨xs,q.splitAt⟩) bound smaller
    have space : UScalar.inBounds .Usize (weight xs) := by
      have : weight xs ≤ 8388608 := h.2
      scalar_tac
    let y := UScalar.ofNatCore _ space
    have vy : y.val = weight xs := UScalar.ofNatCore_val_eq space
    have charge : UScalar.inBounds .Usize (size.val + y.val) := by
      have : weight xs ≤ 8388608 := h.2
      scalar_tac
    have amount : size + y = ok (UScalar.ofNatCore _ charge) := checkedMk charge
    obtain ⟨ys,kept,subset,viewed⟩ := evict xs q.splitAt size.val (UScalar.ofNatCore _ charge)
      h.1 small (by rw [UScalar.ofNatCore_val_eq, vy])
    have projected : xs.map view =
        (q.items.map view).filter (fun e => decide (e.key ≠ key)) := by
      rw [List.filter_map]
      rfl
    have post : (ys ++ [fresh]).map view =
        V2.Recent.insert (q.items.map view) ⟨key,rev.val,v,size.val⟩ := by
      simp [V2.Recent.insert, Nat.not_lt.mpr small, viewed, projected, fresh, view]
    refine ⟨⟨ys ++ [fresh],q.splitAt⟩, ?_, (valid _).mpr ?_,
      (subset.trans smaller).append_right _ |>.subset, post⟩
    · have costEq := total d xs 0#usize (by scalar_tac)
      simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, checkedMk space] at costEq
      simp [iterator, cost, xs, y] at costEq amount kept
      simp [recent.insert, recent.alloc.sync.Arc.new, maxBytes, small,
        recent.alloc.collections.vec_deque.VecDeque.retain, retained law, VecDeque.iter,
        core.iter.traits.iterator.Iterator.map.default, recent.core.iter.traits.iterator.Iterator.sum.default,
        Usize.Insts.CoreIterTraitsAccumSumUsize.sum, costEq, amount, kept,
        recent.alloc.sync.Arc.Insts.CoreCloneClone.clone, VecDeque.push_back, fresh]
    · rw [post]; exact V2.Recent.bounded ((valid q).mp bound) _
  · exact ⟨q, by simp [recent.insert, recent.alloc.sync.Arc.new, maxBytes, small], bound,
      List.subset_append_left _ _, by simp [V2.Recent.insert, Nat.lt_of_not_ge small]⟩

theorem Example.stale (id : String) :
    ∃ start saved skipped hit removed last,
      Recent.new String strEq = ok start ∧
      recent.insert strEq start id 1#u64 "old" 3#usize = ok ("old", saved) ∧
      recent.insert strEq saved id 2#u64 "new" 8388609#usize = ok ("new", skipped) ∧
      recent.get strEq skipped id 1#u64 = ok (some "old", hit) ∧
      recent.get strEq hit id 2#u64 = ok (none, removed) ∧
      recent.get strEq removed id 1#u64 = ok (none, last) ∧ last.items = [] := by
  obtain ⟨start, empty⟩ := initial String strEq
  obtain ⟨saved, save, small, _, written⟩ := publish strings _ id 1#u64 "old" 3#usize empty
  obtain ⟨skipped, skip, fits, _, bypass⟩ := publish strings _ id 2#u64 "new" 8388609#usize small
  obtain ⟨seen, hit, found, subset, first, _⟩ := query strings _ id 1#u64 fits
  obtain ⟨stale, removed, reject, sublist, second, _⟩ := query strings hit id 2#u64 (sub fits subset)
  obtain ⟨miss, last, gone, _, third, _⟩ := query strings removed id 1#u64 (sub (sub fits subset) sublist)
  rw [bypass, written] at first
  simp [V2.Recent.insert, V2.Recent.suffix, V2.Recent.get] at first
  rw [← first.2] at second
  simp [V2.Recent.get] at second
  simp [V2.Recent.get, second.2] at third
  rw [← first.1] at found
  rw [← second.1] at reject
  rw [← third.1] at gone
  exact ⟨_, _, _, _, _, _, start, save, skip, found, reject, gone, third.2⟩

end RecentProof
