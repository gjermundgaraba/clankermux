import ProgramProof
import V2.Attention
import V2.Clock

open Aeneas Aeneas.Std Result statuscheck proto.message ProgramProof V2.Program
namespace AttentionProof

private theorem slashSpec (cs : List Char) :
    cs.reverse.dropWhile (· != '/') =
      match parent cs with
      | none => []
      | some p => '/' :: p.reverse := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.reverse_cons, List.dropWhile_append, ih, parent]
    cases eq : parent cs with
    | none => by_cases h : c = '/' <;> simp [h]
    | some p => simp

theorem slashParent (cs : List Char) :
    slash (String.ofList cs) = ok ((parent cs).map String.ofList) := by
  simp only [slash, String.toList_ofList, slashSpec]
  cases parent cs <;> simp [List.tail?]

open alloc.collections.btree.map

private theorem get (cells : Rows) (keys : Keyed cells) (key : String) :
    BTreeMap.get alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket String) alloc.string.String.Insts.CoreCmpOrd
      alloc.string.String.Insts.CoreCmpOrd cells key =
      ok ((cells.find? (fun x => x.2.1.id == key)).map Prod.snd) := by
  induction cells with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨id, r, tick⟩
    simp only [Keyed, List.forall_mem_cons] at keys
    obtain ⟨rfl, keys⟩ := keys
    rw [BTreeMap.get]
    by_cases h : r.id = key <;>
      simp [core.borrow.Borrow.Blanket.borrow, alloc.string.String.Insts.CoreCmpOrd.cmp,
        ih keys, h]

open Records.app.closure.Insts

private theorem appOf (s : Records) (keys : Keyed s.by_id) (key : String) :
    CoreOpsFunctionFnTupleShared1StringOptionString.call s key =
      ok (lookupApp (table s).rows key) := by
  simp [CoreOpsFunctionFnTupleShared1StringOptionString.call, get _ keys, lookupApp, table,
    List.find?_map, Function.comp_def, row, record]
  cases s.by_id.find? (fun c => c.2.1.id == key) with
  | none => rfl
  | some c =>
    rcases c with ⟨k, r, n⟩
    simp [core.option.Option.and_then,
      Records.app.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared1PairStatusRecordU64OptionString.call_once,
      core.option.Option.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone]
    simp only [row, record]; cases r.app <;> rfl

private theorem inheritApp (s : Records) (keys : Keyed s.by_id) (cs : List Char) (id : String) :
    Records.app_loop (String.ofList cs) id s =
      ok ((ancestors cs ++ if id.isEmpty then [] else [""]).findSome? (lookupApp (table s).rows)) := by
  unfold Records.app_loop
  rw [loop.eq_1, ancestors]
  cases eq : parent cs with
  | none =>
    cases test : id.isEmpty <;> simp [Records.app_loop.body, slashParent, eq, alloc.string.String.is_empty,
      test, core.bool.Bool.then, core.option.OptionOption.flatten, alloc.string.String.new, appOf s keys,
      Records.app.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionString.call_once]
  | some p =>
    have recur := inheritApp s keys p id
    unfold Records.app_loop at recur
    simp only [Records.app_loop.body, slashParent, eq, Option.map, bind_ok, appOf s keys,
      List.cons_append, List.findSome?_cons]
    cases lookupApp (table s).rows (String.ofList p) <;>
      simp [Records.app_loop.body, appOf s keys] at recur ⊢
    exact recur
termination_by cs.length
decreasing_by
  obtain ⟨_, _, split⟩ := segment eq
  rw [split, List.length_append]; simp

theorem app (s : Records) (key : Keyed s.by_id) (r : StatusRecord) :
    s.app r = ok (V2.Program.app (table s).rows (record r)) := by
  have lookup := inheritApp s key r.id.toList r.id
  rw [String.ofList_toList] at lookup
  cases h : r.app <;> simp [Records.app, V2.Program.app, record, core.option.Option.is_some, h,
    alloc.string.String.Insts.CoreCloneClone.clone, core.option.Option.Insts.CoreCloneClone.clone, lookup]

open core.iter.traits.iterator alloc.vec.FromIteratorVec

private theorem walk {A T I : Type} (it : Iterator I T) (repr : List A → I) (value : A → Option T)
    (empty : ∃ rest, it.next (repr []) = ok (none, rest))
    (step : ∀ x xs, it.next (repr (x :: xs)) =
      match value x with
      | some v => ok (some v, repr xs)
      | none => it.next (repr xs))
    (xs : List A) (acc : List T) :
    iterToList it (repr xs) acc = ok (acc.reverse ++ xs.filterMap value) := by
  induction xs generalizing acc with
  | nil =>
    obtain ⟨_, last⟩ := empty
    rw [iterToList]
    simp [last]
  | cons x xs ih =>
    rw [iterToList, step]
    cases val : value x with
    | some v => simp [ih, val]
    | none =>
      have prev := ih acc
      rw [iterToList] at prev
      simpa [val] using prev

abbrev Pair := StatusRecord × Std.U64

def project (p : Pair) : V2.Reported := ⟨record p.1, p.2.val⟩

def mapped (s : Records) (p : Pair) : Option StatusRecord :=
  if 0 < p.2.val then some {p.1 with app := V2.Program.app (table s).rows (record p.1)} else none

noncomputable abbrev values := Values.Insts.CoreIterTraitsIteratorIteratorSharedAV String Pair

noncomputable abbrev always := Records.resolved.closure.Insts.CoreOpsFunctionFnTupleShared0StatusRecordBool

open Records.resolved_since.closure.Insts Records.resolved_since.closure_1.Insts
open core.iter.adapters.map.Map.Insts

noncomputable abbrev since := core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
  values (CoreOpsFunctionFnMutTupleShared1Shared0PairStatusRecordU64Bool always)

noncomputable abbrev mapper := CoreIterTraitsIteratorIterator since
  (CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64StatusRecord always)

noncomputable def cursor (s : Records) (xs : List Pair) :
    core.iter.adapters.map.Map
      (core.iter.adapters.filter.Filter (Values String Pair) (Records.resolved_since.closure Unit))
      (Records.resolved_since.closure_1 Unit) := ⟨(xs, 0#u64, ()), s⟩

theorem observed (s : Records) (key : Keyed s.by_id) (xs : List Pair) :
    iterToList mapper (cursor s xs) [] = ok (xs.filterMap (mapped s)) := by
  apply walk mapper (cursor s) (mapped s)
  · refine ⟨cursor s [], ?_⟩
    simp [cursor, CoreIterTraitsIteratorIterator.next]
    rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next]
    simp [values, Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next]
  · rintro ⟨r, n⟩ tail
    simp [cursor, CoreIterTraitsIteratorIterator.next]
    rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next]
    by_cases h : 0 < n.val <;>
      simp [values, Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next,
        CoreOpsFunctionFnMutTupleShared1Shared0PairStatusRecordU64Bool.call_mut,
        CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64StatusRecord.call_mut,
        always, Records.resolved.closure.Insts.CoreOpsFunctionFnTupleShared0StatusRecordBool.call,
        app s key, ProgramProof.clone, mapped, h] <;>
      simp [Records.resolved_since.closure, Records.resolved.closure, Records.resolved_since.closure_1]

private theorem projected (s : Records) (xs : Rows) :
    ((xs.map Prod.snd).filterMap (mapped s)).map record =
      ((xs.map row).filter (·.tick > 0)).map (fun x => resolve (table s).rows x.record) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k, r, n⟩
    by_cases h : 0 < n.val <;>
      simp [mapped, resolve, record, row, h] at ih ⊢ <;> exact ih

theorem resolved (s : Records) (key : Keyed s.by_id) (room : s.by_id.length ≤ Std.Usize.max) :
    ∃ v, s.resolved = ok v ∧ v.val.map record = V2.Program.resolved (table s).rows := by
  let items := (s.by_id.map Prod.snd).filterMap (mapped s)
  have bound : items.length ≤ Std.Usize.max :=
    Nat.le_trans (List.length_filterMap_le ..) (by simpa using room)
  refine ⟨.from items bound, ?_, by simpa [items, V2.Program.resolved, table] using projected s s.by_id⟩
  have viewed := observed s key (s.by_id.map Prod.snd)
  unfold mapper cursor always since values at viewed
  simp [Records.resolved, Records.resolved_since, BTreeMap.values, Iterator.map.default, Iterator.filter.default,
    Iterator.collect.default, alloc.vec.FromIteratorVec.from_iter, viewed, items] at *
  split
  · rfl
  · exfalso; rename_i no; exact no (Nat.le_trans (List.length_filterMap_le ..) room)

open Records.all.closure.Insts Records.all.closure_1.Insts Records.all.closure_2.Insts

noncomputable abbrev pairs := CoreIterTraitsIteratorIterator values
  CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64PairStatusRecordU64

noncomputable abbrev unpack := CoreIterTraitsIteratorIterator (IteratorVecIntoIter Pair)
  CoreOpsFunctionFnMutTuplePairStatusRecordU64StatusRecord

private theorem gather (xs : List Pair) :
    iterToList pairs ⟨xs, ()⟩ [] = ok xs := by
  simpa only [List.reverse_nil, List.nil_append, List.filterMap_some] using
    walk pairs (fun ys => ⟨ys, ()⟩) some ⟨⟨[], ()⟩, by simp [
      CoreIterTraitsIteratorIterator.next, Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next]⟩
      (fun x ys => by simp [CoreIterTraitsIteratorIterator.next,
        Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next,
        CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64PairStatusRecordU64.call_mut, BuiltinClone])
      xs []

private theorem unpackAll (xs : List Pair) (cap : xs.length ≤ Std.Usize.max) (acc : List StatusRecord) :
    iterToList unpack ⟨.from xs cap, ()⟩ acc = ok (acc.reverse ++ xs.map Prod.fst) := by
  induction xs generalizing acc with
  | nil =>
    rw [iterToList]
    have empty : unpack.next ⟨.from [] cap, ()⟩ = ok (none, ⟨.from [] cap, ()⟩) := by
      have n : alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.from ([] : List Pair) cap) =
          ok (none, (alloc.vec.Vec.from [] cap : alloc.vec.into_iter.IntoIter Pair)) := rfl
      simp [CoreIterTraitsIteratorIterator.next, n, alloc.vec.into_iter.IntoIter]
    rw [empty]
    simp
  | cons p ps ih =>
    rcases p with ⟨r, n⟩
    have step := ih (by simp at cap; omega) (r :: acc)
    rw [iterToList]
    have tail : ps.length ≤ Std.Usize.max := by simp at cap; omega
    have more : unpack.next ⟨.from ((r,n) :: ps) cap, ()⟩ =
        ok (some r, ⟨.from ps tail, ()⟩) := by
      simp [CoreIterTraitsIteratorIterator.next, nextInput _ _ cap tail,
        CoreOpsFunctionFnMutTuplePairStatusRecordU64StatusRecord.call_mut, ProgramProof.clone, alloc.vec.into_iter.IntoIter]
    rw [more]
    simpa using step

private theorem withTick (xs : List Pair) :
    WithKey.decorate CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64U64 xs () =
      ok (xs.map (fun p => (p, p.2))) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨r, n⟩
    rw [WithKey.decorate]
    simp [CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64U64.call_mut, ih]

def earlier (a b : Pair) := decide (a.2.val ≤ b.2.val)

private theorem sortTick (xs : List Pair) (cap : xs.length ≤ Std.Usize.max) :
    alloc.slice.Slice.sort_by_key CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64U64
      core.cmp.OrdU64 (Slice.from xs cap) () =
      ok (Slice.from (xs.mergeSort earlier) (by simpa using cap)) := by
  open Classical in
    let test := fun (x y : Pair × Std.U64) => decide (core.cmp.OrdU64.cmp x.2 y.2 ≠ ok .gt)
    have sorted : ((xs.map (fun p => (p, p.2))).mergeSort test).map Prod.fst = xs.mergeSort earlier := by
      have eq (x) (hx : x ∈ xs.map (fun p => (p, p.2)))
          (y) (hy : y ∈ xs.map (fun p => (p, p.2))) : test x y = earlier x.1 y.1 := by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
        apply Bool.eq_iff_iff.mpr
        simp only [test, earlier, decide_eq_true_eq]
        change ok (compare u.2.val v.2.val) ≠ ok .gt ↔ _
        simp [Nat.compare_eq_gt]
      rw [List.map_mergeSort eq]
      simp [Function.comp_def]
    have good : ∀ x y, ∃ c, core.cmp.OrdU64.cmp x y = ok c := fun _ _ => ⟨_, rfl⟩
    simp only [alloc.slice.Slice.sort_by_key, good, Slice.val, Slice.from,
      Data.ListN.ListN.from_to_inverse, withTick, bind_ok]
    rw [sorted]
    simp [cap]

theorem inspectComplete (s : Records) (key : Keyed s.by_id)
    (room : s.by_id.length ≤ Std.Usize.max) (clock : V2.Program.Clock (table s)) :
    ∃ v, s.resolved = ok v ∧ v.val.map (·.id) = s.by_id.map Prod.fst := by
  obtain ⟨v, call, observed⟩ := resolved s key room
  have seen := congrArg (List.map V2.StatusRecord.id) observed
  rw [clock.complete] at seen
  refine ⟨v, call, ?_⟩
  simp only [List.map_map, table] at seen
  rw [show v.val.map (·.id) = _ from seen]
  exact List.map_congr_left (fun c mem => (key c mem).symm)

theorem all (s : Records) (room : s.by_id.length ≤ Std.Usize.max) :
    ∃ v, s.all = ok v ∧ v.val.map record = V2.Program.all (table s).rows := by
  let xs := s.by_id.map Prod.snd
  have cap : xs.length ≤ Std.Usize.max := by simpa [xs]
  have len : (xs.mergeSort earlier).length ≤ Std.Usize.max := by simpa using cap
  refine ⟨.from ((xs.mergeSort earlier).map Prod.fst) (by simpa using cap), ?_, ?_⟩
  · have gathered := gather xs
    have sorted := sortTick xs cap
    have done := unpackAll _ len []
    unfold pairs values at gathered
    unfold unpack at done
    unfold xs at *
    simp only [Records.all, BTreeMap.values, bind_ok, Iterator.map.default,
      Iterator.collect.default, alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter, gathered,
      dite_eq_left cap, alloc.vec.Vec.deref_mut, lift, alloc.vec.Vec.from,
      alloc.vec.IntoIteratorVec.into_iter]
    change (do
      let result ← alloc.slice.Slice.sort_by_key CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64U64
        core.cmp.OrdU64 (Slice.from xs cap) ()
      let ii ← ok (⟨result⟩ : alloc.vec.into_iter.IntoIter Pair)
      let list ← iterToList unpack ⟨ii, ()⟩ []
      if h : list.length ≤ Std.Usize.max then ok (alloc.vec.Vec.from list h) else fail .panic) = _
    unfold xs unpack
    simp only [sorted, bind_tc_eq, bind_ok]
    unfold alloc.vec.Vec.from at done
    simp only [done, bind_ok]
    simp [room, alloc.vec.Vec.from]
  · have eq : (xs.mergeSort earlier).map project = (xs.map project).mergeSort reportOrder :=
      List.map_mergeSort (fun _ _ _ _ => rfl)
    have key : xs.map project = (table s).rows := by simp [xs, project, table, row, Function.comp_def]
    rw [key] at eq
    simp [V2.Program.all, ← eq, project, Function.comp_def]

theorem priority (r : StatusRecord) :
    ∃ u, statuscheck.urgency r = ok u ∧ u.map UScalar.val = V2.Program.urgency (record r) := by
  cases r with
  | mk id state kind app title msg progress updated seen =>
    cases state <;> rcases seen with _ | (_|_) <;>
      simp [statuscheck.urgency, V2.Program.urgency, record, ProgramProof.state,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqBool.eq]

abbrev Key := Std.U8 × Std.Usize × core.cmp.Reverse Std.U64
abbrev Item := StatusRecord × Key

def score (k : Key) : Rank := ⟨k.1.val, k.2.1.val, k.2.2.val⟩
def ranked (x : Item) : Ranked := (record x.1, score x.2)

noncomputable abbrev order :=
  TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU8 core.cmp.OrdUsize
    (core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU64)

theorem lex (x y : Key) :
    ∃ c, order.cmp x y = ok c ∧ (c ≠ .gt ↔ Prefers (score x) (score y)) := by
  simp only [TupleVUT.Insts.CoreCmpOrd.cmp, core.cmp.Reverse.Insts.CoreCmpOrd.cmp,
    core.cmp.impls.OrdU8.cmp, core.cmp.impls.OrdUsize.cmp, core.cmp.impls.OrdU64.cmp, liftFun2, bind_ok]
  unfold Prefers score
  simp only [ne_eq, bne_iff_ne, compare_eq_iff_eq]
  split <;> try split
  all_goals
    refine ⟨_, rfl, ?_⟩
    simp [Nat.compare_eq_gt]
    omega

open Records.attention.closure_1.Insts Records.attention.closure_2.Insts

noncomputable abbrev extractor :=
  CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64OptionPairStatusRecordTupleU8UsizeReverseU64

noncomputable abbrev chooseKey :=
  CoreOpsFunctionFnMutTupleShared0PairStatusRecordTupleU8UsizeReverseU64TupleU8UsizeReverseU64

noncomputable abbrev choices :=
  core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator values extractor

private theorem checkedMk {ty n} (fits : UScalar.inBounds ty n) :
    UScalar.tryMk ty n = ok (UScalar.ofNatCore n fits) := by
  rw [UScalar.tryMk, UScalar.tryMkOpt, dite_eq_left ((UScalar.check_bounds_eq_inBounds ..).mpr fits)]
  rfl

private theorem checkedAdd {ty} (x y : UScalar ty) :
    x + y = UScalar.tryMk ty (x.val + y.val) := rfl

private theorem depthSpec (id : String) (fits : depth id ≤ Std.Usize.max) :
    ∃ k, Records.attention.closure.Insts.CoreOpsFunctionFnTupleShared0StringUsize.call () id =
        ok k ∧ k.val = depth id := by
  unfold depth at *
  by_cases test : id.isEmpty
  · exact ⟨0#usize, by simp [Records.attention.closure.Insts.CoreOpsFunctionFnTupleShared0StringUsize.call,
      alloc.string.String.is_empty, test], by simp [test]⟩
  · simp [test] at fits ⊢
    simp [Records.attention.closure.Insts.CoreOpsFunctionFnTupleShared0StringUsize.call,
      alloc.string.String.is_empty, test, slashes]
    rw [checkedMk (by scalar_tac)]
    simp only [bind_ok, checkedAdd, UScalar.ofNatCore_val_eq]
    rw [checkedMk (by scalar_tac)]
    exact ⟨_, rfl, rfl⟩

theorem scoreOf (p : Pair) (fits : depth p.1.id ≤ Std.Usize.max) :
    ∃ key, extractor.call_mut () p = ok (key, ()) ∧ key.map ranked = rank (project p) := by
  obtain ⟨r, t⟩ := p
  obtain ⟨k, call, same⟩ := depthSpec r.id fits
  obtain ⟨u, urgentCall, model⟩ := priority r
  cases u with
  | none =>
    refine ⟨none, ?_, ?_⟩
    · simp [CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64OptionPairStatusRecordTupleU8UsizeReverseU64.call_mut,
        urgentCall, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    · simp [rank, project, ← model]
  | some u =>
    refine ⟨some (r, u, k, t), ?_, ?_⟩
    · simp [CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64OptionPairStatusRecordTupleU8UsizeReverseU64.call_mut,
        urgentCall, core.option.Option.Insts.CoreOpsTry_traitTry.branch, call, ProgramProof.clone]
    · simp [rank, project, ← model, ranked, score, same]; rfl

private theorem chosen (xs : List Pair) (fits : ∀ p ∈ xs, depth p.1.id ≤ Std.Usize.max)
    (acc : List Item) :
    ∃ ys, iterToList choices (xs, ()) acc = ok ys ∧
      ys.map ranked = acc.reverse.map ranked ++ (xs.map project).filterMap rank := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨acc.reverse, ?_, by simp⟩
    rw [iterToList]
    simp only [choices, core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator]
    rw [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next]
    simp [Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next]
  | cons x xs ih =>
    obtain ⟨o, call, same⟩ := scoreOf x (fits x (by simp))
    change CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64OptionPairStatusRecordTupleU8UsizeReverseU64.call_mut () x = _ at call
    specialize ih (fun p m => fits p (by simp [m]))
    rw [iterToList]
    simp only [choices, core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator]
    rw [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next]
    cases e : o with
    | none =>
      obtain ⟨out, run, seen⟩ := ih acc
      refine ⟨out, ?_, ?_⟩
      · rw [iterToList] at run
        simpa [Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next, call, e] using run
      · simp [seen, ← same, e]
    | some item =>
      obtain ⟨out, run, seen⟩ := ih (item :: acc)
      refine ⟨out, ?_, ?_⟩
      · simp [Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next, call, e]
        exact run
      · simp [seen, ← same, e]

private theorem decorated (xs : List Item) :
    WithKey.decorate chooseKey xs () = ok (xs.map (fun x => (x, x.2))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r, k⟩
    rw [WithKey.decorate]
    simp [CoreOpsFunctionFnMutTupleShared0PairStatusRecordTupleU8UsizeReverseU64TupleU8UsizeReverseU64.call_mut, ih]

private theorem least (xs : List Item) :
    ∃ winner : Option Item, WithKey.least order (xs.map (fun x => (x, x.2))) =
      ok (winner.map fun x : Item => (x, x.2)) ∧ winner.map ranked = best (xs.map ranked) := by
  induction xs with
  | nil => exact ⟨none, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨o, call, same⟩ := ih
    rw [List.map_cons, WithKey.least, call, bind_ok, List.map_cons, best, ← same]
    cases o with
    | none => exact ⟨some x, rfl, rfl⟩
    | some y =>
      obtain ⟨cmp, okCmp, test⟩ := lex x.2 y.2
      change TupleVUT.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 core.cmp.OrdUsize
        (core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU64) x.2 y.2 = _ at okCmp
      by_cases h : cmp = .gt
      · refine ⟨some y, by simp [okCmp, h], ?_⟩
        simp [ranked, ← test, h]
      · refine ⟨some x, by simp [okCmp, h], ?_⟩
        simp [ranked, ← test, h]


private theorem select (xs : List Pair) (fits : ∀ p ∈ xs, depth p.1.id ≤ Std.Usize.max) :
    ∃ out, Iterator.min_by_key.default choices order chooseKey (xs, ()) () = ok out ∧
      out.map ranked = best ((xs.map project).filterMap rank) := by
  obtain ⟨candidates, collect, view⟩ := chosen xs fits []
  obtain ⟨winner, picked, same⟩ := least candidates
  refine ⟨winner, ?_, ?_⟩
  · simp only [Iterator.min_by_key.default, collect, decorated, picked, bind_ok]
    cases winner <;> rfl
  · simpa only [view, List.reverse_nil, List.map_nil, List.nil_append] using same

def projectedAttention (a : Attention) : V2.Attention :=
  ⟨state a.state, a.kind, a.app, a.msg, a.record⟩

theorem attention (s : Records) (key : Keyed s.by_id)
    (fits : ∀ c ∈ s.by_id, depth c.2.1.id ≤ Std.Usize.max) :
    ∃ out, s.attention = ok out ∧ out.map projectedAttention = V2.Program.attention (table s).rows := by
  have room : ∀ p ∈ s.by_id.map Prod.snd, depth p.1.id ≤ Std.Usize.max := by
    intro p hp
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp hp
    exact fits c mem
  obtain ⟨out, call, same⟩ := select _ room
  have view : (s.by_id.map Prod.snd).map project = (table s).rows := by
    simp [project, table, row, Function.comp_def]
  rw [view] at same
  unfold choices values extractor order chooseKey at call
  have copy (x : Option String) :
      core.option.Option.Insts.CoreCloneClone.clone alloc.string.String.Insts.CoreCloneClone x = ok x := by
    cases x <;> simp [core.option.Option.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone]
  cases eq : out with
  | none =>
    refine ⟨none, ?_, ?_⟩
    · simp [Records.attention, BTreeMap.values, Iterator.filter_map.default, call, eq,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    · simp [V2.Program.attention, ← same, eq]
  | some x =>
    rcases x with ⟨r,k⟩
    refine ⟨some ⟨r.state, r.kind, V2.Program.app (table s).rows (record r), r.msg, r.id⟩, ?_, ?_⟩
    · simp [Records.attention, BTreeMap.values, Iterator.filter_map.default, call, eq,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch, copy, app s key,
        alloc.string.String.Insts.CoreCloneClone.clone]
    · simp [V2.Program.attention, ← same, eq]; rfl


namespace Example

def item (id : String) (app : Option String) (error : Bool) : StatusRecord :=
  ⟨id, if error then .Error else .Idle, none, app, none, none, none, "t",
    if error then some false else none⟩

def saved : alloc.vec.Vec StatusRecord :=
  .from [item "z" none true, item "" (some "root") false, item "a" (some "dir") false,
    item "b" none true, item "a/x" none true] (by simp; scalar_tac)

private def initial := (restored (saved.val.map record)).rows

set_option maxHeartbeats 1200000 in
theorem views :
    ∃ loaded display raw urgent marked after dismissed,
      Records.load saved = ok loaded ∧
      Records.resolved loaded.records = ok display ∧
      display.val.map (fun r => (r.id, r.app)) = [("", some "root"), ("a", some "dir"),
        ("a/x", some "dir"), ("b", some "root"), ("z", some "root")] ∧
      Records.all loaded.records = ok raw ∧
      raw.val.map (fun r => (r.id, r.app)) = [("z", none), ("", some "root"), ("a", some "dir"),
        ("b", none), ("a/x", none)] ∧
      Records.attention loaded.records = ok urgent ∧
      urgent.map projectedAttention = some ⟨.error, none, some "root", none, "b"⟩ ∧
      Records.ack loaded.records none = ok (marked, after) ∧
      Records.attention after = ok dismissed ∧ dismissed = none := by
  have wf : ∀ r ∈ saved.val, hasMark (record r) := by
    simp only [saved, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from, Slice.val,
      Data.ListN.ListN.from_to_inverse, List.forall_mem_cons, List.not_mem_nil]
    simp [hasMark, item, record, state, ackable]
  have bound : saved.val.length ≤ Std.U64.max := by simp [saved]; scalar_tac
  obtain ⟨loaded, ran, keys, marks, _, eq⟩ := ProgramProof.load saved wf bound
  have rows : (table loaded.records).rows = initial := congrArg Table.rows eq
  have n := congrArg List.length rows
  have nrows : loaded.records.by_id.length = 5 := by
    simpa only [table, List.length_map] using (n.trans (by decide +kernel : initial.length = 5))
  have room : loaded.records.by_id.length ≤ Std.Usize.max := by rw [nrows]; scalar_tac
  have small : ∀ r ∈ initial, depth r.record.id ≤ Std.Usize.max := by
    intro r m
    have sizes : ∀ x ∈ initial, depth x.record.id ≤ 2 := by decide +kernel
    have := sizes r m
    scalar_tac
  have fit : ∀ c ∈ loaded.records.by_id, depth c.2.1.id ≤ Std.Usize.max := by
    intro c m
    exact small (row c) (by rw [← rows]; exact List.mem_map.mpr ⟨c,m,rfl⟩)
  obtain ⟨display, seen, visible⟩ := resolved loaded.records keys room
  obtain ⟨raw, savedOrder, original⟩ := all loaded.records room
  obtain ⟨urgent, called, focus⟩ := attention loaded.records keys fit
  obtain ⟨marked, after, accepted, _, key, _, _, updated⟩ :=
    acknowledge loaded.records keys marks none room
  rw [rows] at visible original focus updated
  have fit' : ∀ c ∈ after.by_id, depth c.2.1.id ≤ Std.Usize.max := by
    intro c m
    have present : row c ∈ (table after).rows := List.mem_map.mpr ⟨c,m,rfl⟩
    rw [updated] at present
    obtain ⟨x, old, same⟩ := List.mem_map.mp present
    have value := congrArg (fun q => q.record.id) same
    have ok := small x old
    simp only [update] at value
    split at value <;> rw [← show _ = c.2.1.id from value] <;> exact ok
  obtain ⟨dismissed, checked, gone⟩ := attention after key fit'
  rw [updated] at gone
  refine ⟨loaded, display, raw, urgent, marked, after, dismissed,
    ran, seen, ?_, savedOrder, ?_, called, ?_, accepted, checked, ?_⟩
  · have mapped := congrArg (List.map (fun r => (r.id, r.app))) visible
    rw [List.map_map] at mapped
    exact mapped.trans (by decide +kernel)
  · have mapped := congrArg (List.map (fun r => (r.id, r.app))) original
    rw [List.map_map] at mapped
    refine mapped.trans ?_
    let x (id : String) (app : Option String) (e : Bool) (n : Nat) : V2.Reported := ⟨record (item id app e), n⟩
    let left := [x "" (some "root") false 2, x "a" (some "dir") false 3, x "a/x" none true 5]
    let right := [x "b" none true 4, x "z" none true 1]
    have split : initial = left ++ right := by unfold left right x; decide +kernel
    have sorted : left.Pairwise (fun a b => reportOrder a b) := by unfold left x; decide +kernel
    unfold V2.Program.all
    rw [split, List.mergeSort_append _ _ (by decide +kernel) (by decide +kernel),
      List.mergeSort_of_pairwise sorted]
    unfold left right x
    simp [reportOrder, record, item]
  · exact focus.trans (by decide +kernel)
  · exact Option.map_eq_none_iff.mp (gone.trans (by decide +kernel))

end Example
end AttentionProof
