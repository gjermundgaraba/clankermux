import ProgramProof
import V2.Removal

open Aeneas Aeneas.Std Result statuscheck statuscheck.proto.message ProgramProof
open alloc.collections.btree.map core.iter core.iter.traits.iterator core.iter.adapters core.ops.function

namespace RemovalProof

inductive Runs {I T : Type} (it : Iterator I T) : I → List T → Prop
  | stop {s t} (done : it.next s = ok (none, t)) : Runs it s []
  | step {s t n ns} (got : it.next s = ok (some n, t)) (rest : Runs it t ns) :
    Runs it s (n :: ns)

variable {I T P : Type} {it : Iterator I T} {s : I} {xs : List T}

private theorem sameNext {t : I} (eq : it.next s = it.next t) (h : Runs it t xs) : Runs it s xs := by
  cases h with
  | stop done => exact .stop (eq.trans done)
  | step got rest => exact .step (eq.trans got) rest

private theorem filtered (run : Runs it s xs) (fn : FnMut P T Bool) (c : P)
    (keep : T → Bool) (good : ∀ i, fn.call_mut c i = ok (keep i, c)) :
    Runs (filter.Filter.Insts.CoreIterTraitsIteratorIterator it fn) (s, c) (xs.filter keep) := by
  induction run with
  | @stop a b done =>
    simp only [List.filter_nil]
    refine Runs.stop (t := (b, c)) ?_
    change filter.Filter.Insts.CoreIterTraitsIteratorIterator.next _ _ _ = _
    rw [filter.Filter.Insts.CoreIterTraitsIteratorIterator.next.eq_1]
    simp [done]
  | @step a b n ns got _ ih =>
    have step : filter.Filter.Insts.CoreIterTraitsIteratorIterator.next it fn (a, c) =
        if keep n then ok (some n, (b, c)) else
          filter.Filter.Insts.CoreIterTraitsIteratorIterator.next it fn (b, c) := by
      rw [filter.Filter.Insts.CoreIterTraitsIteratorIterator.next.eq_1]
      simp [got, good]
    cases h : keep n
    · simp [h] at step ⊢
      exact sameNext step ih
    · simp [h] at step ⊢
      exact Runs.step step ih

private theorem mapped (run : Runs it s xs) (fn : FnMut P T String) (c : P)
    (f : T → String) (good : ∀ i, fn.call_mut c i = ok (f i, c)) :
    Runs (map.Map.Insts.CoreIterTraitsIteratorIterator it fn) ⟨s, c⟩ (xs.map f) := by
  induction run with
  | @stop a b done =>
    refine Runs.stop (t := ⟨b, c⟩) ?_
    simp [map.Map.Insts.CoreIterTraitsIteratorIterator.next, done]
  | @step a b n ns got _ ih =>
    rw [List.map_cons]
    refine Runs.step ?_ ih
    simp [map.Map.Insts.CoreIterTraitsIteratorIterator.next, got, good]

private theorem allItems (run : Runs it s xs) (acc : List T) :
    alloc.vec.FromIteratorVec.iterToList it s acc = ok (acc.reverse ++ xs) := by
  induction run generalizing acc with
  | stop done => rw [alloc.vec.FromIteratorVec.iterToList.eq_1]; simp [done]
  | step got _ ih => rw [alloc.vec.FromIteratorVec.iterToList.eq_1]; simp [got, ih]

private theorem collect (run : Runs it s xs) (fits : xs.length ≤ Std.Usize.max) :
    Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec T) s =
      ok (alloc.vec.Vec.from xs fits) := by
  simp [Iterator.collect.default, alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, allItems run, fits]

abbrev Value := StatusRecord × Std.U64

private theorem values (xs : List Value) :
    Runs (Values.Insts.CoreIterTraitsIteratorIteratorSharedAV String Value) xs xs := by
  induction xs with
  | nil => exact .stop (t := []) rfl
  | cons x xs ih => exact .step rfl ih

private theorem keys (xs : List String) :
    Runs (Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK String Value) xs xs := by
  induction xs with
  | nil => exact .stop (t := []) rfl
  | cons x xs ih => exact .step rfl ih

private theorem entries (xs : Rows) :
    Runs (Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV String Value) xs xs := by
  induction xs with
  | nil => exact .stop (t := []) rfl
  | cons x xs ih => exact .step rfl ih

def Unique (xs : Rows) := (xs.map Prod.fst).Nodup

def without (xs : Rows) (ids : List String) := xs.filter fun c => !ids.contains c.1

private theorem remove (xs : Rows) (id : String) (unique : Unique xs) :
    ∃ prev, BTreeMap.remove alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket String) alloc.string.String.Insts.CoreCmpOrd
      alloc.string.String.Insts.CoreCmpOrd xs id = ok (prev, without xs [id]) := by
  induction xs with
  | nil => exact ⟨none, rfl⟩
  | cons c xs ih =>
    obtain ⟨k, v⟩ := c
    simp only [Unique, List.map_cons, List.nodup_cons] at unique
    by_cases eq : k = id
    · subst k
      have keep : without xs [id] = xs := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp
        exact fun h => unique.1 (List.mem_map.mpr ⟨x, hx, h⟩)
      simp [BTreeMap.remove, core.borrow.Borrow.Blanket.borrow,
        alloc.string.String.Insts.CoreCmpOrd.cmp, without] at keep ⊢
      symm; simp; exact keep
    · obtain ⟨prev, next⟩ := ih unique.2
      simp [BTreeMap.remove, core.borrow.Borrow.Blanket.borrow,
        alloc.string.String.Insts.CoreCmpOrd.cmp, eq, next, without]

private theorem uniqueWithout {xs : Rows} (h : Unique xs) (ids : List String) :
    Unique (without xs ids) :=
  List.Nodup.sublist (List.filter_sublist.map Prod.fst) h

private theorem markedWithout (xs : Rows) (ids : List String) (marked : Marked xs) :
    Marked (without xs ids) :=
  fun c hc => marked c (List.mem_of_mem_filter hc)

private theorem twice (xs : Rows) (id : String) (ids : List String) :
    without (without xs [id]) ids = without xs (id :: ids) := by
  simp [without, List.filter_filter, Bool.not_or, Bool.and_comm]

private theorem loops (s : Records) (unique : Unique s.by_id) (ids : Slice String) (i : Nat) :
    let rest := without s.by_id (ids.val.drop i)
    Records.drop_transient_loop ⟨ids, i⟩ s.by_id = ok rest ∧
      Records.clear_loop ⟨ids, i⟩ s = ok {s with by_id := rest} := by
  unfold Records.drop_transient_loop Records.clear_loop
  rw [loop.eq_1, loop.eq_1 (body := fun p : core.slice.iter.Iter String × Records =>
      Records.clear_loop.body p.1 p.2)]
  by_cases lt : i < ids.val.length
  · have found : core.slice.iter.IteratorSliceIter.next (⟨ids, i⟩ : core.slice.iter.Iter String) =
        ok (some ids.val[i], ⟨ids, i + 1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show i < ids.len from lt)]
      rfl
    obtain ⟨prev, del⟩ := remove s.by_id ids.val[i] unique
    have ih := loops {s with by_id := without s.by_id [ids.val[i]]}
      (uniqueWithout unique _) ids (i+1)
    simp only [twice] at ih
    simp [Records.clear_loop.body, Records.drop_transient_loop.body, found, del]
    rw [List.drop_eq_getElem_cons lt]
    exact ih
  · simp [Records.clear_loop.body, Records.drop_transient_loop.body, core.slice.iter.IteratorSliceIter.next,
      lt, List.drop_eq_nil_of_le (Nat.le_of_not_gt lt), without]
termination_by ids.val.length - i

private theorem discarded (s : Records) (keys : Keyed s.by_id)
    (unique : Unique s.by_id) (p : V2.Reported → Bool) :
    let t := table s
    let ids := ((t.rows.filter p).map (·.record.id))
    let out := {s with by_id := without s.by_id ids}
    table out = (V2.Program.discard t p).2 ∧ Keyed out.by_id ∧ Unique out.by_id ∧
      (Marked s.by_id → Marked out.by_id) := by
  intro t ids out
  refine ⟨?_, fun c hc => keys c (List.mem_of_mem_filter hc), uniqueWithout unique _, markedWithout _ _⟩
  simp only [out, ids, t, V2.Program.discard, table, without, List.filter_map]
  congr 1
  apply congrArg (List.map row)
  apply List.filter_congr
  intro c hc
  simp only [Function.comp_apply]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, List.map_map, List.mem_map]
  constructor
  · rintro ⟨x, selected, eq⟩
    obtain ⟨hx, hit⟩ := List.mem_filter.mp selected
    have eq' : x.1 = c.1 := (keys x hx).trans eq
    have same := (List.inj_on_of_nodup_map unique) hx hc eq'
    exact same ▸ hit
  · intro hit
    exact ⟨c, List.mem_filter.mpr ⟨hc, hit⟩, (keys c hc).symm⟩


private theorem test (root id : String) :
    Records.beneath.closure.Insts.CoreOpsFunctionFnTupleShared1StringBool.call root id =
      ok (V2.Program.beneath root id) := by
  have slash : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "/") = ok "/" :=
    stringCopy "/" _
  simp [Records.beneath.closure.Insts.CoreOpsFunctionFnTupleShared1StringBool.call,
    alloc.string.String.is_empty, alloc.string.String.Insts.CoreCmpPartialEqString.eq,
    starts, slash, V2.Program.beneath]
  split_ifs <;> simp_all

theorem beneath (s : Records) (report : ghostty_vt.ProgramStatus)
    (keyed : Keyed s.by_id) (room : s.by_id.length ≤ Std.Usize.max) :
    ∃ ids, Records.beneath s report = ok ids ∧ ids.val = (V2.Program.clear (table s) report.id).1 := by
  have run := filtered (keys (s.by_id.map Prod.fst))
    Records.beneath.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3Shared0StringBool report.id
    (V2.Program.beneath report.id) (fun id => by
      simp [Records.beneath.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3Shared0StringBool.call_mut, test])
  have clone := mapped run Records.beneath.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0StringString ()
    id (fun x => by
      simp [Records.beneath.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0StringString.call_mut,
        alloc.string.String.Insts.CoreCloneClone.clone])

  have gather := collect clone (by
    rw [List.length_map]
    exact (List.length_filter_le ..).trans (by simpa using room))
  unfold Records.beneath
  simp [BTreeMap.keys, Iterator.filter.default, Iterator.map.default, gather]
  have eq : s.by_id.map Prod.fst = s.by_id.map (fun x => x.2.1.id) := List.map_congr_left keyed
  rw [eq]
  simp [V2.Program.clear, V2.Program.discard, table, List.filter_map, Function.comp_def, row, record]

theorem clear (s : Records) (report : ghostty_vt.ProgramStatus) (keyed : Keyed s.by_id)
    (unique : Unique s.by_id) (room : s.by_id.length ≤ Std.Usize.max) :
    ∃ ids t, Records.clear s report = ok (ids, t) ∧
      (ids.val, table t) = V2.Program.clear (table s) report.id ∧
      Keyed t.by_id ∧ Unique t.by_id ∧ (Marked s.by_id → Marked t.by_id) := by
  obtain ⟨ids, picked, eq⟩ := beneath s report keyed room
  have del := (loops s unique ids.deref 0).2
  simp [alloc.vec.Vec.deref] at del
  have after := discarded s keyed unique (fun r => V2.Program.beneath report.id r.record.id)
  refine ⟨ids, {s with by_id := without s.by_id ids.val}, ?_, ?_⟩
  · simp [Records.clear, picked, SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      alloc.vec.Vec.deref, del]
  · rw [eq]; exact ⟨Prod.ext rfl after.1, after.2⟩

theorem dropTransient (s : Records) (keyed : Keyed s.by_id)
    (unique : Unique s.by_id) (room : s.by_id.length ≤ Std.Usize.max) :
    ∃ ids t, Records.drop_transient s = ok (ids, t) ∧
      (ids.val, table t) = V2.Program.dropTransient (table s) ∧
      Keyed t.by_id ∧ Unique t.by_id ∧ (Marked s.by_id → Marked t.by_id) := by
  have run := filtered (values (s.by_id.map Prod.snd))
    Records.drop_transient.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0PairStatusRecordU64Bool ()
    (fun x => V2.Program.transient (state x.1.state))
    (by rintro ⟨r, _⟩; simp [Records.drop_transient.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0PairStatusRecordU64Bool.call_mut, ProgramProof.discarded, record])
  have clone := mapped run
    Records.drop_transient.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64String ()
    (fun x => x.1.id) (by
      rintro ⟨r, _⟩
      simp [Records.drop_transient.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairStatusRecordU64String.call_mut,
        alloc.string.String.Insts.CoreCloneClone.clone])
  have gather := collect clone (by
    rw [List.length_map]
    exact (List.length_filter_le ..).trans (by simpa using room))
  generalize hv : alloc.vec.Vec.from _ _ = ids at gather
  have del := (loops s unique ids.deref 0).1
  have after := discarded s keyed unique (fun r => V2.Program.transient r.record.state)
  have eq : ids.val = (V2.Program.dropTransient (table s)).1 := by
    rw [← hv]
    simp [V2.Program.dropTransient, V2.Program.discard, table, List.filter_map, Function.comp_def, row, record]
  refine ⟨ids, {s with by_id := without s.by_id ids.val}, ?_, ?_⟩
  · simp [alloc.vec.Vec.deref] at del
    simp [Records.drop_transient, BTreeMap.values, Iterator.filter.default, Iterator.map.default,
      gather, SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, alloc.vec.Vec.deref, del]
  · rw [eq]; exact ⟨Prod.ext rfl after.1, after.2⟩


open V2.Program (older oldest)

private theorem foldOlder (x y : V2.Reported) (rest : List V2.Reported) :
    rest.foldl older (older x y) = older x (rest.foldl older y) := by
  induction rest generalizing y with
  | nil => rfl
  | cons z rest ih =>
    have assoc : older (older x y) z = older x (older y z) := by
      unfold older
      split_ifs <;> first | rfl | omega
    simp only [List.foldl_cons, assoc, ih]

private def pick (x : Cell) : Rows → Cell
  | [] => x
  | y :: rest =>
    let best := pick y rest
    if best.2.2.val < x.2.2.val then best else x

private theorem oldestPick (x : Cell) (xs : Rows) :
    row (pick x xs) = (xs.map row).foldl older (row x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons, List.foldl_cons, foldOlder, ← ih]
    simp only [pick, older, row]
    by_cases h : (pick y ys).2.2.val < x.2.2.val <;> simp [h]

private def dated (x : Cell) := (x, x.2.2)

private theorem dates (xs : Rows) :
    WithKey.decorate
      Records.evict.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairShared0StringShared1PairStatusRecordU64U64
      xs () = ok (xs.map dated) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, r, tick⟩ := x
    simp [WithKey.decorate, ih, dated,
      Records.evict.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairShared0StringShared1PairStatusRecordU64U64.call_mut]

private theorem minimum (x : Cell) (xs : Rows) :
    WithKey.least core.cmp.OrdU64 ((x :: xs).map dated) = ok (some (dated (pick x xs))) := by
  induction xs generalizing x with
  | nil => simp [WithKey.least, pick]
  | cons y ys ih =>
    rw [List.map_cons, WithKey.least, ih]
    simp [core.cmp.impls.OrdU64.cmp, liftFun2, dated, pick, Nat.compare_eq_gt]
    split <;> simp_all

private theorem minByTick (x : Cell) (xs : Rows) :
    Iterator.min_by_key.default
      (Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV String Value)
      core.cmp.OrdU64
      Records.evict.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairShared0StringShared1PairStatusRecordU64U64
      (x :: xs) () = ok (some (pick x xs)) := by
  unfold Iterator.min_by_key.default
  rw [allItems (entries _), bind_ok]
  simp only [List.reverse_nil, List.nil_append, dates, bind_ok, minimum]
  rfl

private theorem selected (x : Cell) (xs : Rows) : pick x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [pick]
  | cons y ys ih =>
    rw [pick]
    simp only [List.mem_cons]
    split
    · exact Or.inr (List.mem_cons.mp (ih y))
    · exact Or.inl rfl

private theorem size (xs : Rows) (room : xs.length ≤ Std.Usize.max) :
    ∃ n, BTreeMap.len alloc.alloc.Global.Insts.CoreAllocAllocatorClone xs = ok n ∧ n.val = xs.length := by
  have fits : UScalar.inBounds .Usize xs.length := by scalar_tac
  refine ⟨UScalar.ofNatCore xs.length fits, ?_, rfl⟩
  rw [BTreeMap.len, UScalar.tryMk, UScalar.tryMkOpt,
    dite_eq_left ((UScalar.check_bounds_eq_inBounds ..).mpr fits)]
  rfl

theorem eviction (s : Records) (new : Bool) (max : Std.Usize)
    (keyed : Keyed s.by_id) (unique : Unique s.by_id) (room : s.by_id.length ≤ Std.Usize.max) :
    ∃ victim t, Records.evict s new max = ok (victim, t) ∧
      (victim, table t) = V2.Program.evict (table s) new max.val ∧
      Keyed t.by_id ∧ Unique t.by_id ∧ (Marked s.by_id → Marked t.by_id) := by
  obtain ⟨n, len, hn⟩ := size s.by_id room
  cases new
  · exact ⟨none, s, by simp [Records.evict], rfl, keyed, unique, id⟩
  by_cases over : max.val < s.by_id.length
  · obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil
      (show s.by_id ≠ [] by intro empty; simp [empty] at over)
    let victim := pick x xs
    have same : victim.1 = victim.2.1.id := keyed victim (hx.symm ▸ selected x xs)
    obtain ⟨old, removed⟩ := remove s.by_id victim.1 unique
    let next := {s with by_id := without s.by_id [victim.1]}
    refine ⟨some victim.1, next, ?_, ?_,
      fun c hc => keyed c (List.mem_of_mem_filter hc), uniqueWithout unique _, markedWithout _ _⟩
    · have minimal := minByTick x xs
      rw [← hx] at minimal
      have copied :
          core.option.Option.map
            Records.evict.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairShared0StringShared1PairStatusRecordU64String
            (some victim) () = ok (some victim.1) := by
        obtain ⟨k, r⟩ := victim
        simp [core.option.Option.map, alloc.string.String.Insts.CoreCloneClone.clone,
          Records.evict.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairShared0StringShared1PairStatusRecordU64String.call_once]
      simp [Records.evict, len, hn, over, BTreeMap.iter, minimal, -core.option.Option.map_some]
      rw [copied]
      simp [core.option.Option.expect, removed, next]
    · have spec : oldest (table s).rows = some (row victim) := by
        simp [table, hx, oldest, victim, oldestPick]
      have gt : max.val < (table s).rows.length := by simpa [table] using over
      simp [V2.Program.evict, gt, spec]
      refine ⟨same, ?_⟩
      simp only [next, table, without, List.filter_map]
      congr 1
      apply congrArg (List.map row)
      apply List.filter_congr
      intro c hc
      simp [row, record, keyed c hc, same]
      apply Bool.eq_iff_iff.mpr; simp
  · refine ⟨none, s, ?_, ?_, keyed, unique, id⟩
    · simp [Records.evict, len, hn, over]
    · simp [V2.Program.evict, table, over]

namespace Example

private def child : StatusRecord :=
  ⟨"tool/task", .Done, none, none, none, none, none, "2026-01-01T00:00:01Z", some false⟩

private def sibling : StatusRecord :=
  ⟨"tools", .Working, none, none, none, none, none, "2026-01-01T00:00:02Z", none⟩

private def parent : StatusRecord :=
  ⟨"tool", .Blocked, none, none, none, none, none, "2026-01-01T00:00:03Z", none⟩

private def report : ghostty_vt.ProgramStatus := ⟨.Clear, .None, none, "tool", "", "", ""⟩

theorem removals :
    ∃ a b c ids u transient v w,
      Records.insert ⟨[], 0#u64⟩ child = ok a ∧ Records.insert a sibling = ok b ∧
      Records.insert b parent = ok c ∧
      Records.clear c report = ok (ids, u) ∧ ids.val = ["tool", "tool/task"] ∧
      Records.drop_transient c = ok (transient, v) ∧ transient.val = ["tool", "tools"] ∧
      Records.evict c true 2#usize = ok (some "tool/task", w) := by
  obtain ⟨a, one, ka, ma, ha⟩ := ProgramProof.insert ⟨[], 0#u64⟩
    (by simp [Keyed]) (by simp [Marked]) child rfl (by scalar_tac)
  have ta : a.tick.val = 1 := congrArg V2.Program.Table.tick ha
  obtain ⟨b, two, kb, mb, hb⟩ := ProgramProof.insert a ka ma sibling rfl (by scalar_tac)
  rw [ha] at hb
  have tb : b.tick.val = 2 := congrArg V2.Program.Table.tick hb
  obtain ⟨c, three, kc, _, hc⟩ := ProgramProof.insert b kb mb parent rfl (by scalar_tac)
  rw [hb] at hc
  have keys : c.by_id.map Prod.fst = (table c).rows.map (·.record.id) := by
    simp only [table, List.map_map]
    exact List.map_congr_left kc
  rw [hc] at keys
  have concrete : c.by_id.map Prod.fst = ["tool", "tool/task", "tools"] := by
    rw [keys]; decide +kernel
  have unique : Unique c.by_id := by unfold Unique; rw [concrete]; decide
  have room : c.by_id.length ≤ Std.Usize.max := by
    have len := congrArg List.length concrete
    simp at len; scalar_tac
  obtain ⟨ids, u, cleared, eq, _⟩ := clear c report kc unique room
  obtain ⟨other, v, dropped, eq', _⟩ := dropTransient c kc unique room
  obtain ⟨old, w, evicted, eq'', _⟩ := eviction c true 2#usize kc unique room
  rw [hc] at eq eq' eq''
  have removed : old = some "tool/task" := by
    rw [show old = _ from congrArg Prod.fst eq'']; decide +kernel
  rw [removed] at evicted
  refine ⟨a, b, c, ids, u, other, v, w, one, two, three, cleared, ?_, dropped, ?_, evicted⟩
  · rw [show ids.val = _ from congrArg Prod.fst eq]; decide +kernel
  · rw [show other.val = _ from congrArg Prod.fst eq']; decide +kernel

end Example
end RemovalProof
