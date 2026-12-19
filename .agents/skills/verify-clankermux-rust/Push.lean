import Filter
open Aeneas Aeneas.Std Result entry entry.plain
namespace Wait

structure Writer (p : Plain) (xs : List Nat) (atByte : Std.U64) : Prop extends Mapped p xs atByte where
  next : p.next_kept.map UScalar.val = xs.getLast?.map Nat.succ

def emits (f : vt.Feed) (b : Std.U8) : Bool :=
  match f with
  | .Text => waitKeep b
  | _ => false

def runLength (v : vt.Vt) (tail : List Std.U8) :=
  match v with
  | .Ground => (tail.takeWhile waitKeep).length
  | _ => 0

def newRuns (p : Plain) (start : Std.U64) :=
  if p.next_kept = some start then p.runs.val else p.runs.val ++ [(alloc.vec.Vec.len p.bytes, start)]

def appended (p q : Plain) (start finish : Std.U64) (bytes : List Std.U8) : Prop :=
  q.bytes.val = p.bytes.val ++ bytes ∧ q.runs.val = newRuns p start ∧
    q.next_kept = some finish

def advance (p q : Plain) (start finish : Std.U64) (b : Std.U8) (tail : List Std.U8) (n : Nat) :=
  let (f, v) := vtStep p.vt b
  q.vt = v ∧ q.searched = p.searched ∧ finish.val = start.val + n ∧
  if emits f b then
    n = 1 + runLength v tail ∧ appended p q start finish ((b :: tail).take n)
  else
    n = 1 ∧ q.bytes = p.bytes ∧ q.runs = p.runs ∧ q.next_kept = p.next_kept

def filtered (v : vt.Vt) (start : Nat) (xs : List Std.U8) : vt.Vt × List Std.U8 × List Nat :=
  match xs with
  | [] => (v, [], [])
  | b :: tail =>
    let step := vtStep v b
    let r := filtered step.2 (start + 1) tail
    if emits step.1 b then (r.1, b :: r.2.1, start :: r.2.2) else r

theorem filteredNil (v : vt.Vt) (start : Nat) : filtered v start [] = (v, [], []) := by
  rw [filtered]

theorem filteredAppend (v : vt.Vt) (start : Nat) (xs ys : List Std.U8) :
    let a := filtered v start xs
    let r := filtered a.1 (start + xs.length) ys
    filtered v start (xs ++ ys) = (r.1, a.2.1 ++ r.2.1, a.2.2 ++ r.2.2) := by
  induction xs generalizing v start with
  | nil => simp [filteredNil]
  | cons b tail ih =>
    simp only [List.cons_append, List.length_cons, filtered, ih, Nat.add_assoc, Nat.add_comm 1]
    split <;> rfl

private theorem filteredRun (v : vt.Vt) (start : Nat) (xs : List Std.U8) :
    let n := runLength v xs
    let r := filtered v (start + n) (xs.drop n)
    filtered v start xs = (r.1, xs.take n ++ r.2.1, List.range' start n ++ r.2.2) := by
  cases v <;> simp [runLength]
  induction xs generalizing start with
  | nil => simp
  | cons b tail ih =>
    by_cases keep : waitKeep b
    · have notEsc : b.val ≠ 0x1b := by simp [waitKeep] at keep; omega
      simp [filtered, vtStep, notEsc, emits, keep, ih, List.range'_succ, Nat.add_assoc, Nat.add_comm 1]
    · simp [keep]

theorem filteredAdvance {p q start finish b tail n} (h : advance p q start finish b tail n) :
    let r := filtered q.vt finish.val ((b :: tail).drop n)
    let kept := if emits (vtStep p.vt b).1 b then (b :: tail).take n else []
    let positions := if emits (vtStep p.vt b).1 b then List.range' start.val n else []
    filtered p.vt start.val (b :: tail) = (r.1, kept ++ r.2.1, positions ++ r.2.2) := by
  rcases feed : vtStep p.vt b with ⟨f, v⟩
  simp only [advance, feed] at h
  obtain ⟨state, _, offset, step⟩ := h
  simp only [state, offset, filtered, feed]
  split at step
  · rename_i keep
    rw [ite_eq_left keep, filteredRun _ _ tail]
    simp [keep, step.1, Nat.add_comm 1, List.range'_succ, Nat.add_assoc]
  · rename_i skip
    simp [skip, step.1]

private theorem newRunsCover {p xs start} (w : Writer p xs start) (n i : Nat)
    (h : i < (xs ++ List.range' start.val n).length) :
    Covers (newRuns p start) i (xs ++ List.range' start.val n)[i] := by
  have size : (alloc.vec.Vec.len p.bytes).val = xs.length := w.size
  unfold newRuns
  by_cases old : i < xs.length
  · rw [List.getElem_append_left old]
    split
    · exact w.covers i old
    obtain ⟨left, r, right, runs, here, later, pos⟩ := w.covers i old
    refine ⟨left, r, right ++ [(alloc.vec.Vec.len p.bytes, start)], by simp [runs],
      here, ?_, pos⟩
    rw [List.forall_mem_append]
    exact ⟨later, by simp [size, old]⟩
  rw [List.getElem_append_right (by omega), List.getElem_range', one_mul]
  split
  · rename_i contiguous
    have last := w.next
    rw [contiguous] at last
    have hasBytes : xs ≠ [] := by intro empty; simp [empty] at last
    rw [List.getLast?_eq_getLast_of_ne_nil hasBytes, List.getLast_eq_getElem] at last
    simp only [Option.map_some, Option.some.injEq] at last
    have positive := List.length_pos_of_ne_nil hasBytes
    obtain ⟨left, r, right, runs, here, later, pos⟩ := w.covers (xs.length - 1) (by omega)
    refine ⟨left, r, right, runs, by omega, ?_, by omega⟩
    intro x hx
    have lt := w.starts x (by rw [runs]; simp [hx])
    have gt := later x hx
    omega
  · exact ⟨p.runs.val, (alloc.vec.Vec.len p.bytes, start), [], by simp [size, Nat.le_of_not_gt old]⟩

theorem extendWriter {p q xs start finish bytes} (w : Writer p xs start)
    (save : appended p q start finish bytes) (nonempty : bytes ≠ [])
    (endVal : finish.val = start.val + bytes.length) :
    Writer q (xs ++ List.range' start.val bytes.length) finish := by
  obtain ⟨stored, runs, next⟩ := save
  have positive := List.length_pos_of_ne_nil nonempty
  have size : (alloc.vec.Vec.len p.bytes).val = xs.length := w.size
  refine ⟨⟨by simp [stored, w.size], ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.forall_mem_append, endVal]
    exact ⟨fun x hx => lt_of_lt_of_le (w.bounded x hx) (Nat.le_add_right _ _),
      fun _ h => (List.mem_range'_1.mp h).2⟩
  · exact List.pairwise_append.mpr ⟨w.increasing, List.pairwise_lt_range',
      fun x hx _ hy => lt_of_lt_of_le (w.bounded x hx) (List.mem_range'_1.mp hy).1⟩
  · rw [runs, newRuns]
    split
    · exact w.sorted
    · simpa [List.pairwise_append, w.sorted, size] using w.starts
  · rw [runs, newRuns, List.length_append, List.length_range']
    have old : ∀ r ∈ p.runs.val, r.1.val < xs.length + bytes.length :=
      fun r h => lt_of_lt_of_le (w.starts r h) (Nat.le_add_right _ _)
    split
    · exact old
    · exact List.forall_mem_append.mpr ⟨old, by simp [size, positive]⟩
  · rw [runs]
    exact newRunsCover w bytes.length
  · simp [next, List.getLast?_range', positive.ne']
    omega

theorem skipWriter {p q xs start finish} (w : Writer p xs start)
    (bytes : q.bytes = p.bytes) (runs : q.runs = p.runs) (next : q.next_kept = p.next_kept)
    (le : start.val ≤ finish.val) : Writer q xs finish :=
  ⟨⟨bytes ▸ w.size, fun x hx => lt_of_lt_of_le (w.bounded x hx) le, w.increasing,
    runs ▸ w.sorted, runs ▸ w.starts, runs ▸ w.covers⟩, next ▸ w.next⟩

private theorem runEnd (s : Slice Std.U8) (k : Std.Usize) (v : vt.Vt)
    (valid : k.val ≤ s.val.length) :
    ∃ (ground : Bool) (j : Std.Usize),
      vt.Vt.Insts.CoreCmpPartialEqVt.eq v .Ground = ok ground ∧
      (if ground then do
        let t ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := k }
        let n ← vt.prefix_len Plain.push.closure.Insts.CoreOpsFunctionFnTupleU8Bool t ()
        k + n
      else ok k) = ok j ∧
      j.val = k.val + runLength v (s.val.drop k.val) ∧ j.val ≤ s.val.length := by
  cases v
  case Ground =>
    obtain ⟨t, slice, data⟩ : ∃ t,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := k } s = ok t ∧
        t.val = s.val.drop k.val := by
      simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index, valid]
    obtain ⟨n, run, count⟩ := prefixLength Plain.push.closure.Insts.CoreOpsFunctionFnTupleU8Bool
      t () waitKeep waitPredicate
    rw [data] at count
    have le : k.val + n.val ≤ s.val.length := by
      have bound := (List.takeWhile_prefix (l := s.val.drop k.val) waitKeep).length_le
      rw [List.length_drop] at bound
      omega
    obtain ⟨j, add, value⟩ := checkedSum k n (by scalar_tac) rfl
    exact ⟨true, j, by simp [vt.Vt.Insts.CoreCmpPartialEqVt.eq], by simp [slice, run, add],
      by rw [value, count]; rfl, value.le.trans le⟩
  all_goals
    exact ⟨false, k, by simp [vt.Vt.Insts.CoreCmpPartialEqVt.eq, vt.Vt.read_discriminant],
      rfl, rfl, valid⟩

private theorem appendBytes (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (i j : Std.Usize)
    (lo : i.val ≤ j.val) (hi : j.val ≤ s.val.length)
    (room : v.val.length + (s.val.drop i.val).length ≤ Std.Usize.max) :
    ∃ t w, core.slice.index.SliceIndexRangeUsizeSlice.index { start := i, «end» := j } s = ok t ∧
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v t = ok w ∧
      w.val = v.val ++ (s.val.drop i.val).take (j.val - i.val) := by
  obtain ⟨t, slice, data⟩ : ∃ t,
      core.slice.index.SliceIndexRangeUsizeSlice.index { start := i, «end» := j } s = ok t ∧
      t.val = s.val.slice i.val j.val := by
    simp [core.slice.index.SliceIndexRangeUsizeSlice.index, lo, hi]
  have fits : v.length + t.length ≤ Std.Usize.max := by
    change v.val.length + t.val.length ≤ Std.Usize.max
    rw [data, List.slice, List.length_take]
    omega
  have clone := List.clone_spec (l := t.val) (clone := core.clone.CloneU8.clone) (fun _ _ => rfl)
  cases cloned : List.clone core.clone.CloneU8.clone t.val <;> simp [cloned] at clone
  simp only [slice, ok.injEq]
  simp [alloc.vec.Vec.extend_from_slice, fits, cloned, clone.1]
  rw [data, List.slice]

private theorem runChanged (o : Option Std.U64) (start : Std.U64) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64) o (some start) =
      ok (decide (o ≠ some start)) := by
  cases o <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  exact ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩

private theorem pushRun (p : Plain) (start : Std.U64) (room : p.runs.val.length < Std.Usize.max) :
    ∃ runs, (if p.next_kept ≠ some start then
        p.runs.push (alloc.vec.Vec.len p.bytes, start)
      else ok p.runs) = ok runs ∧ runs.val = newRuns p start := by
  by_cases h : p.next_kept = some start
  · exact ⟨p.runs, by simp [h], by simp [newRuns, h]⟩
  · have spec := alloc.vec.Vec.push_spec p.runs (alloc.vec.Vec.len p.bytes, start) room
    cases pushed : p.runs.push (alloc.vec.Vec.len p.bytes, start) <;>
      simp [pushed, h, newRuns] at spec ⊢
    exact spec

private theorem branch {α : Type} (f : vt.Feed) (b : Std.U8) (skip keep : Result α) :
    (do
      let different ← core.cmp.PartialEq.ne.trait_default vt.Feed.Insts.CoreCmpPartialEqFeed f .Text
      if different then skip
      else
        let yes ← Plain.push.closure.Insts.CoreOpsFunctionFnTupleU8Bool.call () b
        if yes then keep else skip) =
    (if emits f b then keep else skip) := by
  cases f <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    vt.Feed.Insts.CoreCmpPartialEqFeed.eq, vt.Feed.read_discriminant, waitPredicate, emits]
  split <;> simp_all

theorem pushTurn {p : Plain} {offset start : Std.U64} {s : Slice Std.U8} {i : Std.Usize} {b tail}
    (input : s.val.drop i.val = b :: tail) (pos : start.val = offset.val + i.val)
    (total : offset.val + s.val.length ≤ Std.U64.max)
    (space : p.bytes.val.length + (b :: tail).length ≤ Std.Usize.max)
    (room : p.runs.val.length < Std.Usize.max) :
    ∃ (q : Plain) (j : Std.Usize) (finish : Std.U64),
      Plain.push_loop.body offset s i p.vt p.bytes p.runs p.next_kept =
        ok (.cont (j, q.vt, q.bytes, q.runs, q.next_kept)) ∧
      i.val < j.val ∧ j.val ≤ s.val.length ∧ advance p q start finish b tail (j.val - i.val) := by
  have valid : i.val < s.val.length := by
    have len := congrArg List.length input
    rw [List.length_drop, List.length_cons] at len
    omega
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s i =
      ok (some b) := by
    change ok s.val[i.val]? = _
    rw [← List.head?_drop, input]
    rfl
  obtain ⟨k, inc, next⟩ := checkedSum i 1#usize (by scalar_tac) rfl
  simp at next
  have rest : s.val.drop k.val = tail := by
    rw [next, ← List.drop_drop, input]
    rfl
  rcases step : vtStep p.vt b with ⟨f, v⟩
  simp only [Plain.push_loop.body, get, bind_ok, inc, vtFeed, step, branch, advance]
  by_cases keep : emits f b
  · obtain ⟨ground, j, test, index, size, bound⟩ := runEnd s k v (by omega)
    rw [rest] at size
    obtain ⟨first, lookup, value⟩ := checkedSum offset (UScalar.cast .U64 i)
      start.hBounds (by rw [castVal, pos])
    have same : first = start := UScalar.eq_of_val_eq value
    subst first
    obtain ⟨finish, add, result⟩ := checkedSum offset (UScalar.cast .U64 j)
      (by rw [castVal]; scalar_tac) rfl
    rw [castVal] at result
    obtain ⟨runs, run, items⟩ := pushRun p start room
    obtain ⟨t, bytes, slice, extend, copied⟩ :=
      appendBytes p.bytes s i j (by omega) bound (by rwa [input])
    refine ⟨{ p with vt := v, bytes, runs, next_kept := some finish }, j, finish,
      ?_, by omega, bound, rfl, rfl, by omega, ?_⟩
    · simp only [uncurry_apply_pair, keep, ↓reduceIte, test, bind_ok, index, lift, lookup,
        runChanged, decide_eq_true_eq, run, Slice.index_SliceIndexRangeUsizeSliceInst,
        slice, extend, add]
    · rw [ite_eq_left keep]
      rw [input] at copied
      exact ⟨by omega, copied, items, rfl⟩
  · obtain ⟨finish, _, result⟩ := checkedSum start 1#u64 (by scalar_tac) rfl
    simp at result
    refine ⟨{ p with vt := v }, k, finish, by simp [keep], by omega, by omega,
      rfl, rfl, by omega, ?_⟩
    rw [ite_eq_right keep]
    exact ⟨by omega, rfl, rfl, rfl⟩

private theorem countRuns (rs : List Run) (lo hi : Nat)
    (order : rs.Pairwise (fun a b => a.1.val < b.1.val))
    (bounds : ∀ r ∈ rs, lo ≤ r.1.val ∧ r.1.val < hi) : rs.length ≤ hi - lo := by
  induction rs generalizing lo with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨earlier, sorted⟩ := List.pairwise_cons.mp order
    simp only [List.forall_mem_cons] at bounds
    have h := ih (r.1.val + 1) sorted (fun a ha => ⟨earlier a ha, (bounds.2 a ha).2⟩)
    simp; omega

def Output (p q : Plain) (xs : List Nat) (start finish : Std.U64) (bytes : List Std.U8) :=
  let r := filtered p.vt start.val bytes
  q.vt = r.1 ∧ q.bytes.val = p.bytes.val ++ r.2.1 ∧ q.searched = p.searched ∧
    Writer q (xs ++ r.2.2) finish

private theorem stepWriter {p q xs start finish b tail n} (w : Writer p xs start)
    (h : advance p q start finish b tail n) (pos : 0 < n) (le : n ≤ tail.length + 1) :
    let kept := if emits (vtStep p.vt b).1 b then (b :: tail).take n else []
    let places := if emits (vtStep p.vt b).1 b then List.range' start.val n else []
    q.bytes.val = p.bytes.val ++ kept ∧ q.searched = p.searched ∧
    finish.val = start.val + n ∧ kept.length ≤ n ∧ Writer q (xs ++ places) finish := by
  unfold advance at h
  cases step : vtStep p.vt b with
  | mk f v =>
    rw [step] at h
    obtain ⟨_, search, endVal, update⟩ := h
    have len : ((b :: tail).take n).length = n := by simp [le]
    by_cases keep : emits f b
    · simp only [keep, ↓reduceIte] at update ⊢
      have writer := extendWriter w update.2
        (by intro e; rw [e] at len; simp at len; omega) (by rw [len, endVal])
      rw [len] at writer
      exact ⟨update.2.1, search, endVal, len.le, writer⟩
    · simp only [keep, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_nil] at update ⊢
      exact ⟨by rw [update.2.1], search, endVal, Nat.zero_le _,
        skipWriter w update.2.1 update.2.2.1 update.2.2.2 (by omega)⟩

private theorem remaining {p xs start} (w : Writer p xs start)
    (offset : Std.U64) (s : Slice Std.U8) (i : Std.Usize) (bound : i.val ≤ s.val.length)
    (atPos : start.val = offset.val + i.val)
    (space : p.bytes.val.length + (s.val.drop i.val).length ≤ Std.Usize.max)
    (last : Std.U64) (total : last.val = offset.val + s.val.length) :
    ∃ q : Plain, Plain.push_loop i p.vt p.bytes p.runs p.next_kept offset s =
      ok (q.vt, q.bytes, q.runs, q.next_kept) ∧ Output p q xs start last (s.val.drop i.val) := by
  rw [Plain.push_loop, loop.eq_1]
  cases input : s.val.drop i.val with
  | nil =>
    have done : i.val = s.val.length := by
      have h := congrArg List.length input
      simp only [List.length_drop, List.length_nil] at h
      omega
    have eq : last = start := UScalar.eq_of_val_eq (by omega)
    refine ⟨p, ?_, by simp [Output, filteredNil, eq, w]⟩
    simp [Plain.push_loop.body, core.slice.Slice.get, done]
  | cons b tail =>
    have size := congrArg List.length input
    rw [List.length_drop, List.length_cons] at size
    rw [input] at space
    have room : p.runs.val.length < Std.Usize.max := by
      have count := countRuns _ 0 xs.length w.sorted (fun r hr => ⟨Nat.zero_le _, w.starts r hr⟩)
      rw [w.size, List.length_cons] at space
      omega
    obtain ⟨q,j,finish,turn,progress,valid,h⟩ := pushTurn (p := p) (s := s) (i := i) (offset := offset)
      input atPos (by rw [← total]; scalar_tac) space room
    obtain ⟨saved, search, endVal, count, writer⟩ := stepWriter w h (by omega) (by omega)
    have free : q.bytes.val.length + (s.val.drop j.val).length ≤ Std.Usize.max := by
      rw [saved, List.length_append, List.length_drop]
      rw [List.length_cons] at space
      omega
    obtain ⟨z, run, out⟩ := remaining writer offset s j valid (by omega) free last total
    refine ⟨z, ?_, ?_⟩
    · simp only [turn, bind_ok]
      exact run
    · have rest : (b :: tail).drop (j.val - i.val) = s.val.drop j.val := by
        rw [← input, List.drop_drop, Nat.add_sub_of_le progress.le]
      simp only [Output, filteredAdvance h, rest] at out ⊢
      obtain ⟨v, bytes, searched, mapped⟩ := out
      refine ⟨v, ?_, searched.trans search, ?_⟩
      · rw [bytes, saved, List.append_assoc]
      · rw [← List.append_assoc]
        exact mapped
termination_by s.val.length - i.val
decreasing_by omega

theorem pushText {p xs start} (w : Writer p xs start) (s : Slice Std.U8)
    (space : p.bytes.val.length + s.val.length ≤ Std.Usize.max)
    (last : Std.U64) (total : last.val = start.val + s.val.length) :
    ∃ q, Plain.push p start s = ok q ∧ Output p q xs start last s.val := by
  obtain ⟨q, run, out⟩ := remaining w start s 0#usize (by simp)
    (by simp) (by simpa using space) last total
  have search := out.2.2.1
  refine ⟨q, ?_, by simpa using out⟩
  simp [Plain.push, alloc.vec.Vec.reserve, space, run, ← search]

theorem emptyWriter (start : Std.U64) :
    ∃ p, Plain.Insts.CoreDefaultDefault.default = ok p ∧ p.vt = .Ground ∧
      p.searched.val = 0 ∧ Writer p [] start := by
  let p : Plain := ⟨.Ground, alloc.vec.Vec.new _, alloc.vec.Vec.new _, none, 0#usize⟩
  refine ⟨p, ?_, rfl, rfl, ?_⟩
  · simp [Plain.Insts.CoreDefaultDefault.default, vt.Vt.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default,
      core.default.DefaultUsize.default, p]
    exact UScalar.eq_of_val_eq (by simp [UScalar.val])
  constructor
  · constructor <;> simp [p, alloc.vec.Vec.new]
  · rfl

theorem combinePush {p q r xs start mid finish first second}
    (a : Output p q xs start mid first)
    (b : Output q r (xs ++ (filtered p.vt start.val first).2.2) mid finish second)
    (atEnd : mid.val = start.val + first.length) :
    Output p r xs start finish (first ++ second) := by
  obtain ⟨state, bytes, search, _⟩ := a
  simp only [Output, filteredAppend, ← atEnd, ← state, ← List.append_assoc] at b ⊢
  exact ⟨b.1, by rw [b.2.1, bytes], b.2.2.1.trans search, b.2.2.2⟩

namespace Example

private def before := Slice.from [97#u8, 27#u8, 91#u8] (by scalar_tac)
private def rest := Slice.from [51#u8, 49#u8, 109#u8, 98#u8, 13#u8] (by scalar_tac)

theorem splitColor :
    ∃ p q r start finish, Plain.Insts.CoreDefaultDefault.default = ok p ∧
      p.push 100#u64 before = ok q ∧ q.vt = .Csi ∧ q.push 103#u64 rest = ok r ∧
      r.bytes.val = [97#u8, 98#u8] ∧ Writer r [100, 106] 108#u64 ∧
      Waiter.resolve ⟨108#u64, r⟩ 0#usize 1#usize = ok (start, finish) ∧
      start.val = 100 ∧ finish.val = 101 := by
  obtain ⟨p, init, ground, _, empty⟩ := emptyWriter 100#u64
  obtain ⟨q, left, a⟩ := pushText empty before
    (by rw [empty.size]; simp [before]; scalar_tac) 103#u64 (by simp [before])
  have mid := a.1
  have len := a.2.2.2.size
  have first : filtered .Ground (100#u64).val before.val = (.Csi, [97#u8], [100]) := by simp only [before, Slice.from_val]; rfl
  rw [ground, first] at mid len
  obtain ⟨r, right, b⟩ := pushText a.2.2.2 rest
    (by rw [len]; simp [rest]; scalar_tac) 108#u64 (by simp [rest])
  have out := combinePush a b (by simp [before])
  have all : filtered .Ground (100#u64).val (before.val ++ rest.val) =
      (.Ground, [97#u8, 98#u8], [100, 106]) := by simp only [before, rest, Slice.from_val]; rfl
  have noBytes : p.bytes.val = [] := List.length_eq_zero_iff.mp empty.size
  simp only [Output, ground, all, noBytes, List.nil_append] at out
  obtain ⟨start, finish, result, x, y⟩ := resolveOffsets (w := ⟨108#u64, r⟩)
    out.2.2.2.toMapped 0#usize 1#usize (by simp) (by simp)
  exact ⟨p, q, r, start, finish, init, left, mid, right, out.2.1, out.2.2.2, result, x, y⟩

end Example

end Wait
