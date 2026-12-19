import Push
open Aeneas Aeneas.Std Result entry entry.plain
namespace Wait

def rebased (runs : List Run) (n : Nat) :=
  (runs.filter (fun r => decide (n < r.1.val))).map (fun r => (r.1.val - n, r.2.val))

def Trimmed (p q : Plain) (n first : Nat) :=
  q.bytes.val = p.bytes.val.drop n ∧
  q.runs.val.map (fun r => (r.1.val, r.2.val)) = (0, first) :: rebased p.runs.val n ∧
  q.searched.val = p.searched.val - n ∧ q.vt = p.vt ∧ q.next_kept = p.next_kept

theorem retainPredicate (n : Std.Usize) (r : Run) :
    Plain.drop_front.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeU64Bool.call_mut n r =
      ok (decide (n.val < r.1.val), n) := by
  cases r
  simp [Plain.drop_front.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeU64Bool.call_mut]

private theorem filterRuns (rs : List Run) (p : Run → Bool) :
    rs.filterM (fun r => ok (p r)) = ok (rs.filter p) := by
  have aux (acc : List Run) :
      List.filterAuxM (fun r => ok (p r)) rs acc = ok ((rs.filter p).reverse ++ acc) := by
    induction rs generalizing acc with
    | nil => rfl
    | cons r rs ih => cases h : p r <;> simp [h, ih]
  simp only [List.filterM, aux, List.append_nil, bind_tc_eq, bind_ok, List.reverse_reverse]
  rfl

private def shift (n : Std.Usize) (r : Run) : Result Run := do
  let j ← r.1 - n
  ok (j, r.2)

open core.slice in
private theorem shifted (n : Std.Usize) (s : Slice Run) (later : ∀ r ∈ s.val, n.val < r.1.val) :
    ∃ back, Plain.drop_front_loop ⟨s, 0⟩ (fun i => i) n = ok back ∧
      back.slice.val.length = s.val.length ∧
      back.slice.val.map (fun r => (r.1.val, r.2.val)) =
        s.val.map (fun r => (r.1.val - n.val, r.2.val)) := by
  let P := fun (_ : Nat) (x y : Run) => (y.1.val, y.2.val) = (x.1.val - n.val, x.2.val)
  have hg : ∀ j < s.val.length, shift n s.val[j]! ⦃ y => P j s.val[j]! y ⦄ := by
    intro j hj
    simp only [getElem!_pos s.val j hj]
    obtain ⟨v, sub, value⟩ := checkedDiff s.val[j].1 n (later _ (List.getElem_mem hj)).le
    simp [shift, sub, P, value]
  have loop : Plain.drop_front_loop ⟨s, 0⟩ (fun i => i) n ⦃ res =>
      res.slice.val.length = s.val.length ∧
      ∀ j < s.val.length, P j s.val[j]! res.slice.val[j]! ⦄ := by
    refine iter.IterMut.loop_updateBody.spec (shift n) P (Plain.drop_front_loop.body n)
      ⟨s, 0⟩ rfl hg ?_
    intro i back
    unfold Plain.drop_front_loop.body iter.IterMut.updateBody
    fcongr 1
    funext ⟨o, _, _⟩
    cases o with
    | none => rfl
    | some r => cases r; simp [shift]
  cases h : Plain.drop_front_loop ⟨s, 0⟩ (fun i => i) n <;> simp [h] at loop
  case ret res =>
    obtain ⟨size, items⟩ := loop
    refine ⟨res, rfl, size, List.ext_getElem (by simp [size]) ?_⟩
    intro i hi hj
    simp only [List.length_map] at hi hj
    rw [List.getElem_map, List.getElem_map]
    simpa [hi, hj, P] using items i hj

theorem dropFront {p xs start} (w : Writer p xs start) (n : Std.Usize) (valid : n.val < xs.length) :
    ∃ q, Plain.drop_front p n = ok q ∧ Trimmed p q n.val xs[n.val] := by
  obtain ⟨first, offset, pos⟩ := rawOffset w.toMapped
    (List.ne_nil_of_length_pos (by omega)) n valid.le
  rw [raw, dite_eq_left valid] at pos
  let rs := p.runs.val.filter (fun r => decide (n.val < r.1.val))
  have room : rs.length < Std.Usize.max := by
    obtain ⟨left, r, right, runs, here, _⟩ := w.covers n.val valid
    apply lt_of_lt_of_le _ p.runs.property
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨r, by rw [runs]; simp, by simp [here]⟩
  let v : alloc.vec.Vec Run := .from rs room.le
  have keep : alloc.vec.Vec.retain alloc.alloc.Global
      Plain.drop_front.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeU64Bool p.runs n =
        ok v := by
    simp only [alloc.vec.Vec.retain, retainPredicate, bind_tc_eq, bind_ok, filterRuns]
    exact dite_eq_left room.le
  have vals : v.slice.val = rs := by simp [v, alloc.vec.Vec.from]
  obtain ⟨back, loop, size, items⟩ := shifted n v.slice (by
    intro r hr
    rw [vals] at hr
    exact of_decide_eq_true (List.mem_filter.mp hr).2)
  rw [vals] at size items
  have enough : n.val ≤ p.bytes.val.length := w.size.symm ▸ valid.le
  have free : back.slice.val.length < Std.Usize.max := size.trans_lt room
  simp only [Plain.drop_front, offset, bind_ok, alloc.vec.Vec.drain,
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound, enough, ite_true, keep,
    MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter, lift]
  simp [loop, entry.alloc.vec.Vec.insert, alloc.vec.Vec.length, alloc.vec.Vec.val,
    alloc.vec.Vec.from, free, Trimmed, pos]
  exact ⟨items, satVal p.searched n⟩

private theorem coverMap {runs : List Run} {left right : List (Nat × Nat)} {start base i pos : Nat}
    (split : runs.map (fun r => (r.1.val, r.2.val)) = left ++ (start, base) :: right)
    (here : start ≤ i) (later : ∀ x ∈ right, i < x.1) (value : pos = base + (i - start)) :
    Covers runs i pos := by
  obtain ⟨l, rs, eq, _, tail⟩ := List.map_eq_append_iff.mp split
  obtain ⟨r, t, rfl, pair, rfl⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
  rw [List.forall_mem_map] at later
  exact ⟨l, r, t, eq, here, later, value⟩

private theorem lastStart {left right : List Run} {r : Run} {n : Nat}
    (here : r.1.val ≤ n) (later : ∀ x ∈ right, n < x.1.val) :
    ((left ++ r :: right).filter (fun x => decide (x.1.val ≤ n))).getLast? = some r := by
  have empty : right.filter (fun x => decide (x.1.val ≤ n)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by simp [not_le.mpr (later x hx)]
  simp [List.filter_append, here, empty]

private theorem trimCovers {p xs start n} (w : Writer p xs start) (valid : n < xs.length)
    {runs : List Run} (cut : runs.map (fun r => (r.1.val, r.2.val)) = (0, xs[n]) :: rebased p.runs.val n)
    (i : Nat) (h : i < (xs.drop n).length) : Covers runs i (xs.drop n)[i] := by
  rw [List.getElem_drop]
  rw [List.length_drop] at h
  obtain ⟨l, r, t, eq, here, later, value⟩ := w.covers (n + i) (by omega)
  have after : ∀ x ∈ rebased t n, i < x.1 := by
    rw [rebased, List.forall_mem_map]
    intro x hx
    have lt := later x (List.mem_filter.mp hx).1
    exact Nat.lt_sub_of_add_lt (Nat.add_comm _ _ ▸ lt)
  rw [eq] at cut
  by_cases kept : n < r.1.val
  · refine coverMap (left := (0, xs[n]) :: rebased l n) (start := r.1.val - n) (base := r.2.val)
      ?_ (by omega) after (by omega)
    simpa [rebased, List.filter_append, kept] using cut
  have before : r.1.val ≤ n := Nat.le_of_not_gt kept
  have initial : l.filter (fun x => decide (n < x.1.val)) = [] := by
    have sorted := w.sorted
    rw [eq, List.pairwise_append] at sorted
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have lt := sorted.2.2 x hx r (by simp)
    simp [not_lt.mpr (lt.le.trans before)]
  obtain ⟨l', r', t', first, here', later', pos⟩ := w.covers n valid
  have same : r = r' := by
    have a := lastStart (left := l) (right := t) before
      (fun x hx => lt_of_le_of_lt (Nat.le_add_right n i) (later x hx))
    rw [← eq, first, lastStart here' later'] at a
    exact (Option.some.inj a).symm
  subst r'
  refine coverMap (left := []) (start := 0) (base := xs[n]) ?_ (by omega) after (by omega)
  simpa [rebased, List.filter_append, initial, kept] using cut

theorem trimWriter {p q xs start n} (w : Writer p xs start) (valid : n < xs.length)
    (cut : Trimmed p q n xs[n]) : Writer q (xs.drop n) start := by
  obtain ⟨bytes, runs, _, _, next⟩ := cut
  refine ⟨⟨by simp [bytes, w.size], fun x hx => w.bounded x (List.mem_of_mem_drop hx),
    w.increasing.drop, ?_, ?_, trimCovers w valid runs⟩, ?_⟩
  · suffices (q.runs.val.map (fun r => (r.1.val, r.2.val))).Pairwise (fun a b => a.1 < b.1) from
      by simpa only [List.pairwise_map] using this
    rw [runs, List.pairwise_cons, rebased, List.forall_mem_map, List.pairwise_map, List.pairwise_filter]
    constructor
    · intro x hx
      exact Nat.sub_pos_of_lt (of_decide_eq_true (List.mem_filter.mp hx).2)
    · apply w.sorted.imp
      intro x y lt hx _
      exact Nat.sub_lt_sub_right (of_decide_eq_true hx).le lt
  · suffices ∀ r ∈ q.runs.val.map (fun r => (r.1.val, r.2.val)), r.1 < (xs.drop n).length from
      by simpa only [List.forall_mem_map] using this
    rw [runs, List.forall_mem_cons, List.length_drop, rebased, List.forall_mem_map]
    refine ⟨Nat.sub_pos_of_lt valid, ?_⟩
    intro x hx
    obtain ⟨mem, gt⟩ := List.mem_filter.mp hx
    exact Nat.sub_lt_sub_right (of_decide_eq_true gt).le (w.starts x mem)
  · rw [next, w.next, List.getLast?_drop, ite_eq_right (not_le.mpr valid)]

theorem limit : MAX_PLAIN = ok 262144#usize ∧ 262144#usize / 2#usize = ok 131072#usize := by
  constructor
  · unfold MAX_PLAIN
    have spec := UScalar.mul_spec (x := 256#usize) (y := 1024#usize) (by scalar_tac)
    cases eq : 256#usize * 1024#usize <;> simp [eq] at spec ⊢
    exact UScalar.eq_of_val_eq (by scalar_tac)
  · obtain ⟨k, eq, val⟩ := UScalar.div_spec 262144#usize (y := 2#usize) (by scalar_tac)
    rw [eq, UScalar.eq_of_val_eq (show k.val = (131072#usize).val by scalar_tac)]

theorem belowLimit (p : Plain) (small : p.bytes.val.length ≤ 262144) :
    p.trim = ok p := by
  simp [Plain.trim, limit.1, not_lt.mpr small]

theorem trimText {p xs start} (w : Writer p xs start) (large : 262144 < xs.length) :
    let n := xs.length - 131072
    ∃ q, p.trim = ok q ∧ Trimmed p q n (raw xs n) ∧ q.bytes.val.length = 131072 ∧
      Writer q (xs.drop n) start := by
  obtain ⟨n, sub, count⟩ := checkedDiff (alloc.vec.Vec.len p.bytes) 131072#usize (by simp [w.size]; omega)
  simp [w.size] at count
  have valid : n.val < xs.length := by omega
  obtain ⟨q, h, result⟩ := dropFront w n valid
  have kept := trimWriter w valid result
  refine ⟨q, ?_, ?_, by rw [kept.size, List.length_drop]; omega, by rw [← count]; exact kept⟩
  · have gt : 262144#usize < alloc.vec.Vec.len p.bytes := by simp [w.size, large]
    rw [Plain.trim, limit.1, bind_ok, ite_eq_left gt, limit.2, bind_ok, sub, bind_ok, h]
  · rw [← count, raw, dite_eq_left valid]
    exact result

private theorem scanFrom (w : Waiter) (a : Std.U64) (chunk : alloc.vec.Vec Std.U8)
    (last : Std.U64) (total : last.val = a.val + chunk.val.length)
    {p xs} (chosen : (if a ≠ w.scanned then Plain.Insts.CoreDefaultDefault.default
      else ok w.plain) = ok p)
    (valid : Writer p xs a) (space : p.bytes.val.length + chunk.val.length ≤ Std.Usize.max) :
    ∃ before q, w.scan a chunk = ok (before, q) ∧ before.val = xs.length ∧
      q.scanned = last ∧ Output p q.plain xs a last chunk.val := by
  let s := alloc.vec.Vec.deref chunk
  have dv : s.val = chunk.val := by simp [s, alloc.vec.Vec.deref]
  obtain ⟨q, push, effect⟩ := pushText valid s (by rwa [dv]) last (by rwa [dv])
  have add : a + UScalar.cast .U64 (alloc.vec.Vec.len chunk) = ok last := by
    obtain ⟨k, h, val⟩ := checkedSum a (UScalar.cast .U64 (alloc.vec.Vec.len chunk))
      last.hBounds (by simp [total])
    rwa [UScalar.eq_of_val_eq val] at h
  rw [dv] at effect
  refine ⟨alloc.vec.Vec.len p.bytes, ⟨last, q⟩, ?_, by simp [valid.size], rfl, effect⟩
  simp only [Waiter.scan, bne_iff_ne, chosen, bind_ok, lift, add]
  rw [show alloc.vec.Vec.deref chunk = s by rfl, push, bind_ok]

theorem contiguous {w : Waiter} {xs} (valid : Writer w.plain xs w.scanned)
    (chunk : alloc.vec.Vec Std.U8)
    (space : w.plain.bytes.val.length + chunk.val.length ≤ Std.Usize.max)
    (last : Std.U64) (total : last.val = w.scanned.val + chunk.val.length) :
    ∃ before q, w.scan w.scanned chunk = ok (before, q) ∧ before.val = xs.length ∧
      q.scanned = last ∧ Output w.plain q.plain xs w.scanned last chunk.val :=
  scanFrom w w.scanned chunk last total (by simp) valid space

theorem afterGap (w : Waiter) (a : Std.U64) (gap : a ≠ w.scanned) (chunk : alloc.vec.Vec Std.U8)
    (last : Std.U64) (total : last.val = a.val + chunk.val.length) :
    let r := filtered .Ground a.val chunk.val
    ∃ before q, w.scan a chunk = ok (before, q) ∧ before.val = 0 ∧ q.scanned = last ∧
      q.plain.vt = r.1 ∧ q.plain.bytes.val = r.2.1 ∧ q.plain.searched.val = 0 ∧
      Writer q.plain r.2.2 last := by
  obtain ⟨p, init, ground, zero, empty⟩ := emptyWriter a
  obtain ⟨before, q, scan, len, pos, out⟩ := scanFrom w a chunk last total
    (by simp [gap, init]) empty (by rw [empty.size]; simp)
  have noBytes : p.bytes.val = [] := List.length_eq_zero_iff.mp empty.size
  simp only [Output, ground, noBytes, List.nil_append] at out
  exact ⟨before, q, scan, len, pos, out.1, out.2.1, by rw [out.2.2.1, zero], out.2.2.2⟩

namespace Example

private def gapBytes : alloc.vec.Vec Std.U8 :=
  .from [97#u8, 100#u8, 121#u8, 33#u8, 114#u8, 101#u8, 97#u8, 100#u8, 121#u8] (by scalar_tac)

theorem gapExample (w : Waiter) (old : w.scanned.val < 100) :
    ∃ before q start finish, w.scan 100#u64 gapBytes = ok (before, q) ∧
      before.val = 0 ∧ q.plain.bytes.val = gapBytes.val ∧ q.scanned = 109#u64 ∧
      q.resolve 4#usize 9#usize = ok (start, finish) ∧ start.val = 104 ∧ finish.val = 109 := by
  have gap : 100#u64 ≠ w.scanned := by intro h; rw [← h] at old; simp at old
  obtain ⟨before, q, advance, zero, scan, _, bytes, _, writer⟩ :=
    afterGap w 100#u64 gap gapBytes 109#u64 (by simp [gapBytes])
  have f : filtered .Ground (100#u64).val gapBytes.val =
      (.Ground, gapBytes.val, [100, 101, 102, 103, 104, 105, 106, 107, 108]) := by
    simp only [gapBytes, alloc.vec.Vec.from_val]
    rfl
  rw [f, ← scan] at writer
  obtain ⟨start, finish, found, x, y⟩ := resolveOffsets (w := q) writer.toMapped
    4#usize 9#usize (by simp) (by simp)
  exact ⟨before, q, start, finish, advance, zero, by rw [bytes, f], scan, found, x, y⟩

attribute [-simp] List.reduceReplicate in
private def longRun : Plain :=
  ⟨.Ground, .from (List.replicate 262145 120#u8) (by simp; scalar_tac),
    .from [(0#usize, 100#u64)] (by simp; scalar_tac), some 262245#u64, 0#usize⟩

attribute [-simp] List.reduceReplicate in
theorem singleRun :
    ∃ q before w, longRun.trim = ok q ∧ q.bytes.val.length = 131072 ∧
      q.runs.val.map (fun r => (r.1.val, r.2.val)) = [(0, 131173)] ∧
      Waiter.scan ⟨262245#u64, q⟩ 262245#u64 gapBytes = ok (before, w) ∧
      before.val = 131072 ∧ w.scanned = 262254#u64 := by
  have valid : Writer longRun (List.range' 100 262145) 262245#u64 := by
    constructor
    · constructor
      · simp [longRun]
      · intro x hx
        exact (List.mem_range'_1.mp hx).2
      · exact List.pairwise_lt_range'
      · simp [longRun]
      · simp [longRun]
      · intro i hi
        exact ⟨[], (0#usize, 100#u64), [], by simp [longRun], by simp, by simp, by simp⟩
    · simp [longRun, List.getLast?_range']
  obtain ⟨q, trim, cut, size, kept⟩ := trimText valid (by simp)
  obtain ⟨before, w, scan, len, last, _⟩ :=
    contiguous (w := ⟨262245#u64, q⟩) kept gapBytes
      (by simp [size, gapBytes]; scalar_tac) 262254#u64 (by simp [gapBytes])
  refine ⟨q, before, w, trim, size, ?_, scan, len.trans (kept.size.symm.trans size), last⟩
  rw [cut.2.1]
  simp [raw, longRun, rebased]

end Example
end Wait
