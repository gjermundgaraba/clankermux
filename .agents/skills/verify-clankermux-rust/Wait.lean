import Proof
open Aeneas Aeneas.Std Result entry.plain
open alloc.collections.vec_deque
namespace Wait

abbrev Run := Std.Usize × Std.U64

def Covers (runs : List Run) (i pos : Nat) :=
  ∃ (left : List Run) (r : Run) (right : List Run), runs = left ++ r :: right ∧
    r.1.val ≤ i ∧ (∀ later ∈ right, i < later.1.val) ∧ pos = r.2.val + (i - r.1.val)

structure Mapped (p : Plain) (xs : List Nat) (scanned : Std.U64) : Prop where
  size : p.bytes.val.length = xs.length
  bounded : ∀ x ∈ xs, x < scanned.val
  increasing : xs.Pairwise (· < ·)
  sorted : p.runs.val.Pairwise (fun a b => a.1.val < b.1.val)
  starts : ∀ r ∈ p.runs.val, r.1.val < xs.length
  covers : ∀ (i : Nat) (h : i < xs.length), Covers p.runs.val i xs[i]

def raw (xs : List Nat) (i : Nat) :=
  if h : i < xs.length then xs[i] else xs.getLast?.getD 0 + 1

theorem runPredicate (i : Std.Usize) (r : Run) :
    Plain.offset_of.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeU64Bool.call_mut i r =
      ok (decide (r.1.val ≤ i.val), i) := by
  cases r
  simp [Plain.offset_of.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeU64Bool.call_mut]

private theorem partitionRun (left right : List Run) (r : Run) (i : Std.Usize)
    (before : ∀ x ∈ left, x.1.val < r.1.val)
    (here : r.1.val ≤ i.val) (later : ∀ x ∈ right, i.val < x.1.val) :
    VecDeque.partitionSize (fun x => ok (decide (x.1.val ≤ i.val))) (left ++ r :: right) =
      ok (left.length + 1) := by
  have no : VecDeque.partitionSize (fun x => ok (decide (x.1.val ≤ i.val))) right = ok 0 := by
    clear before
    induction right with
    | nil => rfl
    | cons a t ih =>
      simp only [List.forall_mem_cons] at later
      simp [VecDeque.partitionSize, not_le.mpr later.1, ih later.2]
  induction left with
  | nil => simp [VecDeque.partitionSize, here, no]
  | cons a t ih =>
    simp only [List.forall_mem_cons] at before
    simp [VecDeque.partitionSize, le_trans before.1.le here, ih before.2]

private theorem coverRaw {p xs scanned} (m : Mapped p xs scanned) (nonempty : xs ≠ [])
    (i : Nat) (le : i ≤ xs.length) :
    Covers p.runs.val i (raw xs i) ∧ raw xs i ≤ scanned.val := by
  unfold raw
  split
  · rename_i h
    exact ⟨m.covers i h, (m.bounded xs[i] (List.getElem_mem h)).le⟩
  · have last : 0 < xs.length := List.length_pos_of_ne_nil nonempty
    have atEnd : i = xs.length := by omega
    subst i
    rw [List.getLast?_eq_getLast_of_ne_nil nonempty, Option.getD_some, List.getLast_eq_getElem]
    obtain ⟨left, r, right, splitRuns, here, later, pos⟩ := m.covers (xs.length - 1) (by omega)
    refine ⟨⟨left, r, right, splitRuns, by omega, ?_, by omega⟩,
      m.bounded _ (List.getElem_mem _)⟩
    intro x hx
    have lt := m.starts x (by rw [splitRuns]; simp [hx])
    have gt := later x hx
    omega

theorem rawOffset {p xs scanned} (m : Mapped p xs scanned) (nonempty : xs ≠ [])
    (i : Std.Usize) (le : i.val ≤ xs.length) :
    ∃ x, Plain.offset_of p i = ok x ∧ x.val = raw xs i.val := by
  obtain ⟨⟨left, r, right, runs, here, later, pos⟩, bound⟩ := coverRaw m nonempty _ le
  have before : ∀ x ∈ left, x.1.val < r.1.val := by
    have sorted := m.sorted
    rw [runs, List.pairwise_append] at sorted
    exact fun x h => sorted.2.2 x h r (by simp)
  have enough : left.length < p.runs.val.length := by rw [runs]; simp
  have fits : UScalar.inBounds .Usize (left.length + 1) := by scalar_tac
  let n := UScalar.ofNatCore (left.length + 1) fits
  have nv : n.val = left.length + 1 := UScalar.ofNatCore_val_eq fits
  obtain ⟨k, sub, kv⟩ := checkedDiff n 1#usize (by scalar_tac)
  have idx : k.val = left.length := by simp [kv, nv]
  have lookup : p.runs.index_usize k = ok r := by
    have h := alloc.vec.Vec.index_usize_spec p.runs k (by change k.val < p.runs.val.length; omega)
    have found : ∀ h : k.val < p.runs.val.length, p.runs.val[k.val] = r := by
      rw [runs, idx]
      intro h
      rw [List.getElem_append_right (by omega)]
      simp
    cases hj : p.runs.index_usize k <;> simp [hj, found] at h ⊢
    exact h
  obtain ⟨d, diff, dv⟩ := checkedDiff i r.1 here
  have sum : r.2.val + (UScalar.cast .U64 d).val = raw xs i.val := by rw [castVal, dv, ← pos]
  obtain ⟨x, add, value⟩ := checkedSum r.2 (UScalar.cast .U64 d) (lt_of_le_of_lt bound scanned.hBounds) sum
  have part : core.slice.Slice.partition_point
      Plain.offset_of.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeU64Bool
      (alloc.vec.Vec.deref p.runs) i = ok n := by
    simp only [core.slice.Slice.partition_point, alloc.vec.Vec.deref, runPredicate, bind_tc_eq, bind_ok]
    rw [show (Slice.from p.runs.val p.runs.property).val = p.runs.val by simp]
    rw [runs, partitionRun left right r i before here later, bind_ok, checkedMk fits]
  rw [Plain.offset_of, part, bind_ok, sub, bind_ok, alloc.vec.Vec.index_slice_index,
    lookup, bind_ok]
  rcases r with ⟨a, b⟩
  change i - a = ok d at diff
  simp only [bind_ok, lift]
  change ∃ x, (do let delta ← i - a; b + UScalar.cast .U64 delta) = ok x ∧ x.val = raw xs i.val
  rw [diff, bind_ok]
  exact ⟨x, add, value⟩

def MatchOffsets (xs : List Nat) (scanned : Std.U64) (i j : Std.Usize) (offset after : Std.U64) :=
  offset.val = (if xs = [] then scanned.val else raw xs i.val) ∧
  after.val = (if i.val < j.val then raw xs (j.val - 1) + 1 else offset.val)


theorem resolveOffsets {w : Waiter} {xs} (m : Mapped w.plain xs w.scanned)
    (i j : Std.Usize) (ordered : i.val ≤ j.val) (valid : j.val ≤ xs.length) :
    ∃ offset after, w.resolve i j = ok (offset, after) ∧
      MatchOffsets xs w.scanned i j offset after := by
  simp only [Waiter.resolve, alloc.vec.Vec.is_empty, alloc.vec.Vec.length, m.size,
    List.length_eq_zero_iff, bind_ok, decide_eq_true_eq]
  by_cases empty : xs = []
  · have zero : ¬i.val < j.val := by subst xs; simp at valid; omega
    exact ⟨w.scanned, w.scanned, by simp [empty, zero], by simp [MatchOffsets, empty, zero]⟩
  obtain ⟨offset, start, pos⟩ := rawOffset m empty i (ordered.trans valid)
  by_cases positive : i.val < j.val
  · obtain ⟨k, sub, last⟩ := checkedDiff j (1#usize) (by change 1 ≤ j.val; omega)
    have lt : k.val < xs.length := by change k.val = j.val - 1 at last; omega
    obtain ⟨prev, lookup, value⟩ := rawOffset m empty k lt.le
    have bound : prev.val < w.scanned.val := by
      rw [value, raw, dite_eq_left lt]
      exact m.bounded _ (List.getElem_mem lt)
    obtain ⟨after, add, next⟩ := checkedSum prev (1#u64)
      (lt_of_le_of_lt (Nat.succ_le_of_lt bound) w.scanned.hBounds) rfl
    exact ⟨offset, after, by simp [empty, start, positive, sub, lookup, add],
      by simp [MatchOffsets, empty, positive, pos, next, value, last]⟩
  · exact ⟨offset, offset, by simp [empty, start, positive],
      by simp [MatchOffsets, empty, positive, pos]⟩

theorem resolveLive {w : Waiter} {xs} (m : Mapped w.plain xs w.scanned)
    (i j : Std.Usize) (ordered : i.val ≤ j.val) (valid : j.val ≤ xs.length)
    {s c l bytes ms} (r : Reachable c l bytes ms s) :
    ∃ offset after n, w.resolve i j = ok (offset, after) ∧ MatchOffsets xs w.scanned i j offset after ∧
      s.seq_at after = ok n ∧ n.val = s.latest_seq.val - s.markers.items.length +
        (s.markers.items.filter (fun marker => decide (marker.offset.val ≤ after.val))).length := by
  obtain ⟨offset, after, result, positions⟩ := resolveOffsets m i j ordered valid
  obtain ⟨n, seq⟩ := seqAt r after
  exact ⟨offset, after, n, result, positions, seq⟩

namespace Example

private def pair : Waiter :=
  ⟨108#u64, ⟨.Ground, .from [97#u8, 98#u8] (by simp; scalar_tac),
    .from [(0#usize, 100#u64), (1#usize, 106#u64)] (by simp; scalar_tac), some 107#u64, 0#usize⟩⟩

private theorem mapped : Mapped pair.plain [100, 106] pair.scanned := by
  constructor
  · simp [pair]
  · simp [pair]
  · simp
  · simp [pair]
  · simp [pair]
  · intro i h
    simp at h
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨[], (0#usize,100#u64), [(1#usize,106#u64)], by simp [pair]⟩
    · exact ⟨[(0#usize,100#u64)], (1#usize,106#u64), [], by simp [pair]⟩

theorem beforeEscape : ∃ start after,
    pair.resolve 0#usize 1#usize = ok (start, after) ∧ start.val = 100 ∧ after.val = 101 :=
  resolveOffsets mapped 0#usize 1#usize (by simp) (by simp)

theorem afterLast : ∃ start after,
    pair.resolve 2#usize 2#usize = ok (start, after) ∧ start.val = 107 ∧ after.val = 107 := by
  obtain ⟨start, after, h, x, y⟩ := resolveOffsets mapped 2#usize 2#usize (by simp) (by simp)
  exact ⟨start, after, h, x, y.trans x⟩

end Example
end Wait
