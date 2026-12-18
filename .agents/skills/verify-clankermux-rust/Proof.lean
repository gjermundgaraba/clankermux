import Model.Funs
open Aeneas Aeneas.Std Result entry.stream
open alloc.collections.vec_deque
set_option maxHeartbeats 2000000

def Chain (n : Nat) : List Marker → Prop
  | [] => True
  | m :: ms => (0 < m.seq.val ∧ m.seq.val + ms.length = n) ∧ Chain n ms

theorem chainPush {n : Nat} {xs : List Marker} (h : Chain n xs)
    (m : Marker) (hm : m.seq.val = n + 1) : Chain (n + 1) (xs ++ [m]) := by
  induction xs with
  | nil => simp [Chain, hm]
  | cons x xs ih =>
    rw [Chain] at h
    simp [Chain, ih h.2]; omega

theorem chainSuffix {n : Nat} {xs ys : List Marker} (g : Chain n xs)
    (suffix : ys <:+ xs) : Chain n ys := by
  obtain ⟨pre, rfl⟩ := suffix
  induction pre with
  | nil => exact g
  | cons m pre ih =>
    simp only [List.cons_append, Chain] at g
    exact ih g.2

def Good (s : entry.stream.Stream) :=
  Chain s.latest_seq.val s.markers.items ∧ s.markers.items.length ≤ s.max_markers.val

theorem success {α β : Type} {r : Result α} {k : α → Result β} {y : β} :
    (r >>= k) = ok y ↔ ∃ x, r = ok x ∧ k x = ok y := by
  cases r <;> simp [bind_tc_eq]

theorem initGood {cap lim : Std.Usize} {s : entry.stream.Stream}
    (h : entry.stream.Stream.new cap lim = ok s) : s.max_markers = lim ∧ s.latest_seq.val = 0 ∧ Good s := by
  simp [entry.stream.Stream.new, VecDequeTGlobal.new] at h
  subst s
  exact ⟨rfl, rfl, True.intro, Nat.zero_le _⟩

def newest (limit : Nat) (xs : List Marker) := xs.drop (xs.length - limit)

theorem addMarkers {s t : entry.stream.Stream} {k : MarkerKind}
    (fits : s.markers.items.length ≤ s.max_markers.val) (h : s.add_marker k = ok t) :
    t.max_markers = s.max_markers ∧ t.latest_seq.val = s.latest_seq.val + 1 ∧
    ∃ atByte, s.offset = ok atByte ∧
      t.markers.items = newest s.max_markers.val (s.markers.items ++ [⟨t.latest_seq, atByte, k⟩]) := by
  unfold entry.stream.Stream.add_marker at h
  obtain ⟨i, hi, h⟩ := success.mp h
  have v := UScalar.add_equiv s.latest_seq (1#u64)
  rw [hi, Result.match.ok] at v
  obtain ⟨j, hj, h⟩ := success.mp h
  simp only [VecDeque.push_back, bind_ok] at h
  obtain ⟨size, hs, h⟩ := success.mp h
  let xs := s.markers.items ++ [⟨i, j, k⟩]
  have len := UScalar.tryMk_eq .Usize xs.length
  change UScalar.tryMk .Usize xs.length = ok size at hs
  rw [hs, Result.match.ok] at len
  have count : size.val = xs.length := len.1
  have pushed : xs.length = s.markers.items.length + 1 := by simp [xs]
  split at h <;> simp [VecDeque.pop_front] at h <;> subst t <;> refine ⟨rfl, v.2.1, j, hj, ?_⟩
  · change xs.tail = xs.drop (xs.length - s.max_markers.val)
    rw [show xs.length - s.max_markers.val = 1 by scalar_tac, List.drop_one]
  · change xs = xs.drop (xs.length - s.max_markers.val)
    rw [show xs.length - s.max_markers.val = 0 by scalar_tac, List.drop_zero]

theorem addGood {s t : entry.stream.Stream} {k : MarkerKind}
    (g : Good s) (h : s.add_marker k = ok t) : Good t := by
  obtain ⟨cap, seq, j, _, items⟩ := addMarkers g.2 h
  unfold Good
  rw [cap, items]
  constructor
  · apply chainSuffix _ (List.drop_suffix _ _)
    rw [seq]
    exact chainPush g.1 _ seq
  · simp only [newest, List.length_drop]
    omega

def surviving (i : Std.U64) (xs : List Marker) :=
  xs.dropWhile (fun m => decide (m.offset.val < i.val))

theorem evictExact (i : Std.U64) (xs : List Marker) :
    entry.stream.Stream.append_loop i ⟨xs⟩ = ok ⟨surviving i xs⟩ := by
  unfold entry.stream.Stream.append_loop
  induction xs with
  | nil =>
    rw [loop.eq_1]
    simp [entry.stream.Stream.append_loop.body, VecDeque.front,
      core.option.Option.is_some_and, surviving]
  | cons m ms ih =>
    rw [loop.eq_1]
    by_cases h : m.offset.val < i.val
    · simp [entry.stream.Stream.append_loop.body, VecDeque.front,
        core.option.Option.is_some_and, VecDeque.pop_front,
        entry.stream.Stream.append.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MarkerBool.call_once,
        surviving, List.dropWhile, h] at ih ⊢
      exact ih
    · simp [entry.stream.Stream.append_loop.body, VecDeque.front,
        core.option.Option.is_some_and,
        entry.stream.Stream.append.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MarkerBool.call_once,
        surviving, List.dropWhile, h]

theorem appendMarkers {s t : entry.stream.Stream} {b : Slice Std.U8}
    (h : s.append b = ok t) :
    t.max_markers = s.max_markers ∧ t.latest_seq = s.latest_seq ∧
    t.markers.items = surviving t.start s.markers.items := by
  unfold entry.stream.Stream.append at h
  repeat obtain ⟨_, hstep, h⟩ := success.mp h
  rw [← ok_injective h]
  rw [evictExact] at hstep
  exact ⟨rfl, rfl, congrArg VecDeque.items (ok_injective hstep).symm⟩

theorem appendGood {s t : entry.stream.Stream} {b : Slice Std.U8}
    (g : Good s) (h : s.append b = ok t) : Good t := by
  unfold Good
  obtain ⟨cap, seq, items⟩ := appendMarkers h
  rw [cap, seq, items]
  have suffix : surviving t.start s.markers.items <:+ s.markers.items := List.dropWhile_suffix _
  exact ⟨chainSuffix g.1 suffix, suffix.length_le.trans g.2⟩

inductive Reachable : entry.stream.Stream → Prop where
  | start {c l s} : entry.stream.Stream.new c l = ok s → Reachable s
  | add {s t k} : Reachable s → s.add_marker k = ok t → Reachable t
  | append {s t b} : Reachable s → s.append b = ok t → Reachable t

theorem historyGood {s} (r : Reachable s) : Good s := by
  induction r with
  | start h => exact (initGood h).2.2
  | add _ h ih => exact addGood ih h
  | append _ h ih => exact appendGood ih h

theorem retained {s : entry.stream.Stream} (r : Reachable s) (a : Std.U64) :
    s.markers_retained_after a = ok (decide (s.latest_seq.val - a.val ≤ s.markers.items.length)) := by
  unfold entry.stream.Stream.markers_retained_after
  have g := (historyGood r).1
  split
  · simp_all
  · simp only [VecDeque.front, bind_ok]
    cases hx : s.markers.items with
    | nil => simp_all [core.option.Option.is_some_and]; omega
    | cons m ms =>
      rw [hx, Chain] at g
      simp [core.option.Option.is_some_and,
        entry.stream.Stream.markers_retained_after.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MarkerBool.call_once]
      have v := UScalar.add_equiv a (1#u64)
      have bound : UScalar.inBounds .U64 (a.val + (1#u64).val) := by scalar_tac
      cases hi : a + (1#u64) with
      | ret i =>
        rw [hi, Result.match.ok] at v
        simp [v.2.1]
        omega
      | vis e k =>
        rw [hi, Result.match.vis] at v
        cases e; simp_all
      | div => rw [hi, Result.match.div] at v; contradiction

private theorem checkedAdd {ty} (x y : UScalar ty) :
    x + y = UScalar.tryMk ty (x.val + y.val) := rfl

theorem resizeWitness :
    ∃ s t u, entry.stream.Stream.new (1#usize) (1#usize) = ok s ∧
      s.add_marker (.Resized (80#u16) (24#u16)) = ok t ∧
      t.append (Slice.from [65#u8] (by scalar_tac)) = ok u ∧
      u.markers.items.map (fun m => m.offset.val) = [u.start.val] ∧
      u.markers_retained_after (0#u64) = ok true := by
  simp [entry.stream.Stream.new, VecDequeTGlobal.new, entry.stream.Stream.add_marker,
    entry.stream.Stream.offset, VecDeque.len, VecDeque.push_back]
  have zero : (⟨BitVec.ofNat System.Platform.numBits 0⟩ : Std.Usize).val = 0 := by simp [UScalar.val]
  have minus {ty} (x y : UScalar ty) : x - y = UScalar.sub x y := rfl
  simp [checkedAdd, UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption, lift, NeZero.ne System.Platform.numBits,
    entry.stream.Stream.append, VecDeque.len, core.cmp.impls.OrdUsize.min, minus, UScalar.sub, core.num.Usize.saturating_sub,
    UScalar.saturating_sub, VecDeque.drain, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    VecDeque.Insts.CoreIterTraitsCollectExtendSharedAT.extend, evictExact, surviving, zero,
    List.dropWhile, entry.stream.Stream.markers_retained_after, VecDeque.front,
    core.option.Option.is_some_and,
    entry.stream.Stream.markers_retained_after.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MarkerBool.call_once]

theorem capacityWitness :
    (∃ s t, entry.stream.Stream.new (1#usize) (0#usize) = ok s ∧
      s.add_marker (.Resized (80#u16) (24#u16)) = ok t ∧ t.markers.items = []) ∧
    (∃ s t u, entry.stream.Stream.new (1#usize) (1#usize) = ok s ∧
      s.add_marker (.Resized (80#u16) (24#u16)) = ok t ∧
      t.add_marker (.Resized (90#u16) (24#u16)) = ok u ∧
      t.markers.items.map (fun m => m.offset.val) = [0] ∧
      u.markers.items.map (fun m => (m.seq.val, m.offset.val)) = [(2, 0)]) := by
  have two : 2 < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  simp [entry.stream.Stream.new, VecDequeTGlobal.new, entry.stream.Stream.add_marker,
    entry.stream.Stream.offset, VecDeque.len, VecDeque.push_back, VecDeque.pop_front,
    checkedAdd, UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption, lift, NeZero.ne System.Platform.numBits, two]
