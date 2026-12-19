import Model.Funs
import V2.Limits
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

private theorem addVal {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have v := UScalar.add_equiv x y
  rw [h, Result.match.ok] at v
  exact v.2.1

private theorem subVal {ty} {x y z : UScalar ty} (h : x - y = ok z) : z.val = x.val - y.val := by
  have v := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at v
  omega

theorem checkedDiff {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, diff⟩ : ∃ z, x - y = ok z := by
    change ∃ z, UScalar.sub x y = ok z
    simp [UScalar.sub, not_lt.mpr h]
  exact ⟨z, diff, subVal diff⟩

theorem castVal (n : Std.Usize) : (UScalar.cast .U64 n).val = n.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 n System.Platform.numBits_le

theorem satVal {ty} (x y : UScalar ty) :
    (UScalar.saturating_sub x y).val = x.val - y.val := by
  have hx := x.hBounds
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt (Nat.sub_le ..) hx

private theorem lenVal {T A} {q : VecDeque T A} {n : Std.Usize}
    (h : q.len = ok n) : n.val = q.items.length := by
  have v := UScalar.tryMk_eq .Usize q.items.length
  unfold VecDeque.len at h
  rw [h, Result.match.ok] at v
  exact v.1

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
  have seq := addVal hi
  obtain ⟨j, hj, h⟩ := success.mp h
  simp only [VecDeque.push_back, bind_ok] at h
  obtain ⟨size, hs, h⟩ := success.mp h
  let xs := s.markers.items ++ [⟨i, j, k⟩]
  have count : size.val = xs.length := lenVal hs
  have pushed : xs.length = s.markers.items.length + 1 := by simp [xs]
  split at h <;> simp [VecDeque.pop_front] at h <;> subst t <;> refine ⟨rfl, seq, j, hj, ?_⟩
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

theorem evictExact (i : Std.U64) (xs : List Marker) (cut : Nat) :
    entry.stream.Stream.append_loop i ⟨xs, cut⟩ = ok ⟨surviving i xs, cut⟩ := by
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

structure Recorded where
  seq : Nat
  offset : Nat
  kind : MarkerKind

def record (m : Marker) : Recorded := ⟨m.seq.val, m.offset.val, m.kind⟩

inductive Reachable (c l : Std.Usize) : List Std.U8 → List Recorded → entry.stream.Stream → Prop where
  | start {s} : entry.stream.Stream.new c l = ok s → Reachable c l [] [] s
  | add {xs ms s t k} : Reachable c l xs ms s → s.add_marker k = ok t →
      Reachable c l xs (ms ++ [⟨ms.length + 1, xs.length, k⟩]) t
  | append {xs ms s t b} : Reachable c l xs ms s → s.append b = ok t →
      Reachable c l (xs ++ b.val) ms t

theorem historyGood {s c l xs ms} (r : Reachable c l xs ms s) : Good s := by
  induction r with
  | start h => exact (initGood h).2.2
  | add _ h ih => exact addGood ih h
  | append _ h ih => exact appendGood ih h

theorem retained {s : entry.stream.Stream} {c l xs ms} (r : Reachable c l xs ms s) (a : Std.U64) :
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

theorem checkedMk {ty n} (fits : UScalar.inBounds ty n) :
    UScalar.tryMk ty n = ok (UScalar.ofNatCore n fits) := by
  rw [UScalar.tryMk, UScalar.tryMkOpt, dite_eq_left ((UScalar.check_bounds_eq_inBounds ..).mpr fits)]
  rfl

theorem checkedAdd {ty} (x y : UScalar ty) :
    x + y = UScalar.tryMk ty (x.val + y.val) := rfl

def Bytes (c : Std.Usize) (xs : List Std.U8) (s : entry.stream.Stream) :=
  s.max_ring = c ∧ s.start.val = xs.length - c.val ∧ s.ring.items = xs.drop (xs.length - c.val)

theorem appendBytes {s t : entry.stream.Stream} {c xs} {b : Slice Std.U8}
    (g : Bytes c xs s) (h : s.append b = ok t) : Bytes c (xs ++ b.val) t := by
  unfold entry.stream.Stream.append at h
  simp only [lift, bind_ok, VecDeque.Insts.CoreIterTraitsCollectExtendSharedAT.extend] at h
  obtain ⟨n, hn, h⟩ := success.mp h
  obtain ⟨space, hspace, h⟩ := success.mp h
  obtain ⟨drained, hd, h⟩ := success.mp h
  obtain ⟨total, ht, h⟩ := success.mp h
  obtain ⟨delta, hdelta, h⟩ := success.mp h
  obtain ⟨start, hs, h⟩ := success.mp h
  obtain ⟨skip, hk, h⟩ := success.mp h
  obtain ⟨chunk, hc, h⟩ := success.mp h
  obtain ⟨_, _, h⟩ := success.mp h
  apply lenVal at hn
  apply subVal at hspace
  apply addVal at ht
  apply subVal at hdelta
  apply addVal at hs
  apply subVal at hk
  simp [VecDeque.drain] at hd
  simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hc
  rw [← ok_injective h]
  obtain ⟨rfl, st, ring⟩ := g
  simp only [Bytes, List.length_append, true_and]
  simp only [core.num.Usize.saturating_sub, satVal, castVal, core.cmp.impls.OrdUsize.min_val,
    Slice.len_val, Slice.length, ring, List.length_drop] at hn hspace ht hdelta hs hk
  constructor
  · omega
  split at hd <;> simp at hd
  split at hc <;> simp at hc
  rw [← hd, ← hc, List.drop_append]
  simp only [ring, List.drop_drop, core.num.Usize.saturating_sub, satVal, Slice.getElem!_val_drop]
  congr 1
  · by_cases small : b.val.length ≤ s.max_ring.val
    · congr 1; omega
    · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
  · congr 1; omega

theorem historyBytes {s c l xs ms} (r : Reachable c l xs ms s) : Bytes c xs s := by
  induction r with
  | start h =>
    simp [entry.stream.Stream.new, VecDequeTGlobal.new] at h
    subst_vars
    simp [Bytes]
  | add _ h ih =>
    unfold entry.stream.Stream.add_marker at h
    repeat obtain ⟨_, _, h⟩ := success.mp h
    split at h <;> simp [VecDeque.pop_front] at h <;> subst_vars <;> exact ih
  | append _ h ih => exact appendBytes ih h

theorem byteCursors {s c l xs ms} (r : Reachable c l xs ms s) :
    s.retained_start = ok s.start ∧ s.start.val = xs.length - c.val ∧
    s.offset = UScalar.tryMk .U64 xs.length := by
  obtain ⟨_, st, ring⟩ := historyBytes r
  refine ⟨rfl, st, ?_⟩
  have size : UScalar.inBounds .Usize s.ring.items.length := by
    rw [ring, List.length_drop]
    have := c.hBounds
    unfold UScalar.inBounds
    omega
  unfold entry.stream.Stream.offset VecDeque.len
  rw [checkedMk size]
  simp only [lift, bind_ok, checkedAdd, castVal, UScalar.ofNatCore_val_eq]
  rw [st, ring, List.length_drop, Nat.add_sub_of_le (Nat.sub_le ..)]

private theorem readIndex (s : entry.stream.Stream) (atByte : Std.U64)
    (lo : s.start.val ≤ atByte.val) (hi : atByte.val - s.start.val ≤ Std.Usize.max) :
    ∃ i, s.index atByte = ok i ∧ i.val = atByte.val - s.start.val := by
  obtain ⟨d, diff, v⟩ := checkedDiff atByte s.start lo
  have fits : d.val ≤ UScalar.max .Usize := by rw [UScalar.max_USize_eq]; omega
  have value := UScalar.cast_inBounds_spec .Usize d fits
  simp only [lift, WP.spec_ok] at value
  simp [entry.stream.Stream.index, diff, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    core.num.tryFromUScalar, fits, core.result.Result.expect, value]
  omega

private theorem sliceAppend (a b : List Std.U8) (i j : Nat) (le : i ≤ j) :
    a.slice (min i a.length) (min j a.length) ++ b.slice (i - a.length) (j - a.length) =
      (a ++ b).slice i j := by
  simp only [List.slice, ← List.drop_take]
  rw [List.take_append, List.drop_append, List.length_take, ← List.take_eq_take_min]
  rw [List.drop_eq_drop_min (l := a.take j) (i := i), List.length_take]
  rw [show min i (min j a.length) = min i a.length by omega,
    show i - min j a.length = i - a.length by omega]

private theorem subrange (s : Slice Std.U8) (i j : Std.Usize)
    (lo : i.val ≤ j.val) (hi : j.val ≤ s.val.length) :
    ∃ r, core.slice.index.SliceIndexRangeUsizeSlice.index { start := i, «end» := j } s = ok r ∧
      r.val = s.val.slice i.val j.val := by
  simp [core.slice.index.SliceIndexRangeUsizeSlice.index, lo, hi]

private theorem clamped (e i j : Std.U64) (h : i.val ≤ j.val) :
    ∃ k, core.cmp.impls.OrdU64.clamp e i j = ok k ∧
      k.val = min (max i.val e.val) j.val := by
  simp [core.cmp.impls.OrdU64.clamp, UScalar.clamp, massert, h]
  split_ifs <;> simp <;> omega

def withSplit (s : entry.stream.Stream) (cut : Nat) :=
  { s with ring := { s.ring with splitAt := cut } }

theorem ringSplit (s : entry.stream.Stream) (cut : Nat)
    (fits : s.ring.items.length ≤ Std.Usize.max) :
    ∃ a b, (withSplit s cut).ring.as_slices = ok (a, b) ∧
      a.val ++ b.val = s.ring.items ∧ a.val.length = min cut s.ring.items.length := by
  simp [withSplit, VecDeque.as_slices, fits]

private theorem readInside (s : entry.stream.Stream) (atByte e stop : Std.U64)
    (count : s.offset = ok stop) (len : s.start.val + s.ring.items.length = stop.val)
    (fits : s.ring.items.length ≤ Std.Usize.max)
    (lo : s.start.val ≤ atByte.val) (hi : atByte.val ≤ stop.val) :
    ∃ a b, s.read_slices atByte e = ok (some (a, b)) ∧
      a.val ++ b.val = (s.ring.items.drop (atByte.val - s.start.val)).take (e.val - atByte.val) ∧
      a.val.length = min (e.val - atByte.val)
        (min s.ring.splitAt s.ring.items.length - (atByte.val - s.start.val)) := by
  obtain ⟨limit, clamp, endval⟩ := clamped e atByte stop hi
  obtain ⟨i, skip, iv⟩ := readIndex s atByte lo (by omega)
  obtain ⟨j, finish, jv⟩ := readIndex s limit (by omega) (by omega)
  obtain ⟨l, r, slices, join, splitLen⟩ := ringSplit s s.ring.splitAt fits
  change s.ring.as_slices = ok (l, r) at slices
  have lengths := congrArg List.length join
  rw [List.length_append] at lengths
  obtain ⟨a, ha, av⟩ := subrange l (core.cmp.impls.OrdUsize.min i l.len)
    (core.cmp.impls.OrdUsize.min j l.len) (by simp; omega) (by simp)
  obtain ⟨b, hb, bv⟩ := subrange r (core.num.Usize.saturating_sub i l.len)
    (core.num.Usize.saturating_sub j l.len)
    (by simp [core.num.Usize.saturating_sub, satVal]; omega)
    (by simp [core.num.Usize.saturating_sub, satVal]; omega)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · simp [entry.stream.Stream.read_slices, not_lt.mpr lo, not_lt.mpr hi, count, skip,
      clamp, finish, slices, lift, ha, hb]
  · simp only [av, bv, core.num.Usize.saturating_sub, satVal, core.cmp.impls.OrdUsize.min_val,
      Slice.len_val, Slice.length]
    rw [sliceAppend l.val r.val i.val j.val (by omega), join, List.slice, iv]
    rw [List.take_eq_take_min, List.take_eq_take_min (i := e.val - atByte.val), List.length_drop]
    congr 1
    omega
  · simp only [av, List.slice, List.length_take, List.length_drop, core.cmp.impls.OrdUsize.min_val,
      Slice.len_val, Slice.length]
    omega

def beforeWrap (total capacity cut pos : Nat) :=
  min cut (min total capacity) - (pos - (total - capacity))

theorem readSlices {s c l xs ms} (r : Reachable c l xs ms s) (fits : UScalar.inBounds .U64 xs.length)
    (cut : Nat) (atByte e : Std.U64) :
    let read := (withSplit s cut).read_slices atByte e
    if atByte.val < xs.length - c.val ∨ xs.length < atByte.val then read = ok none
    else ∃ a b, read = ok (some (a, b)) ∧
      a.val ++ b.val = (xs.drop atByte.val).take (e.val - atByte.val) ∧
      a.val.length = min (e.val - atByte.val) (beforeWrap xs.length c.val cut atByte.val) := by
  obtain ⟨_, st, ring⟩ := historyBytes r
  let stop := UScalar.ofNatCore xs.length fits
  have size : stop.val = xs.length := UScalar.ofNatCore_val_eq fits
  have count : (withSplit s cut).offset = ok stop := by
    change s.offset = ok stop
    exact (byteCursors r).2.2.trans (checkedMk fits)
  have hstart : (withSplit s cut).start.val = xs.length - c.val := st
  have items : (withSplit s cut).ring.items = xs.drop (xs.length - c.val) := ring
  split
  · unfold entry.stream.Stream.read_slices
    split
    · rfl
    · rw [count, bind_ok, ite_eq_left (by scalar_tac)]
  · have len := congrArg List.length items
    rw [List.length_drop] at len
    obtain ⟨a, b, h, eq, size⟩ := readInside (withSplit s cut) atByte e stop count
      (by omega) (by scalar_tac) (by omega) (by omega)
    refine ⟨a, b, h, ?_, ?_⟩
    · rw [eq, items, List.drop_drop, hstart, Nat.add_sub_of_le (by omega)]
    · unfold beforeWrap
      change a.val.length = min (e.val - atByte.val)
        (min cut (withSplit s cut).ring.items.length - (atByte.val - (withSplit s cut).start.val)) at size
      omega

theorem recordedOrder {s c l xs ms} (r : Reachable c l xs ms s) :
    ms.Pairwise (fun a b => a.offset ≤ b.offset) ∧ ∀ m ∈ ms, m.offset ≤ xs.length := by
  induction r with
  | start => simp
  | add _ _ ih =>
    rw [List.pairwise_append]
    refine ⟨⟨ih.1, by simp, by simpa using ih.2⟩, ?_⟩
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact ih.2 m h
    · simp at h; subst m; exact le_rfl
  | append _ _ ih =>
    refine ⟨ih.1, fun m hm => ?_⟩
    rw [List.length_append]
    exact (ih.2 m hm).trans (Nat.le_add_right ..)

def earlier (start : Nat) (ms : List Recorded) :=
  ms.countP (fun m => decide (m.offset < start))

def expired (start limit : Nat) (ms : List Recorded) :=
  max (earlier start ms) (ms.length - limit)

private theorem expiredLe (start limit : Nat) (ms : List Recorded) :
    expired start limit ms ≤ ms.length :=
  max_le List.countP_le_length (Nat.sub_le ..)

private theorem earlierMono {i j : Nat} (le : i ≤ j) (ms : List Recorded) :
    earlier i ms ≤ earlier j ms := by
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  exact fun _ _ h => lt_of_lt_of_le h le

private theorem dropEarlier (ms : List Recorded)
    (order : ms.Pairwise fun a b => a.offset ≤ b.offset) (start skip : Nat) :
    (ms.drop skip).dropWhile (fun m => decide (m.offset < start)) =
      ms.drop (max skip (earlier start ms)) := by
  induction ms generalizing skip with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨later, rest⟩ := List.pairwise_cons.mp order
    by_cases h : m.offset < start
    · have n : earlier start (m :: ms) = earlier start ms + 1 := by simp [earlier, h]
      rw [n]
      cases skip with
      | zero => simpa [h] using ih rest 0
      | succ k =>
        rw [List.drop_succ_cons, ih rest, show max (k + 1) (earlier start ms + 1) =
          max k (earlier start ms) + 1 by omega, List.drop_succ_cons]
    · have n : earlier start ms = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        simp
        exact le_trans (Nat.le_of_not_gt h) (later x hx)
      have none : earlier start (m :: ms) = 0 := by simpa [earlier, h] using n
      rw [none, max_eq_left (Nat.zero_le _)]
      cases skip with
      | zero => simp [h]
      | succ k => rw [List.drop_succ_cons, ih rest, n, max_eq_left (Nat.zero_le _)]

theorem historyMarkers {s c l xs ms} (r : Reachable c l xs ms s) :
    s.max_markers = l ∧ s.latest_seq.val = ms.length ∧
    s.markers.items.map record = ms.drop (expired (xs.length - c.val) l.val ms) := by
  induction r with
  | start h =>
    simp [entry.stream.Stream.new, VecDequeTGlobal.new] at h
    subst_vars
    simp
  | @add xs ms s t k prev h ih =>
    obtain ⟨limit, seq, pos, offset, items⟩ := addMarkers (historyGood prev).2 h
    rw [(byteCursors prev).2.2] at offset
    have val := UScalar.tryMk_eq .U64 xs.length
    rw [offset, Result.match.ok] at val
    rw [ih.2.1] at seq
    refine ⟨limit.trans ih.1, by simpa using seq, ?_⟩
    let start := xs.length - c.val
    let x : Recorded := ⟨ms.length + 1, xs.length, k⟩
    have newRecord : record ⟨t.latest_seq, pos, k⟩ = x := by simp [record, x, seq, val.1]
    have old : earlier start (ms ++ [x]) = earlier start ms := by
      simp [earlier, x, start, Nat.not_lt.mpr (Nat.sub_le xs.length c.val)]
    rw [items, newest, List.map_drop, List.map_append, List.map_singleton, newRecord,
      ih.2.2, ← List.drop_append_of_le_length (expiredLe ..), List.drop_drop,
      List.length_append, ← List.length_map (f := record), ih.2.2, List.length_drop, ih.1]
    apply congrArg (fun n => (ms ++ [x]).drop n)
    unfold expired
    rw [old, List.length_append, List.length_singleton, List.length_singleton]
    have bound : earlier start ms ≤ ms.length := List.countP_le_length
    unfold start at *
    omega
  | @append xs ms s t b prev h ih =>
    obtain ⟨limit, latest, items⟩ := appendMarkers h
    refine ⟨limit.trans ih.1, by rw [latest, ih.2.1], ?_⟩
    have cut := (byteCursors (Reachable.append prev h)).2.1
    rw [items]
    change (s.markers.items.dropWhile
      ((fun m : Recorded => decide (m.offset < t.start.val)) ∘ record)).map record = _
    rw [← List.dropWhile_map, ih.2.2, dropEarlier ms (recordedOrder prev).1, cut]
    have le := earlierMono (show xs.length - c.val ≤ (xs ++ b.val).length - c.val by
      rw [List.length_append]; omega) ms
    congr 1
    unfold expired
    omega

theorem latestSequence {s c l xs ms} (r : Reachable c l xs ms s) :
    ∃ n, entry.stream.Stream.impl.latest_seq s = ok n ∧ n.val = ms.length :=
  ⟨s.latest_seq, rfl, (historyMarkers r).2.1⟩

def OrderedOffsets (ms : List Marker) := ms.Pairwise fun a b => a.offset.val ≤ b.offset.val

theorem markerOrder {s c l xs ms} (r : Reachable c l xs ms s) :
    OrderedOffsets s.markers.items ∧ ∀ m ∈ s.markers.items, m.offset.val ≤ xs.length := by
  obtain ⟨order, bound⟩ := recordedOrder r
  have kept := (historyMarkers r).2.2
  have sub : (s.markers.items.map record).Sublist ms := kept ▸ List.drop_sublist _ _
  have sorted := order.sublist sub
  rw [List.pairwise_map] at sorted
  refine ⟨sorted, ?_⟩
  intro m hm
  exact bound (record m) (sub.subset (List.mem_map_of_mem hm))

theorem seqPredicate (b : Std.U64) (m : Marker) :
    entry.stream.Stream.seq_at.closure.Insts.CoreOpsFunctionFnMutTupleShared1MarkerBool.call_mut b m =
      ok (decide (m.offset.val ≤ b.val), b) := by
  simp [entry.stream.Stream.seq_at.closure.Insts.CoreOpsFunctionFnMutTupleShared1MarkerBool.call_mut]

private theorem partitionThrough (ms : List Marker) (order : OrderedOffsets ms) (b : Std.U64) :
    VecDeque.partitionSize (fun m => ok (decide (m.offset.val ≤ b.val))) ms =
      ok (ms.filter (fun m => decide (m.offset.val ≤ b.val))).length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨later, rest⟩ := List.pairwise_cons.mp order
    by_cases h : m.offset.val ≤ b.val
    · simp [VecDeque.partitionSize, ih rest, h]
    · have empty : ms.filter (fun n => decide (n.offset.val ≤ b.val)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro n hn
        simp
        exact lt_of_lt_of_le (Nat.lt_of_not_ge h) (later n hn)
      simp [VecDeque.partitionSize, ih rest, h, empty]

theorem markerCap (i : Std.U64) :
    ∃ j, entry.proto.limits.cap i = ok j ∧ j.val = min i.val Std.Usize.max := by
  simp only [entry.proto.limits.cap, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    core.num.tryFromUScalar]
  split
  · rename_i fits
    have value := UScalar.cast_inBounds_spec .Usize i fits
    simp only [lift, WP.spec_ok] at value
    rw [UScalar.max_USize_eq] at fits
    simp [core.result.Result.unwrap_or, value, min_eq_left fits]
  · rename_i big
    rw [UScalar.max_USize_eq] at big
    simp [core.result.Result.unwrap_or, core.num.Usize.MAX, UScalar.ofNatCore_val_eq,
      min_eq_right (Nat.le_of_not_ge big)]

theorem capV2 (i : Std.U64) :
    ∃ n, entry.proto.limits.cap i = ok n ∧ n.val = V2.cap i.val Std.Usize.max :=
  markerCap i

theorem chainFilter {n : Nat} {ms : List Marker} (g : Chain n ms) (a : Nat) :
    ms.drop (ms.length - (n - a)) = ms.filter (fun m => decide (a < m.seq.val)) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [Chain] at g
    rw [List.length_cons]
    by_cases h : a < m.seq.val
    · have skip : ms.length + 1 - (n - a) = 0 := by omega
      have rest : ms.length - (n - a) = 0 := by omega
      have all := ih g.2
      rw [rest, List.drop_zero] at all
      simp [skip, h, ← all]
    · have skip : ms.length + 1 - (n - a) = ms.length - (n - a) + 1 := by omega
      simp [skip, h, ih g.2]

private theorem markerLen {s c l xs ms} (r : Reachable c l xs ms s) :
    ∃ len, s.markers.len = ok len ∧ len.val = s.markers.items.length := by
  have fits : UScalar.inBounds .Usize s.markers.items.length :=
    lt_of_le_of_lt (historyGood r).2 s.max_markers.hBounds
  exact ⟨_, checkedMk fits, UScalar.ofNatCore_val_eq fits⟩

theorem markersAfter {s c l xs ms} (r : Reachable c l xs ms s) (a : Std.U64) :
    s.markers_after a = ok (s.markers.items.filter (fun m => decide (a.val < m.seq.val))) := by
  obtain ⟨len, size, count⟩ := markerLen r
  obtain ⟨cap, okCap, val⟩ := markerCap (UScalar.saturating_sub s.latest_seq a)
  simp only [entry.stream.Stream.markers_after, lift, bind_ok, okCap, size, VecDeque.range,
    core.num.Usize.saturating_sub, count, val, core.num.U64.saturating_sub, satVal,
    Nat.sub_le, ↓reduceIte]
  rw [← chainFilter (historyGood r).1]
  have limit : s.markers.items.length ≤ Std.Usize.max := by scalar_tac
  rw [show s.markers.items.length - min (s.latest_seq.val - a.val) Std.Usize.max =
    s.markers.items.length - (s.latest_seq.val - a.val) by omega]

theorem seqAt {s c l xs ms} (r : Reachable c l xs ms s) (b : Std.U64) :
    ∃ n, s.seq_at b = ok n ∧ n.val = s.latest_seq.val - s.markers.items.length +
      (s.markers.items.filter (fun m => decide (m.offset.val ≤ b.val))).length := by
  obtain ⟨len, size, count⟩ := markerLen r
  have bound : s.markers.items.length ≤ s.latest_seq.val := by
    obtain ⟨_, latest, kept⟩ := historyMarkers r
    rw [latest, ← List.length_map (f := record), kept, List.length_drop]
    exact Nat.sub_le ..
  let hits := (s.markers.items.filter (fun m => decide (m.offset.val ≤ b.val))).length
  have limit : hits ≤ len.val := by rw [count]; exact List.length_filter_le ..
  have fits : UScalar.inBounds .Usize hits := lt_of_le_of_lt limit len.hBounds
  let first := UScalar.ofNatCore hits fits
  have firstVal : first.val = hits := UScalar.ofNatCore_val_eq fits
  obtain ⟨later, diff, val⟩ := checkedDiff len first (by omega)
  obtain ⟨n, seq, seqVal⟩ := checkedDiff s.latest_seq (UScalar.cast .U64 later) (by rw [castVal]; omega)
  refine ⟨n, ?_, ?_⟩
  · simp only [entry.stream.Stream.seq_at, VecDeque.partition_point,
      seqPredicate, bind_tc_eq, bind_ok, partitionThrough _ (markerOrder r).1, size]
    rw [checkedMk fits, bind_ok, diff, bind_ok, lift, bind_ok, seq]
  · rw [castVal] at seqVal
    change n.val = s.latest_seq.val - s.markers.items.length + hits
    omega

theorem replayMarkers {s c l xs ms} (r : Reachable c l xs ms s) (a : Std.U64)
    (valid : a.val ≤ ms.length) :
    let lost := expired (xs.length - c.val) l.val ms
    s.markers_retained_after a = ok (decide (lost ≤ a.val)) ∧
    ∃ rest, s.markers_after a = ok rest ∧ rest.map record = ms.drop (max a.val lost) ∧
      (a.val < lost → rest.length < (ms.drop a.val).length) := by
  obtain ⟨_, latest, kept⟩ := historyMarkers r
  have count := congrArg List.length kept
  rw [List.length_map, List.length_drop] at count
  have bound := expiredLe (xs.length - c.val) l.val ms
  dsimp only
  rw [retained r, markersAfter r, ← chainFilter (historyGood r).1, latest, count]
  constructor
  · have same : ms.length - a.val ≤ ms.length - expired (xs.length - c.val) l.val ms ↔
        expired (xs.length - c.val) l.val ms ≤ a.val := by omega
    simp only [same]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [List.map_drop, kept, List.drop_drop]
    congr 1
    omega
  · intro h
    rw [List.length_drop, count, List.length_drop]
    omega

def Complete (s : entry.stream.Stream) (xs : List Std.U8) (ms : List Recorded)
    (b a stop : Std.U64) :=
  ∃ left right rest, s.read_slices b stop = ok (some (left, right)) ∧
    left.val ++ right.val = xs.drop b.val ∧
    s.markers_after a = ok rest ∧ rest.map record = ms.drop a.val

theorem replayComplete {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (b a : Std.U64)
    (valid : a.val ≤ ms.length) :
    let stream := withSplit s cut
    ∃ first stop kept, stream.retained_start = ok first ∧ stream.offset = ok stop ∧
      stream.markers_retained_after a = ok kept ∧
      first.val = xs.length - c.val ∧ stop.val = xs.length ∧
      (kept = true ↔ expired (xs.length - c.val) l.val ms ≤ a.val) ∧
      ((first.val ≤ b.val ∧ b.val ≤ stop.val ∧ kept = true) ↔ Complete stream xs ms b a stop) := by
  obtain ⟨start, first, endPos⟩ := byteCursors r
  let stop := UScalar.ofNatCore xs.length fits
  have total : stop.val = xs.length := UScalar.ofNatCore_val_eq fits
  obtain ⟨kept, rest, next, records, short⟩ := replayMarkers r a valid
  let lost := expired (xs.length - c.val) l.val ms
  refine ⟨s.start, stop, decide (lost ≤ a.val), start,
    endPos.trans (checkedMk fits), kept, first, total, decide_eq_true_iff, ?_⟩
  have read := readSlices r fits cut b stop
  dsimp only at read ⊢
  rw [first, total, decide_eq_true_iff]
  change (withSplit s cut).markers_after a = ok rest at next
  constructor
  · rintro ⟨lo, hi, pass⟩
    rw [ite_eq_right (by omega)] at read
    obtain ⟨left, right, bytes, parts, _⟩ := read
    refine ⟨left, right, rest, bytes, ?_, next, ?_⟩
    · rw [parts, total, ← List.length_drop, List.take_length]
    · rw [records, max_eq_left pass]
  · rintro ⟨left, right, more, bytes, _, markers, same⟩
    rw [bytes] at read
    split at read
    · simp at read
    · have eq := ok_injective (next.symm.trans markers)
      subst more
      have len := congrArg List.length same
      rw [List.length_map] at len
      by_cases pass : lost ≤ a.val
      · omega
      · exact False.elim ((Nat.ne_of_lt (short (Nat.lt_of_not_ge pass))) len)

theorem constructSuccess (c l : Std.Usize) : ∃ s, entry.stream.Stream.new c l = ok s := by
  simp [entry.stream.Stream.new, VecDequeTGlobal.new]

theorem checkedSum {ty n} (x y : UScalar ty) (fits : UScalar.inBounds ty n)
    (sum : x.val + y.val = n) : ∃ z, x + y = ok z ∧ z.val = n := by
  subst n
  exact ⟨_, (checkedAdd x y).trans (checkedMk fits), UScalar.ofNatCore_val_eq fits⟩

theorem appendSuccess {s c l xs ms} (r : Reachable c l xs ms s) (b : Slice Std.U8)
    (total : UScalar.inBounds .U64 (xs.length + b.val.length))
    (room : UScalar.inBounds .Usize (min xs.length c.val + b.val.length)) :
    ∃ t, s.append b = ok t := by
  obtain ⟨_, start, ring⟩ := historyBytes r
  have size : s.ring.items.length = min xs.length c.val := by
    rw [ring, List.length_drop]; omega
  have fits : UScalar.inBounds .Usize s.ring.items.length := by
    unfold UScalar.inBounds at room ⊢; omega
  let n := UScalar.ofNatCore _ fits
  have nv : n.val = s.ring.items.length := UScalar.ofNatCore_val_eq fits
  let keep := core.cmp.impls.OrdUsize.min b.len s.max_ring
  have kept : keep.val = min b.len.val s.max_ring.val := core.cmp.impls.OrdUsize.min_val ..
  obtain ⟨space, hs, _⟩ := checkedDiff s.max_ring keep (by omega)
  let drop := core.num.Usize.saturating_sub n space
  have drain : drop.val ≤ s.ring.items.length := by
    rw [← nv]; exact le_trans (satVal n space).le (Nat.sub_le ..)
  have len : b.len.val = b.val.length := by simp
  obtain ⟨sum, ha, val⟩ := checkedSum drop b.len (by unfold UScalar.inBounds at room ⊢; omega) rfl
  obtain ⟨delta, hd, dv⟩ := checkedDiff sum keep (by omega)
  obtain ⟨next, hn, _⟩ := checkedSum s.start (UScalar.cast .U64 delta) (by
    rw [castVal]; unfold UScalar.inBounds at total ⊢; omega) rfl
  obtain ⟨skip, hk, sk⟩ := checkedDiff b.len keep (by omega)
  have index : skip.val ≤ b.val.length := by omega
  dsimp only [drop, n, keep] at hs drain ha hd hk
  simp only [entry.stream.Stream.append, lift, bind_ok, VecDeque.len, checkedMk fits, hs,
    VecDeque.drain, drain, ↓reduceIte, ha, hd, hn, hk, Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, index,
    VecDeque.Insts.CoreIterTraitsCollectExtendSharedAT.extend]
  simp [evictExact next s.markers.items s.markers.splitAt]

theorem markerSuccess {s c l xs ms} (r : Reachable c l xs ms s) (k : MarkerKind)
    (total : UScalar.inBounds .U64 xs.length)
    (seq : UScalar.inBounds .U64 (ms.length + 1))
    (room : UScalar.inBounds .Usize (ms.length - expired (xs.length - c.val) l.val ms + 1)) :
    ∃ t, s.add_marker k = ok t := by
  obtain ⟨_, latest, records⟩ := historyMarkers r
  obtain ⟨i, hi, _⟩ := checkedSum s.latest_seq (1#u64) (by rw [latest]; exact seq) rfl
  have count : ({ s with latest_seq := i } : entry.stream.Stream).offset =
      UScalar.tryMk .U64 xs.length := (byteCursors r).2.2
  have fits : UScalar.inBounds .Usize (s.markers.items.length + 1) := by
    rw [← List.length_map (f := record), records, List.length_drop]
    exact room
  simp only [entry.stream.Stream.add_marker, hi, bind_ok, count, checkedMk total,
    VecDeque.push_back, VecDeque.len, List.length_append, List.length_singleton, checkedMk fits]
  split <;> simp [VecDeque.pop_front]

theorem ownedRead {s c l xs ms} (r : Reachable c l xs ms s) (fits : UScalar.inBounds .U64 xs.length)
    (cut : Nat) (atByte e : Std.U64) :
    let read := (withSplit s cut).read atByte e
    if atByte.val < xs.length - c.val ∨ xs.length < atByte.val then read = ok none
    else ∃ v, read = ok (some v) ∧ v.val = (xs.drop atByte.val).take (e.val - atByte.val) := by
  have slices := readSlices r fits cut atByte e
  split at slices
  · rw [ite_eq_left (by assumption), entry.stream.Stream.read, slices]
    simp [lift, entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  · rw [ite_eq_right (by assumption)]
    obtain ⟨a, b, read, join, _⟩ := slices
    have size : a.val.length + b.val.length ≤ Std.Usize.max := by
      rw [← List.length_append, join, List.length_take, List.length_drop]
      scalar_tac
    rw [entry.stream.Stream.read, read]
    simp [entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift, alloc.slice.Slice.concat,
      Slice.Insts.AllocSliceConcatTVec.concat, cloneBytes,
      Shared0T.Insts.CoreBorrowBorrow.borrow, pure_tc_eq, size, alloc.vec.Vec.val, alloc.vec.Vec.from]
    exact join

theorem byteBefore {s c l xs ms} (r : Reachable c l xs ms s)
    (cut : Nat) (p : Std.U64) (lo : xs.length - c.val ≤ p.val) (hi : p.val ≤ xs.length) :
    (withSplit s cut).byte_before p =
      ok (if p.val = xs.length - c.val then none else xs[p.val - 1]?) := by
  obtain ⟨_, st, ring⟩ := historyBytes r
  change (withSplit s cut).start.val = xs.length - c.val at st
  obtain ⟨i, idx, iv⟩ := readIndex (withSplit s cut) p (by rwa [st]) (by rw [st]; scalar_tac)
  rw [st] at iv
  rw [entry.stream.Stream.byte_before, idx, bind_ok]
  have sub := Usize.checked_sub_bv_spec i (1#usize)
  cases eq : Usize.checked_sub i (1#usize) with
  | none =>
    simp [eq] at sub
    rw [ite_eq_left (by omega)]
    simp [lift, entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some j =>
    simp [eq] at sub
    rw [ite_eq_right (by omega)]
    simp [lift, entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      VecDeque.get, core.option.OptionShared0T.copied, withSplit]
    rw [ring, List.getElem?_drop, show xs.length - c.val + j.val = p.val - 1 by omega]

section Witnesses

private theorem threeFits : 3 < 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

private theorem twoFits : 2 < 2 ^ System.Platform.numBits := lt_trans (by decide : 2 < 3) threeFits

private theorem zeroVal : (⟨BitVec.ofNat System.Platform.numBits 0⟩ : Std.Usize).val = 0 := by simp [UScalar.val]

private theorem checkedSub {ty} (x y : UScalar ty) : x - y = UScalar.sub x y := rfl

attribute [local simp] entry.stream.Stream.new VecDequeTGlobal.new entry.stream.Stream.add_marker
  entry.stream.Stream.offset VecDeque.len VecDeque.push_back checkedAdd UScalar.tryMk UScalar.tryMkOpt
  Result.ofOption lift twoFits

attribute [local simp] entry.stream.Stream.append core.cmp.impls.OrdUsize.min checkedSub UScalar.sub
  core.num.Usize.saturating_sub UScalar.saturating_sub VecDeque.drain
  core.slice.index.SliceIndexRangeFromUsizeSlice.index
  VecDeque.Insts.CoreIterTraitsCollectExtendSharedAT.extend evictExact surviving zeroVal

theorem byteWitness :
    (∃ s t, entry.stream.Stream.new (0#usize) (1#usize) = ok s ∧
      s.append (Slice.from [65#u8] (by scalar_tac)) = ok t ∧ t.ring.items = [] ∧
      t.retained_start = ok (1#u64) ∧ t.offset = ok (1#u64)) ∧
    (∃ s t u v, entry.stream.Stream.new (1#usize) (1#usize) = ok s ∧
      s.append (Slice.from [64#u8] (by scalar_tac)) = ok t ∧
      t.append (Slice.from [65#u8, 66#u8] (by scalar_tac)) = ok u ∧
      u.add_marker (.Resized (80#u16) (24#u16)) = ok v ∧
      v.ring.items = [66#u8] ∧ v.retained_start = ok (2#u64) ∧ v.offset = ok (3#u64) ∧
      v.markers.items.map (fun m => m.offset.val) = [3]) := by
  have one : (⟨BitVec.ofNat System.Platform.numBits 1⟩ : Std.Usize).val = 1 := by simp [UScalar.val]
  have two : (⟨BitVec.ofNat System.Platform.numBits 2⟩ : Std.Usize).val = 2 := by
    simp [UScalar.val, Nat.mod_eq_of_lt twoFits]
  simp [entry.stream.Stream.retained_start, NeZero.ne System.Platform.numBits,
    threeFits, one, two, UScalar.ofNatCore_bv]

theorem resizeWitness :
    ∃ s t u, entry.stream.Stream.new (1#usize) (1#usize) = ok s ∧
      s.add_marker (.Resized (80#u16) (24#u16)) = ok t ∧
      t.append (Slice.from [65#u8] (by scalar_tac)) = ok u ∧
      u.markers.items.map (fun m => m.offset.val) = [u.start.val] ∧
      u.markers_retained_after (0#u64) = ok true := by
  simp [NeZero.ne System.Platform.numBits,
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
  simp [VecDeque.pop_front, NeZero.ne System.Platform.numBits]

private theorem val64 (n : Nat) : (⟨BitVec.ofNat 64 n⟩ : Std.U64).val = n % (2 ^ 64) := by simp [UScalar.val]
private theorem valSize (n : Nat) : (⟨BitVec.ofNat System.Platform.numBits n⟩ : Std.Usize).val =
    n % (2 ^ System.Platform.numBits) := by simp [UScalar.val]
private theorem twoBytes : 2 ≤ Std.Usize.max := by scalar_tac
private theorem oneByte : 1 ≤ Std.Usize.max := le_trans (by decide : 1 ≤ 2) twoBytes

theorem readWitness :
    ∃ s t a b, entry.stream.Stream.new (2#usize) (0#usize) = ok s ∧
      s.append (Slice.from [65#u8, 66#u8] (by scalar_tac)) = ok t ∧
      (withSplit t 1).read_slices (0#u64) (2#u64) = ok (some (a, b)) ∧
      a.val = [65#u8] ∧ b.val = [66#u8] ∧
      (withSplit t 1).read_slices (3#u64) (3#u64) = ok none ∧
      ∃ l r, (withSplit t 1).read_slices (1#u64) (0#u64) = ok (some (l, r)) ∧
        l.val ++ r.val = [] := by
  simp [withSplit, entry.stream.Stream.read_slices, entry.stream.Stream.index,
    core.cmp.impls.OrdU64.clamp, UScalar.clamp, massert,
    VecDeque.as_slices, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar,
    core.result.Result.expect, List.slice, UScalar.max_USize_eq, twoBytes, oneByte, val64, valSize]

theorem cursorWitness :
    ∃ s t u v w, entry.stream.Stream.new (2#usize) (2#usize) = ok s ∧
      s.add_marker (.Resized (80#u16) (24#u16)) = ok t ∧
      t.append (Slice.from [65#u8, 66#u8] (by scalar_tac)) = ok u ∧
      u.add_marker (.Resized (90#u16) (24#u16)) = ok v ∧
      v.add_marker (.Resized (100#u16) (24#u16)) = ok w ∧
      w.seq_at (1#u64) = ok (1#u64) ∧ w.seq_at (2#u64) = ok (3#u64) ∧
      w.markers_after (1#u64) = ok [
        ⟨2#u64, 2#u64, .Resized (90#u16) (24#u16)⟩,
        ⟨3#u64, 2#u64, .Resized (100#u16) (24#u16)⟩] ∧
      w.markers_after (2#u64) = ok [⟨3#u64, 2#u64, .Resized (100#u16) (24#u16)⟩] ∧
      w.markers_after (3#u64) = ok [] := by
  simp [entry.stream.Stream.seq_at, entry.stream.Stream.markers_after,
    VecDeque.partition_point, VecDeque.partitionSize, seqPredicate, bind_tc_eq,
    entry.proto.limits.cap, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    core.num.tryFromUScalar, core.result.Result.unwrap_or, VecDeque.range, VecDeque.pop_front,
    core.num.U64.saturating_sub, List.dropWhile, threeFits, UScalar.max_USize_eq, twoBytes, oneByte,
    val64, valSize, NeZero.ne System.Platform.numBits, Nat.mod_eq_of_lt twoFits]
  exact ⟨rfl, rfl⟩

private def tied : List Recorded :=
  [⟨1, 1, .Resized (80#u16) (24#u16)⟩, ⟨2, 1, .Resized (90#u16) (24#u16)⟩]

private theorem tiedHistory (l : Std.Usize) (limit : l.val = 1 ∨ l.val = 2) :
    ∃ s, Reachable (1#usize) l [65#u8, 66#u8] tied s := by
  have run : ∃ s t u v w, entry.stream.Stream.new (1#usize) l = ok s ∧
      s.append (Slice.from [65#u8] (by scalar_tac)) = ok t ∧
      t.add_marker (.Resized (80#u16) (24#u16)) = ok u ∧
      u.add_marker (.Resized (90#u16) (24#u16)) = ok v ∧
      v.append (Slice.from [66#u8] (by scalar_tac)) = ok w := by
    rcases limit with h | h <;>
      simp [h, VecDeque.pop_front, List.dropWhile, valSize, NeZero.ne System.Platform.numBits]
  obtain ⟨s, t, u, v, w, init, first, left, right, last⟩ := run
  exact ⟨w, Reachable.append (.add (.add (.append (.start init) first) left) right) last⟩

theorem replayWitness :
    ∃ s, Reachable (1#usize) (1#usize) [65#u8, 66#u8] tied s ∧
      Complete (withSplit s 0) [65#u8, 66#u8] tied (1#u64) (1#u64) (2#u64) ∧
      s.markers_retained_after (0#u64) = ok false ∧
      ¬Complete (withSplit s 0) [65#u8, 66#u8] tied (1#u64) (0#u64) (2#u64) := by
  obtain ⟨s, r⟩ := tiedHistory (1#usize) (by simp)
  have check := replayComplete r (by simp [UScalar.inBounds]) 0 (1#u64)
  refine ⟨s, r, ?_⟩
  obtain ⟨_, n, _, _, _, _, lo, hi, pass, good⟩ := check (1#u64) (by simp [tied])
  obtain ⟨_, n', _, _, _, no, lo', hi', reject, gap⟩ := check (0#u64) (by simp)
  simp [expired, earlier, tied] at lo hi pass lo' hi' reject
  rw [show n = 2#u64 by scalar_tac, lo, pass] at good
  rw [show n' = 2#u64 by scalar_tac, lo', reject] at gap
  rw [reject] at no
  exact ⟨good.mp (by simp), no, fun bad => by simpa using gap.mpr bad⟩

theorem missingByteWitness :
    ∃ s, Reachable (1#usize) (2#usize) [65#u8, 66#u8] tied s ∧
      s.markers_retained_after (0#u64) = ok true ∧
      ¬Complete (withSplit s 0) [65#u8, 66#u8] tied (0#u64) (0#u64) (2#u64) := by
  obtain ⟨s, r⟩ := tiedHistory (2#usize) (by simp)
  obtain ⟨_, n, _, _, _, ok, lo, hi, pass, gap⟩ :=
    replayComplete r (by simp [UScalar.inBounds]) 0 (0#u64) (0#u64) (by simp)
  simp [expired, earlier, tied] at lo hi pass
  rw [pass] at ok
  rw [show n = 2#u64 by scalar_tac, lo] at gap
  exact ⟨s, r, ok, fun bad => by simpa using gap.mpr bad⟩

namespace FrameExample

def bytes : List Std.U8 :=
  [97#u8, 98#u8, 99#u8, 100#u8, 101#u8, 102#u8, 103#u8, 104#u8, 105#u8, 106#u8, 107#u8, 108#u8, 109#u8]

def resizes : List Marker :=
  [⟨1#u64, 5#u64, .Resized (80#u16) (24#u16)⟩, ⟨2#u64, 5#u64, .Resized (90#u16) (24#u16)⟩]

def third : Marker := ⟨3#u64, 10#u64, .Resized (100#u16) (24#u16)⟩
def last : Marker := ⟨4#u64, 13#u64, .Exited (.Code (7#i32))⟩

def markers := (resizes ++ [third, last]).map record

theorem history : ∃ s, Reachable (8#usize) (4#usize) bytes markers s := by
  have run : ∃ s t u v w x y z, entry.stream.Stream.new (8#usize) (4#usize) = ok s ∧
      s.append (Slice.from [97#u8, 98#u8, 99#u8, 100#u8, 101#u8] (by scalar_tac)) = ok t ∧
      t.add_marker (.Resized (80#u16) (24#u16)) = ok u ∧
      u.add_marker (.Resized (90#u16) (24#u16)) = ok v ∧
      v.append (Slice.from [102#u8, 103#u8, 104#u8, 105#u8, 106#u8] (by scalar_tac)) = ok w ∧
      w.add_marker (.Resized (100#u16) (24#u16)) = ok x ∧
      x.append (Slice.from [107#u8, 108#u8, 109#u8] (by scalar_tac)) = ok y ∧
      y.add_marker (.Exited (.Code (7#i32))) = ok z := by
    have n : 8 < 2 ^ System.Platform.numBits := by scalar_tac
    simp [VecDeque.pop_front, List.dropWhile, valSize,
      Nat.mod_eq_of_lt twoFits, Nat.mod_eq_of_lt threeFits,
      show 7 < 2 ^ System.Platform.numBits by omega,
      show 5 < 2 ^ System.Platform.numBits by omega,
      n, Nat.mod_eq_of_lt (show 5 < 2 ^ System.Platform.numBits by omega),
      show 4 < 2 ^ System.Platform.numBits by omega,
      show 6 < 2 ^ System.Platform.numBits by omega, threeFits, NeZero.ne System.Platform.numBits]
  obtain ⟨s, t, u, v, w, x, y, z, init, a, b, c, d, e, f, g⟩ := run
  exact ⟨z, Reachable.add (.append (.add (.append (.add (.add (.append (.start init) a) b) c) d) e) f) g⟩

end FrameExample

end Witnesses

theorem copyWitness :
    ∃ s v, Reachable (8#usize) (4#usize) FrameExample.bytes FrameExample.markers s ∧
      (withSplit s 3).read (5#u64) (10#u64) = ok (some v) ∧
      v.val = [102#u8, 103#u8, 104#u8, 105#u8, 106#u8] ∧
      (withSplit s 3).read (4#u64) (10#u64) = ok none := by
  obtain ⟨s, r⟩ := FrameExample.history
  have fits : UScalar.inBounds .U64 FrameExample.bytes.length := by simp [FrameExample.bytes, UScalar.inBounds]
  have read := ownedRead r fits 3 (5#u64) (10#u64)
  have missing := ownedRead r fits 3 (4#u64) (10#u64)
  simp [FrameExample.bytes] at read missing
  obtain ⟨v, h, vs⟩ := read
  exact ⟨s, v, r, h, vs, missing⟩

theorem pageWitness :
    ∃ s t u, entry.stream.Stream.new (2#usize) (0#usize) = ok s ∧
      s.append (Slice.from [65#u8, 13#u8, 10#u8] (by scalar_tac)) = ok t ∧
      t.add_marker (.Resized (80#u16) (24#u16)) = ok u ∧
      u.byte_before (1#u64) = ok none ∧
      u.byte_before (2#u64) = ok (some (13#u8)) ∧
      u.byte_before (3#u64) = ok (some (10#u8)) := by
  obtain ⟨s, start⟩ := constructSuccess (2#usize) (0#usize)
  obtain ⟨t, write⟩ := appendSuccess (.start start)
    (Slice.from [65#u8, 13#u8, 10#u8] (by scalar_tac)) (by simp [UScalar.inBounds]) (by scalar_tac)
  have r := Reachable.append (.start start) write
  obtain ⟨u, marker⟩ := markerSuccess r (.Resized (80#u16) (24#u16))
    (by simp [UScalar.inBounds]) (by simp [UScalar.inBounds]) (by scalar_tac)
  have read := byteBefore (r.add marker) u.ring.splitAt
  exact ⟨s, t, u, start, write, marker, read (1#u64) (by simp) (by simp),
    read (2#u64) (by simp) (by simp), read (3#u64) (by simp) (by simp)⟩

theorem filterOk {T : Type} (rs : List T) (p : T → Bool) :
    rs.filterM (fun r => ok (p r)) = ok (rs.filter p) := by
  have aux (acc : List T) :
      List.filterAuxM (fun r => ok (p r)) rs acc = ok ((rs.filter p).reverse ++ acc) := by
    induction rs generalizing acc with
    | nil => rfl
    | cons r rs ih => cases h : p r <;> simp [h, ih]
  simp only [List.filterM, aux, List.append_nil, bind_tc_eq, bind_ok, List.reverse_reverse]
  rfl
