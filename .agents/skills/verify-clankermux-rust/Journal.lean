import Proof
open Aeneas Aeneas.Std Result entry entry.journal
open alloc.collections.vec_deque
namespace Journal

abbrev Frame := alloc.vec.Vec Std.U8
abbrev Item := Std.U64 × Frame
abbrev Queue := VecDeque Item alloc.alloc.Global

def total (xs : List Frame) : Nat := (xs.map (fun b => b.val.length)).sum

def fits (l : entry.proto.limits.Limits) (xs : List Frame) : Prop :=
  xs.length ≤ l.events.val ∧ total xs ≤ 2 * l.max_frame.val

def least (l : entry.proto.limits.Limits) (xs : List Frame) (d : Nat) : Prop :=
  d ≤ xs.length ∧ ∀ k, fits l (xs.drop k) ↔ d ≤ k

def numbered (xs : List Item) (d : Nat) : Prop :=
  ∀ i : Nat, ∀ h : i < xs.length, xs[i].1.val = d + i + 1

structure Valid (l : entry.proto.limits.Limits) (xs : List Frame) (d : Nat) (s : State) : Prop where
  seq : s.seq.val = xs.length
  exactBytes : s.retained_bytes.val = total (xs.drop d)
  frames : s.retained.items.map Prod.snd = xs.drop d
  numbers : numbered s.retained.items d
  minimal : least l xs d

private theorem evictStep (l : entry.proto.limits.Limits) (q : Queue) (i : Std.Usize)
    (size : i.val = total (q.items.map Prod.snd)) (count : q.items.length ≤ Std.Usize.max)
    (room : 2 * l.max_frame.val ≤ Std.U64.max) :
    (fits l (q.items.map Prod.snd) ∧ Registry.emit_loop.body l q i = ok (ControlFlow.done (q, i))) ∨
    (¬ fits l (q.items.map Prod.snd) ∧ ∃ j : Std.Usize, j.val = total (q.items.tail.map Prod.snd) ∧
       Registry.emit_loop.body l q i = ok (ControlFlow.cont (⟨q.items.tail, q.splitAt⟩, j))) := by
  have bound : UScalar.inBounds .U64 (2 * l.max_frame.val) := by scalar_tac
  have product : RETAINED_FRAMES * l.max_frame = ok (UScalar.ofNatCore (ty := .U64) _ bound) := by
    unfold RETAINED_FRAMES
    exact checkedMk bound
  have fitsLen : UScalar.inBounds .Usize q.items.length := by scalar_tac
  by_cases enough : fits l (q.items.map Prod.snd)
  · refine .inl ⟨enough, ?_⟩
    simp only [fits, List.length_map, ← size] at enough
    simp [Registry.emit_loop.body, VecDeque.len, checkedMk fitsLen, lift, product,
      not_lt.mpr enough.1, not_lt.mpr enough.2]
  refine .inr ⟨enough, ?_⟩
  cases h : q.items with
  | nil => simp [h, fits, total] at enough
  | cons p xs =>
    obtain ⟨seq, bytes⟩ := p
    have sum : i.val = (alloc.vec.Vec.len bytes).val + total (xs.map Prod.snd) := by
      rw [size, h]
      simp [total]
    obtain ⟨j, diff, val⟩ := checkedDiff i (alloc.vec.Vec.len bytes) (by omega)
    refine ⟨j, by rw [List.tail_cons]; omega, ?_⟩
    simp only [fits, List.length_map, ← size] at enough
    simp [Registry.emit_loop.body, VecDeque.len, checkedMk fitsLen, lift, product]
    unfold alloc.vec.Vec.len at diff
    split_ifs <;> first | omega | simp [VecDeque.pop_front, h, diff]

private theorem leastZero (l : entry.proto.limits.Limits) (xs : List Frame) (h : fits l xs) :
    least l xs 0 := by
  refine ⟨Nat.zero_le _, fun k => iff_of_true ⟨?_, ?_⟩ (Nat.zero_le k)⟩
  · rw [List.length_drop]
    exact (Nat.sub_le ..).trans h.1
  · have bound := h.2
    unfold total at bound ⊢
    rw [List.map_drop]
    have := List.sum_take_add_sum_drop (xs.map (fun b => b.val.length)) k
    omega

theorem evict (l : entry.proto.limits.Limits) (q : Queue) (i : Std.Usize)
    (size : i.val = total (q.items.map Prod.snd)) (count : q.items.length ≤ Std.Usize.max)
    (room : 2 * l.max_frame.val ≤ Std.U64.max) :
    ∃ r j d, Registry.emit_loop q i l = ok (r, j) ∧ r.items = q.items.drop d ∧
      j.val = total (r.items.map Prod.snd) ∧ least l (q.items.map Prod.snd) d := by
  unfold Registry.emit_loop
  rw [loop.eq_1]
  rcases evictStep l q i size count room with ⟨fit, stop⟩ | ⟨over, j, bytes, step⟩
  · exact ⟨q, i, 0, by simp [stop], rfl, size, leastZero l _ fit⟩
  cases h : q.items with
  | nil => simp [h, fits, total] at over
  | cons p xs =>
    rw [h, List.tail_cons] at bytes step
    have short : xs.length < q.items.length := by simp [h]
    obtain ⟨r, a, d, run, items, exactBytes, minimal⟩ :=
      evict l ⟨xs, q.splitAt⟩ j bytes (short.le.trans count) room
    refine ⟨r, a, d + 1, ?_, items, exactBytes, ?_⟩
    · simp [step]
      exact run
    · rw [h, List.map_cons] at over
      refine ⟨by simpa using minimal.1, ?_⟩
      intro k
      cases k with
      | zero => simp [over]
      | succ k => simpa using minimal.2 k
termination_by q.items.length

theorem nextLeast {l : entry.proto.limits.Limits} {xs : List Frame} {d k : Nat} {b : Frame}
    (old : least l xs d) (more : least l (xs.drop d ++ [b]) k) :
    least l (xs ++ [b]) (d + k) := by
  have bound := old.1
  constructor
  · have extra := more.1
    simp only [List.length_append, List.length_drop] at extra ⊢
    omega
  intro i
  by_cases h : d ≤ i
  · rw [show i = d + (i - d) by omega, ← List.drop_drop,
      List.drop_append_of_le_length bound, more.2]
    omega
  rw [List.drop_append_of_le_length (by omega)]
  constructor
  · intro fit
    have prev : fits l (xs.drop i) := by
      simp only [fits, total, List.length_append, List.map_append, List.sum_append] at fit ⊢
      constructor <;> omega
    exact False.elim (h ((old.2 i).mp prev))
  · omega

private theorem numberedDrop {q : List Item} {d : Nat} (old : numbered q d) (k : Nat) :
    numbered (q.drop k) (d + k) := by
  intro i h
  rw [List.getElem_drop, old, Nat.add_assoc d k i]

theorem nextNumbers {q : List Item} {d : Nat} {v : Item} (old : numbered q d)
    (seq : v.1.val = d + q.length + 1) (k : Nat) :
    numbered ((q ++ [v]).drop k) (d + k) := by
  apply numberedDrop
  intro i h
  by_cases hi : i < q.length
  · rw [List.getElem_append_left hi, old]
  · simp only [List.length_append, List.length_singleton] at h
    have eq : i = q.length := by omega
    subst i
    simpa using seq

private theorem filterDrop {q : List Item} {d : Nat} (old : numbered q d) (after : Nat) :
    q.filter (fun v => decide (after < v.1.val)) = q.drop (after - d) := by
  induction q generalizing d with
  | nil => simp
  | cons v q ih =>
    have first : v.1.val = d + 1 := old 0 (by simp)
    have tail : numbered q (d + 1) := numberedDrop old 1
    rw [List.filter_cons, ih tail]
    by_cases h : after < v.1.val
    · simp [h, show after - d = 0 by omega, show after - (d + 1) = 0 by omega]
    · simp [h, show after - d = after - (d + 1) + 1 by omega]

theorem retainedSuffix {l : entry.proto.limits.Limits} {xs : List Frame} {d : Nat} {s : State}
    (valid : Valid l xs d s) (after : Nat) :
    let rest := s.retained.items.filter (fun v => decide (after < v.1.val))
    rest.map Prod.snd = xs.drop (max d after) ∧ numbered rest (max d after) := by
  dsimp only
  rw [filterDrop valid.numbers, List.map_drop, valid.frames, List.drop_drop,
    show max d after = d + (after - d) by omega]
  exact ⟨rfl, numberedDrop valid.numbers _⟩

theorem exactFiltering {l : entry.proto.limits.Limits} {xs : List Frame} {d after : Nat} {s : State}
    (valid : Valid l xs d s) (past : after ≤ xs.length) :
    (s.retained.items.filter (fun v => decide (after < v.1.val))).map Prod.snd =
      xs.drop after ↔ fits l (xs.drop after) := by
  rw [(retainedSuffix valid after).1, valid.minimal.2]
  constructor
  · intro eq
    have len := congrArg List.length eq
    simp only [List.length_drop] at len
    have bound := valid.minimal.1
    omega
  · intro h
    rw [max_eq_right h]

theorem initial (l : entry.proto.limits.Limits) : ∃ s, journal.init = ok s ∧ Valid l [] 0 s := by
  simp [journal.init, State.Insts.CoreDefaultDefault.default,
    VecDequeTGlobal.Insts.CoreDefaultDefault.default, VecDequeTGlobal.new]
  constructor <;> simp [numbered, least, fits, total] <;> rfl

theorem emit {reg : Registry} {xs d s} (h : Valid reg.config.limits xs d s) (b : Frame)
    (seqRoom : UScalar.inBounds .U64 (xs.length + 1))
    (capRoom : 2 * reg.config.limits.max_frame.val ≤ Std.U64.max)
    (count : (xs.drop d).length + 1 ≤ Std.Usize.max)
    (room : UScalar.inBounds .Usize (total (xs.drop d) + b.val.length)) :
    ∃ t e, reg.emit s b = ok t ∧ Valid reg.config.limits (xs ++ [b]) e t := by
  obtain ⟨n, seq, sn⟩ := checkedSum s.seq 1#u64 seqRoom (by simp [h.seq])
  obtain ⟨i, add, si⟩ := checkedSum s.retained_bytes (alloc.vec.Vec.len b) room (by simp [h.exactBytes])
  let v : Item := (n, b)
  let q : Queue := { s.retained with items := s.retained.items ++ [v] }
  have projected : q.items.map Prod.snd = xs.drop d ++ [b] := by simp [q, v, h.frames]
  have length : s.retained.items.length = (xs.drop d).length := by rw [← h.frames, List.length_map]
  obtain ⟨r, j, k, loop, items, size, least⟩ := evict reg.config.limits q i
    (by rw [projected, si]; simp [total]) (by simpa [q, length] using count) capRoom
  have rest : r.items.map Prod.snd = (xs ++ [b]).drop (d + k) := by
    rw [items, List.map_drop, projected, ← List.drop_append_of_le_length h.minimal.1, List.drop_drop]
  refine ⟨⟨n, r, j⟩, d + k, ?_, by simp [sn], by simpa [rest] using size, rest, ?_, ?_⟩
  · simp only [Registry.emit, seq, bind_ok, add, VecDeque.push_back]
    rw [loop, bind_ok]; rfl
  · rw [items]
    exact nextNumbers h.numbers (by simp [v, sn, length]; have := h.minimal.1; omega) k
  · rw [projected] at least
    exact nextLeast h.minimal least

private theorem succ64 (a : Std.U64) (h : a.val < Std.U64.max) :
    ∃ n, a + 1#u64 = ok n ∧ n.val = a.val + 1 := by
  exact checkedSum a (1#u64) (by scalar_tac) rfl

theorem cursor {l xs d s} (h : Valid l xs d s) (bound : xs.length < Std.U64.max) :
    ∃ oldest latest, s.cursor = ok (oldest, latest) ∧
      oldest.val = d + 1 ∧ latest.val = xs.length := by
  obtain ⟨n, add, val⟩ := succ64 s.seq (h.seq ▸ bound)
  simp only [State.cursor, VecDeque.front, bind_ok, add]
  cases q : s.retained.items with
  | nil =>
    have len := congrArg List.length h.frames
    rw [q, List.length_map, List.length_nil, List.length_drop] at len
    have le := h.minimal.1
    exact ⟨n, s.seq, by simp [core.option.Option.map_or], by rw [val, h.seq]; omega, h.seq⟩
  | cons x tail =>
    have num := h.numbers
    rw [q] at num
    refine ⟨x.1, s.seq, ?_, num 0 (by simp), h.seq⟩
    cases x
    simp [core.option.Option.map_or,
      State.cursor.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairU64VecU8U64.call_once]

theorem diagnostic (s : String) (fit : s.toByteArray.size ≤ Std.U32.max) :
    entry.journal.literal (toStr s fit) = ok s :=
  congrArg ok (decodeStr_toStr s fit)

open scoped Classical in
theorem subscribe {r : Registry} {xs d s} (h : Valid r.config.limits xs d s)
    (bound : xs.length < Std.U64.max) (first : Bool) (after : Std.U64) (incarnation : String)
    (page : proto.message.Page) :
    let out := r.select s first ⟨some after, some incarnation⟩ page
    if first = false ∨ (incarnation = r.incarnation ∧ xs.length < after.val) then
      out = ok (.Err (.InvalidRequest, if first then
        s!"after {after.val} is above the latest event, {xs.length}" else "already subscribed"), none, first)
    else
      ∃ oldest latest : Std.U64, oldest.val = d + 1 ∧ latest.val = xs.length ∧
        if incarnation = r.incarnation ∧ fits r.config.limits (xs.drop after.val) then
          out = ok (.Ok ⟨none, none, oldest, latest, some false⟩, some after, first)
        else
          out = ok (.Ok ⟨none, none, oldest, latest, some true⟩, none, first) := by
  obtain ⟨oldest, latest, cur, ov, lv⟩ := cursor h bound
  simp only [Registry.select, cur, bind_ok, alloc.string.String.Insts.CoreCmpPartialEqString.eq]
  cases first
  · simp [diagnostic]
  by_cases same : incarnation = r.incarnation
  · by_cases future : xs.length < after.val
    · simp [same, lv, future, ahead]
      rfl
    · obtain ⟨i, add, iv⟩ := succ64 after (by omega)
      simp [same, lv, future, add, iv, ov, core.bool.Bool.then_some, h.minimal.2]
      refine ⟨oldest, ov, latest, lv, ?_⟩
      by_cases seen : d ≤ after.val
      · simp [seen, Nat.not_lt.mpr seen]
      · simp [seen, Nat.lt_of_not_ge seen]
  · simp [same, core.bool.Bool.then_some, ov, lv]

namespace Example

def registry : Registry :=
  let z := 0#u64
  ⟨⟨⟨4#u64, z, z, z, z, z, z, z, z, z, z, z, z, z, 3#u64, z⟩⟩, "live"⟩

def pair : Frame := .from [1#u8, 2#u8] (by scalar_tac)
def four : Frame := .from [3#u8, 4#u8, 5#u8, 6#u8] (by scalar_tac)
def three : Frame := .from [7#u8, 8#u8, 9#u8] (by scalar_tac)

private theorem append {xs d s} (h : Valid registry.config.limits xs d s)
    (short : xs.length ≤ 3) (b : Frame) (small : b.val.length ≤ 4) :
    ∃ t e, registry.emit s b = ok t ∧ Valid registry.config.limits (xs ++ [b]) e t := by
  have bound := (h.minimal.2 d).mpr le_rfl
  simp [fits, registry] at bound
  apply emit h <;> simp [registry] <;> scalar_tac

theorem replay (page : proto.message.Page) :
    ∃ a b c e f oldest latest, journal.init = ok a ∧
      registry.emit a pair = ok b ∧ registry.emit b pair = ok c ∧
      registry.emit c four = ok e ∧ e.retained_bytes.val = 8 ∧
      registry.emit e three = ok f ∧ f.retained.items.map Prod.snd = [four, three] ∧
      oldest.val = 3 ∧ latest.val = 4 ∧
      registry.select f true ⟨some 1#u64, some "live"⟩ page =
        ok (.Ok ⟨none, none, oldest, latest, some true⟩, none, true) ∧
      registry.select f true ⟨some 2#u64, some "live"⟩ page =
        ok (.Ok ⟨none, none, oldest, latest, some false⟩, some 2#u64, true) := by
  obtain ⟨a, start, v⟩ := initial registry.config.limits
  obtain ⟨b, _, first, vb⟩ := append v (by simp) pair (by simp [pair])
  obtain ⟨c, _, second, vc⟩ := append vb (by simp) pair (by simp [pair])
  obtain ⟨e, k, third, ve⟩ := append vc (by simp) four (by simp [four])
  obtain ⟨f, d, fourth, vf⟩ := append ve (by simp) three (by simp [three])
  simp only [List.nil_append, List.cons_append] at ve vf
  have hit := ve.minimal.2 0
  have miss := vf.minimal.2 1
  have fit := vf.minimal.2 2
  simp [fits, total, registry, pair, four, three] at hit miss fit
  have kd : d = 2 := by omega
  have kk : k = 0 := by omega
  have gap := subscribe vf (by simp; scalar_tac) true 1#u64 "live" page
  have play := subscribe vf (by simp; scalar_tac) true 2#u64 "live" page
  simp [registry, fits, total, pair, four, three] at gap play
  obtain ⟨oldest, x, latest, y, g⟩ := gap
  obtain ⟨i, u, j, w, p⟩ := play
  rw [UScalar.eq_of_val_eq (u.trans x.symm), UScalar.eq_of_val_eq (w.trans y.symm)] at p
  exact ⟨a, b, c, e, f, oldest, latest, start, first, second, third,
    by simp [ve.exactBytes, kk, total, pair, four], fourth, by simp [vf.frames, kd],
    by omega, y, g, p⟩

end Example

end Journal
