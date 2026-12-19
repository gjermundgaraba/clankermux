import Plain.Funs
open Aeneas Aeneas.Std Result snapshot ControlFlow
open core.option.Option.Insts.CoreOpsTry_traitTry
open core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever

def tagAt (xs : List Std.U8) (p : Nat) : Std.U16 :=
  ⟨(BitVec.fromLEBytes (((xs.drop p).take 2).map U8.bv)).setWidth 16⟩

def sizeAt (xs : List Std.U8) (p : Nat) : Std.U32 :=
  ⟨(BitVec.fromLEBytes (((xs.drop p).drop 2 |>.take 4).map U8.bv)).setWidth 32⟩

def recordEnd (xs : List Std.U8) (p : Nat) := p + 10 + (sizeAt xs p).val

def Room (b : Slice Std.U8) (p : Std.Usize) :=
  max (max b.val.length p.val) 10 + 10 ≤ Std.Usize.max ∧
    ∀ i, i + 10 ≤ b.val.length → recordEnd b.val i ≤ Std.Usize.max

theorem scannerRoom {b : Slice Std.U8} {p : Std.Usize}
    (header : max (max b.val.length p.val) 10 + 10 ≤ Std.Usize.max)
    (payload : b.val.length + 4294967295 ≤ Std.Usize.max) : Room b p := by
  refine ⟨header, ?_⟩
  intro i full
  unfold recordEnd
  scalar_tac

inductive Mode where
  | ready
  | page
  | look

inductive Action where
  | keepHeader
  | finish
  | scan (next : Mode)

def rule (m : Mode) (tag : Std.U16) : Action :=
  match m with
  | .ready => if tag.val = 5 then .finish else .scan .ready
  | .page =>
    if tag.val = 3 then .scan .look
    else if tag.val = 6 ∨ tag.val = 9 then .finish else .scan .page
  | .look =>
    if tag.val = 10 then .finish
    else if 1 ≤ tag.val ∧ tag.val ≤ 9 then .keepHeader else .scan .look

def frontier (xs : List Std.U8) (m : Mode) (p : Nat) : Option Nat :=
  if p + 10 ≤ xs.length then
    let e := recordEnd xs p
    match rule m (tagAt xs p) with
    | .keepHeader => some p
    | .finish => if e ≤ xs.length then some e else none
    | .scan next => if e ≤ xs.length then frontier xs next e else none
  else none
termination_by xs.length - p
decreasing_by unfold recordEnd at *; omega

def reads (r : Result (Option Std.Usize)) (goal : Option Nat) :=
  ∃ o, r = ok o ∧ o.map UScalar.val = goal

private theorem addBytes {x y : Std.Usize} (fits : x.val + y.val ≤ Std.Usize.max) :
    ∃ z : Std.Usize, x + y = ok z ∧ z.val = x.val + y.val := by
  have s := Std.Usize.add_spec fits
  cases h : x + y <;> simp_all

private theorem addEq {x y z : Std.Usize} (h : x.val + y.val = z.val) : x + y = ok z := by
  obtain ⟨v, e, hi⟩ := addBytes (x := x) (y := y) (by scalar_tac)
  rw [e, UScalar.eq_of_val_eq (hi.trans h)]

theorem headerLen : RECORD_HEADER_LEN = ok 10#usize := by
  simp [RECORD_HEADER_LEN, TAG_LEN, PAYLOAD_LENGTH_LEN, CRC32C_LEN, core.mem.size_of, ByteWidth.bytes]
  rw [addEq (z := 6#usize) (by scalar_tac), bind_ok, addEq (z := 10#usize) (by scalar_tac)]

theorem envelopeLen : ENVELOPE_LEN = ok 10#usize := by
  simp [ENVELOPE_LEN, MAGIC_LEN, core.mem.size_of, ByteWidth.bytes]
  exact addEq (by scalar_tac)

private theorem headerShort {b p} (room : Room b p) (short : b.val.length < p.val + 10) :
    ∃ q : Std.Usize, p + 10#usize = ok q ∧
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        b { start := p, «end» := q } = ok none := by
  unfold Room at room
  obtain ⟨q, add, hq⟩ := addBytes (x := p) (y := 10#usize) (by scalar_tac)
  refine ⟨q, add, ?_⟩
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [ite_eq_right (by scalar_tac)]

theorem recordShort {b p} (room : Room b p) (short : b.val.length < p.val + 10) :
    record_at b p = ok none := by
  obtain ⟨q, add, get⟩ := headerShort room short
  simp [record_at, headerLen, add, get, branch,
    from_residual]

private theorem headerFull {b : Slice Std.U8} {p : Std.Usize} (full : p.val + 10 ≤ b.val.length) :
    ∃ (q : Std.Usize) (h : Slice Std.U8) (x y : Std.U8), p + 10#usize = ok q ∧
      q.val = p.val + 10 ∧
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        b { start := p, «end» := q } = ok (some h) ∧
      h.val = (b.val.drop p.val).take 10 ∧
      Slice.index_usize h 0#usize = ok x ∧ Slice.index_usize h 1#usize = ok y ∧
      core.num.U16.from_le_bytes (Array.make 2#usize [x, y]) = tagAt b.val p.val := by
  obtain ⟨q, add, hq⟩ := addBytes (x := p) (y := 10#usize) (by scalar_tac)
  simp at hq
  let h := Slice.from (b.val.slice p.val q.val) (by scalar_tac)
  have hh : h.val = (b.val.drop p.val).take 10 := by
    simp [h, List.slice, hq]
  have len : 10 ≤ (b.val.drop p.val).length := by simp; omega
  unfold tagAt
  generalize b.val.drop p.val = tail at len hh
  rcases tail with _ | ⟨x, _ | ⟨y, tail⟩⟩ <;> simp at len
  refine ⟨q, h, x, y, add, hq, ?_, hh, ?_, ?_, rfl⟩
  · simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    rw [ite_eq_left (by scalar_tac)]
  all_goals simp [Slice.index_usize, hh]

private theorem lengthBytes {b : Slice Std.U8} {p : Std.Usize} {h : Slice Std.U8}
    (full : p.val + 10 ≤ b.val.length) (hh : h.val = (b.val.drop p.val).take 10) :
    ∃ b0 b1 b2 b3 : Std.U8,
      Slice.index_usize h 2#usize = ok b0 ∧ Slice.index_usize h 3#usize = ok b1 ∧
      Slice.index_usize h 4#usize = ok b2 ∧ Slice.index_usize h 5#usize = ok b3 ∧
      core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = sizeAt b.val p.val := by
  have len : 10 ≤ (b.val.drop p.val).length := by simp; omega
  unfold sizeAt
  generalize b.val.drop p.val = tail at len hh
  rcases tail with _ | ⟨_, _ | ⟨_, _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _⟩⟩⟩⟩⟩⟩ <;>
    simp at len
  refine ⟨b0, b1, b2, b3, ?_, ?_, ?_, ?_, rfl⟩ <;> simp [Slice.index_usize, hh]

theorem recordFull {b p} (room : Room b p) (full : p.val + 10 ≤ b.val.length) :
    ∃ e : Std.Usize, e.val = recordEnd b.val p.val ∧
      record_at b p = ok (if e.val ≤ b.val.length then some (tagAt b.val p.val, e) else none) := by
  obtain ⟨q, h, x, y, add, hq, get, hh, i0, i1, tag⟩ := headerFull full
  obtain ⟨b0, b1, b2, b3, i2, i3, i4, i5, size⟩ := lengthBytes full hh
  have bound := room.2 p.val full
  unfold recordEnd at bound
  obtain ⟨e, endAdd, he⟩ := addBytes (x := q) (y := UScalar.cast .Usize (sizeAt b.val p.val))
    (by rw [U32.cast_Usize_val_eq]; scalar_tac)
  refine ⟨e, by rw [he, hq, U32.cast_Usize_val_eq]; rfl, ?_⟩
  simp [record_at, headerLen, add, get, branch,
    i0, i1, tag, i2, i3, i4, i5, size, lift, endAdd, core.bool.Bool.then_some]
  split <;> rfl

private theorem knownTag (t : Std.U16) :
    ∃ r, KNOWN_TAGS = ok r ∧
      core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU16
        core.cmp.PartialOrdU16 core.cmp.PartialOrdU16 r t =
        ok (decide (1 ≤ t.val ∧ t.val ≤ 10)) := by
  simp [KNOWN_TAGS, core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    core.cmp.impls.PartialOrdU16.le]
  split <;> simp_all

theorem lookFrontier {b p} (room : Room b p) :
    reads (after_page b p) (frontier b.val .look p.val) := by
  induction n : b.val.length - p.val using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    rw [frontier, after_page, after_page_loop, loop.eq_1]
    by_cases full : p.val + 10 ≤ b.val.length
    · obtain ⟨q, h, x, y, add, _, get, _, i0, i1, tag⟩ := headerFull full
      obtain ⟨r, hr, kt⟩ := knownTag (tagAt b.val p.val)
      obtain ⟨e, ev, read⟩ := recordFull room full
      rw [after_page_loop.body]
      simp only [headerLen, add, bind_ok, get,
        branch, i0, i1, tag, lift, hr, kt,
        read, TAG_KITTY_IMAGE_PAGE_PLACEMENTS, full, ↓reduceIte, ← ev, rule]
      generalize tagAt b.val p.val = t
      by_cases placement : t.val = 10
      · have same : t = 10#u16 := UScalar.eq_of_val_eq placement
        subst t
        by_cases complete : e.val ≤ b.val.length <;>
          simp [reads, complete, from_residual]
      have other : t ≠ 10#u16 := by intro h; subst t; simp at placement
      by_cases known : 1 ≤ t.val ∧ t.val ≤ 9
      · simp [reads, other, placement, known.1, known.2, show t.val ≤ 10 by omega]
      have unknown : ¬(1 ≤ t.val ∧ t.val ≤ 10) := by omega
      simp only [decide_eq_true_eq, unknown, other, placement, known, ↓reduceIte]
      by_cases complete : e.val ≤ b.val.length
      · have later : p.val < e.val := by rw [ev, recordEnd]; omega
        have recRoom : Room b e := ⟨by have := room.1; omega, room.2⟩
        have next := ih (b.val.length - e.val) (by omega) recRoom rfl
        simpa [complete, other, after_page, after_page_loop] using next
      · simp [reads, complete, from_residual]
    · obtain ⟨q, add, get⟩ := headerShort room (by omega)
      simp [reads, full, after_page_loop.body, headerLen, add, get,
        branch,
        from_residual]

private theorem readyLoop {b p} (room : Room b p) :
    reads (ready_end_loop b p) (frontier b.val .ready p.val) := by
  rw [ready_end_loop, loop.eq_1, ready_end_loop.body, frontier]
  by_cases full : p.val + 10 ≤ b.val.length
  case neg => simp [full, recordShort room (by omega), branch, from_residual, reads]
  obtain ⟨e, next, record⟩ := recordFull room full
  rw [ite_eq_left full, ← next, record]
  by_cases complete : e.val ≤ b.val.length
  case neg => simp [complete, rule, branch, from_residual, reads]; split_ifs <;> rfl
  simp [complete, rule, branch, TAG_READY, UScalar.eq_equiv]
  split <;> simp only [bind_ok]
  · exact ⟨some e, rfl, rfl⟩
  · exact readyLoop ⟨by have := room.1; omega, room.2⟩
termination_by b.val.length - p.val
decreasing_by unfold recordEnd at next; omega

theorem readyFrontier {b} (room : Room b 10#usize) :
    reads (ready_end b) (frontier b.val .ready 10) := by
  rw [ready_end, envelopeLen, bind_ok]
  exact readyLoop room

theorem stepFrontier {b p} (room : Room b p) :
    reads (step_end b p) (frontier b.val .page p.val) := by
  rw [step_end, step_end_loop, loop.eq_1, step_end_loop.body, frontier]
  by_cases full : p.val + 10 ≤ b.val.length
  case neg => simp [full, recordShort room (by omega), branch, from_residual, reads]
  obtain ⟨e, next, record⟩ := recordFull room full
  rw [ite_eq_left full, ← next, record]
  by_cases complete : e.val ≤ b.val.length
  case neg => simp [complete, rule, branch, from_residual, reads]; split_ifs <;> rfl
  have space : Room b e := ⟨by have := room.1; omega, room.2⟩
  simp [complete, rule, branch]
  split
  case h_1 | h_2 => rename_i tag; rw [tag, bind_ok]; exact ⟨some e, rfl, rfl⟩
  · rename_i tag
    obtain ⟨o, result, boundary⟩ := lookFrontier space
    rw [tag, result, bind_ok, bind_ok]
    exact ⟨o, rfl, boundary⟩
  · rename_i finish payload page
    simp +ground [UScalar.eq_equiv] at finish payload page
    simp [finish, payload, page]
    exact stepFrontier space
termination_by b.val.length - p.val
decreasing_by unfold recordEnd at next; omega

namespace SnapshotExample

private def header (t n : Std.U8) :=
  [t, 0#u8, n, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

private def page := header (3#u8) (0#u8) ++ header (11#u8) (0#u8)

private def pending := Slice.from (page ++ header (6#u8) (1#u8)) (by simp [page, header]; scalar_tac)
private def incomplete := Slice.from (page ++ header (10#u8) (1#u8)) (by simp [page, header]; scalar_tac)
private def complete := Slice.from (incomplete.val ++ [65#u8]) (by simp [incomplete, page, header]; scalar_tac)

private theorem small {b : Slice Std.U8} {p : Std.Usize} (start : p.val ≤ 10) (len : b.val.length ≤ 31)
    (ends : ∀ i : Fin 22, recordEnd b.val i.val ≤ 4294967295) : Room b p :=
  ⟨by scalar_tac, fun i h => le_trans (ends ⟨i, by omega⟩) (by scalar_tac)⟩

theorem lookahead :
    reads (step_end pending 0#usize) (some 20) ∧
    reads (step_end incomplete 0#usize) none ∧
    reads (step_end complete 0#usize) (some 31) := by
  have one := stepFrontier (p := 0#usize) (b := pending) (small (by simp) (by simp [pending, page, header]) (by decide))
  have two := stepFrontier (p := 0#usize) (b := incomplete) (small (by simp) (by simp [incomplete, page, header]) (by decide))
  have three := stepFrontier (p := 0#usize) (b := complete) (small (by simp) (by simp [complete, incomplete, page, header]) (by decide))
  have p : frontier pending.val .page 0 = some 20 := by decide +kernel
  have i : frontier incomplete.val .page 0 = none := by decide +kernel
  have c : frontier complete.val .page 0 = some 31 := by decide +kernel
  simp only [show (0#usize).val = 0 by rfl, p, i, c] at one two three
  exact ⟨one, two, three⟩
private def ready := Slice.from
  (List.replicate 10 0#u8 ++ header (5#u8) (0#u8) ++ header (5#u8) (0#u8))
  (by simp [header]; scalar_tac)

theorem firstReady : reads (ready_end ready) (some 20) := by
  have h : frontier ready.val .ready 10 = some 20 := by decide +kernel
  rw [← h]
  exact readyFrontier (small (by simp) (by simp [ready, header]) (by decide))

end SnapshotExample
