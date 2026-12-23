import TailEnd

open Aeneas Aeneas.Std Result text_filter V2.Tail
namespace TailCaller

abbrev Run := Std.Usize × Boundary × Option Std.Usize
abbrev Attempt := Result (core.result.Result Run text_filter.Ran × Filter)

private def stop (p : Filter) (n : Std.Usize) : Attempt :=
  ok (.Err ⟨n, false⟩, p)

private def charge (p : Filter) (n : Std.Usize) (boundary : Boundary)
    (pending : Option Std.Usize) (budget : Std.Usize) : Attempt := do
  if p.json > budget then
    let out ← alloc.string.String.truncate p.out boundary.2
    stop { p with out } boundary.1
  else
    let k ← n + 1#usize
    ok (.Ok (k, boundary, pending), p)

private def carrySteps (p : Filter) (n : Std.Usize) (pending : Option Std.Usize)
    (limit : Std.Usize) : Result (Option Std.Usize) := do
  let ground ← is_ground p.vt
  if ground then
    let cr ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 p.previous (some 13#u8)
    if cr then
      let within ← text_filter.core.option.Option.is_none_or
          Filter.slow.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool pending limit
      if within then
        let i ← n + 1#usize
        ok (some i)
      else ok pending
    else ok pending
  else ok pending

private def remember (p : Filter) (n : Std.Usize) (b : Std.U8) : Result (Filter × Option Std.Usize) := do
  if b = 13#u8 then
    let pending ← if p.skip_cut then ok none else do
      let ground ← is_ground p.vt
      if ground then
        let i ← n + 1#usize
        ok (some i)
      else ok none
    ok (p, pending)
  else ok (p, none)

private noncomputable def move (p : Filter) (n : Std.Usize) (boundary : Boundary)
    (pending : Option Std.Usize) (b : Std.U8) (limit budget : Std.Usize) : Attempt := do
  let (action, v) ← text_filter.vt.Vt.feed p.vt b
  let q := { p with vt := v }
  match action with
  | .Text =>
    match pending with
    | some k =>
      if b != 10#u8 then
        if k ≥ limit then stop q k
        else
          let size ← alloc.string.String.len p.out
          let t ← q.ground b '�' '\x80' '\x9f'
          let (u, next) ← remember t n b
          charge u n (k, size) next budget
      else
        let t ← q.ground b '�' '\x80' '\x9f'
        let (u, next) ← remember t n b
        charge u n boundary next budget
    | none =>
      let t ← q.ground b '�' '\x80' '\x9f'
      let (u, next) ← remember t n b
      charge u n boundary next budget
  | .Escape =>
    let previous ← if n = 0#usize then ok none else ok q.previous
    let t ← Filter.interrupt { q with previous } '�'
    charge t n boundary pending budget
  | .Sequence =>
    let next ← carrySteps q n pending limit
    charge q n boundary next budget

set_option maxHeartbeats 1200000 in
private theorem unpack (p : Filter) (n : Std.Usize) (boundary : Boundary)
    (pending : Option Std.Usize) (b : Std.U8) (limit budget size : Std.Usize)
    (len : alloc.string.String.len p.out = ok size) :
    p.slow (n, boundary, pending) b limit budget '�' '\x80' '\x9f' =
    if (sample p n boundary "" pending).openGroup then
      move p n boundary pending b limit budget
    else if !p.skip_cut && limit.val ≤ n.val then stop p n
    else move p n (n, size) pending b limit budget := by
  unfold Filter.slow
  obtain ⟨k, j⟩ := boundary
  simp only [groundReady p.vt, alloc.vec.Vec.is_empty, bind_ok, core.option.Option.is_none,
    Filter.slow.closure.Insts.CoreOpsFunctionFnTupleUsizeRan.call, len]
  by_cases ground : Wait.phase p.vt = .ground
  · by_cases rest : p.utf8.val = []
    · cases pending with
      | none =>
        cases cut : p.skip_cut <;> simp [move, remember, charge, carrySteps, stop, ground, rest, sample, Scan.openGroup, state, cut] <;> rfl
      | some m => simp [move, remember, charge, carrySteps, stop, ground, rest, sample, Scan.openGroup, state, len]; rfl
    · cases pending <;> simp [move, remember, charge, carrySteps, stop, ground, rest, sample, Scan.openGroup, state, len] <;> rfl
  · cases pending <;> simp [move, remember, charge, carrySteps, stop, ground, sample, Scan.openGroup, state, len] <;> rfl

structure Valid (p : Filter) (boundary : Boundary) (text : String) (budget : Std.Usize) : Prop where
  suffix : Saved boundary text p.out
  buffered : (state p).Buffered
  paid : p.json.val = V2.Json.textBytes p.out
  fits : p.json.val ≤ budget.val

def Agrees (outcome : Attempt) (budget : Std.Usize) : Progress → Prop
  | .stop point => ∃ r q, outcome = ok (.Err r, q) ∧
    r.unfinished = false ∧ q.out = point.text ∧ r.consumed.val = point.pos
  | .more s => ∃ k mark i q, outcome = ok (.Ok (k, mark, i), q) ∧
    Valid q mark s.saved.text budget ∧ sample q k mark s.saved.text i = s

def advance (p : Filter) (n : Std.Usize) (mark : Boundary) (text : String)
    (pending : Option Std.Usize) : Scan :=
  { sample p n mark text pending with pos := n.val + 1 }

private theorem charged (p : Filter) (n : Std.Usize) (boundary : Boundary) (text : String)
    (pending : Option Std.Usize) (budget : Std.Usize)
    (suffix : Saved boundary text p.out)
    (held : (state p).Buffered) (paid : p.json.val = V2.Json.textBytes p.out)
    (room : n.val < Std.Usize.max) :
    Agrees (charge p n boundary pending budget) budget
      (V2.Tail.offer budget.val (advance p n boundary text pending)) := by
  simp only [V2.Tail.offer, show (advance p n boundary text pending).output.value = p.out from rfl,
    ← paid, charge]
  by_cases fits : p.json.val ≤ budget.val
  · obtain ⟨k, inc, pos⟩ := checkedSum n 1#usize (show UScalar.inBounds .Usize (n.val + 1) by scalar_tac) (by rfl)
    rw [ite_eq_left fits, ite_eq_right (show ¬ p.json > budget from Nat.not_lt.mpr fits)]
    simp only [inc, bind_ok]
    exact ⟨k, boundary, pending, p, rfl, ⟨suffix, held, paid, fits⟩, by simp [advance, sample, pos]⟩
  · rw [ite_eq_right fits, ite_eq_left (show p.json > budget from Nat.lt_of_not_le fits)]
    simp only [restore _ _ _ suffix, bind_ok]
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩

private theorem keep (old : Text) (b : UInt8) :
    ∃ suffix, (old.input b).value = old.value ++ suffix := by
  have start (t : Text) : ∃ suffix, (t.start b).value = t.value ++ suffix := by
    simp only [Text.start]
    repeat' first | split | dsimp only
    all_goals first | exact ⟨_, String.push_eq_append ..⟩ | exact ⟨"", by simp⟩
  unfold Text.input
  split
  · apply start
  · split
    · obtain ⟨s, hs⟩ := start old.resolve
      rw [hs]
      unfold Text.resolve
      split <;> simp only [Text.emit, String.push_eq_append, String.append_assoc] <;> exact ⟨_, rfl⟩
    · simp only
      repeat' first | split | dsimp only
      all_goals first | exact ⟨_, String.push_eq_append ..⟩ | exact ⟨"", by simp⟩

private theorem writes (p : Filter) (n : Std.Usize) (mark : Boundary) (text : String)
    (b : Std.U8) (budget : Std.Usize) (ready : Valid p mark text budget)
    (bytes : p.json.val + 9 ≤ Std.Usize.max) (room : n.val < Std.Usize.max) :
    Agrees (do
        let t ← p.ground b '�' '\x80' '\x9f'
        let (u, next) ← remember t n b
        charge u n mark next budget) budget
      (let output := (state p).input b.val.toUInt8
       let pending := if b.val.toUInt8 = 13 ∧ output.cut = false ∧ Wait.phase p.vt = .ground
         then some (n.val + 1) else none
       V2.Tail.offer budget.val { advance p n mark text none with output, hiddenCR := pending }) := by
  obtain ⟨q, call, view, vt, paid, held⟩ := input p b ready.buffered ready.paid bytes
  rw [call, bind_ok]
  have written : Saved mark text q.out := by
    obtain ⟨a, ha, sz⟩ := ready.suffix
    obtain ⟨m, hm⟩ := keep (state p) b.val.toUInt8
    have grown : q.out = p.out ++ m := (congrArg Text.value view).trans hm
    exact ⟨a ++ m, by rw [grown, ha, String.append_assoc], sz⟩
  obtain ⟨k, inc, pos⟩ := checkedSum n 1#usize (show UScalar.inBounds .Usize (n.val + 1) by scalar_tac) (by rfl)
  have cmp : b.val.toUInt8 = 13 ↔ b.val = 13 := by
    have h : b.val < 256 := by scalar_tac
    rw [← UInt8.toNat_inj, show b.val.toUInt8.toNat = b.val from Nat.mod_eq_of_lt h]
    rfl
  have test : b = 13#u8 ↔ b.val = 13 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  have paidStep := fun pending => charged q n mark text pending budget written held paid room
  simp only [← view, remember, test, cmp, groundReady, bind_ok, inc, vt]
  by_cases cr : b.val = 13 <;> cases skip : q.skip_cut <;> by_cases ground : Wait.phase p.vt = .ground
  all_goals first
    | simpa [pos, advance, sample, state, vt, cr, skip, ground] using paidStep none
    | simpa [pos, advance, sample, state, vt, cr, skip, ground] using paidStep (some k)

private theorem escapes (p : Filter) (n : Std.Usize) (mark : Boundary) (text : String)
    (pending : Option Std.Usize) (budget : Std.Usize) (ready : Valid p mark text budget)
    (bytes : p.json.val + 9 ≤ Std.Usize.max) (room : n.val < Std.Usize.max) :
    Agrees (do
        let t ← p.interrupt '�'
        charge t n mark pending budget) budget
      (V2.Tail.offer budget.val { advance p n mark text pending with output := (state p).interrupt }) := by
  obtain ⟨q, call, view, vt, paid⟩ := interrupt p ready.paid (by scalar_tac)
  rw [call, bind_ok]
  have written : Saved mark text q.out := by
    obtain ⟨a, ha, sz⟩ := ready.suffix
    have grown : q.out = (state p).interrupt.value := congrArg Text.value view
    rw [grown]
    simp only [Text.interrupt, Text.resolve]
    split
    · exact ⟨a, ha, sz⟩
    · exact ⟨a ++ "�", by
        change p.out.push '�' = _
        rw [String.push_eq_append, ha, String.append_assoc]; rfl, sz⟩
  have buffer : (state q).Buffered := by
    rw [view]
    unfold Text.interrupt Text.resolve
    split <;> exact True.intro
  simpa [advance, sample, view, vt] using charged q n mark text pending budget written buffer paid room

private theorem hides (p : Filter) (n : Std.Usize) (pending : Option Std.Usize)
    (limit : Std.Usize) (room : n.val < Std.Usize.max) :
    ∃ next, carrySteps p n pending limit = ok next ∧ next.map UScalar.val =
      (if Wait.phase p.vt = .ground ∧ (state p).previous = some 13 ∧
        (pending.map UScalar.val).all (· < limit.val) then some (n.val + 1)
      else pending.map UScalar.val) := by
  obtain ⟨k, inc, pos⟩ := checkedSum n 1#usize (show UScalar.inBounds .Usize (n.val + 1) by scalar_tac) (by rfl)
  simp only [carrySteps, groundReady, previousCR, bind_ok]
  cases pending <;> simp [state, entry.core.option.Option.is_none_or, statuscheck.core.option.Option.is_none_or,
    Filter.slow.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool,
    Filter.slow.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once, inc, Option.all]
  all_goals split_ifs <;> simp_all

private theorem skips (p : Filter) (n : Std.Usize) (mark : Boundary) (text : String)
    (pending : Option Std.Usize) (limit budget : Std.Usize) (ready : Valid p mark text budget)
    (room : n.val < Std.Usize.max) :
    Agrees (do
        let next ← carrySteps p n pending limit
        charge p n mark next budget) budget
      (let s := advance p n mark text pending
       if s.vt = .ground ∧ s.output.previous = some 13 ∧ s.hiddenCR.all (· < limit.val)
       then .more { s with hiddenCR := some s.pos }
       else .more s) := by
  obtain ⟨k, inc, pos⟩ := checkedSum n 1#usize (show UScalar.inBounds .Usize (n.val + 1) by scalar_tac) (by rfl)
  obtain ⟨next, call, result⟩ := hides p n pending limit room
  simp only [call, bind_ok, charge, ite_eq_right (show ¬ p.json > budget from Nat.not_lt.mpr ready.fits), inc]
  simp only [advance, sample]
  split at result <;> rename_i test <;> simp only [test, ↓reduceIte] <;> exact ⟨k, mark, next, p, rfl, ready, by simp_all [sample]⟩

private def transition (b : UInt8) (limit budget : Nat) (next : Scan) (plain escape : Bool) :=
  if plain then
    let output := next.output.input b
    let pending := if b = 13 ∧ output.cut = false ∧ next.vt = .ground then some next.pos else none
    let write := { next with output, hiddenCR := pending }
    match next.hiddenCR with
    | some pos =>
      if b = 10 then offer budget write
      else
        let boundary := { next.point with pos }
        if limit ≤ pos then Progress.stop boundary else offer budget { write with saved := boundary }
    | none => offer budget write
  else if escape then
    let t := if next.pos = 1 then { next.output with previous := none } else next.output
    offer budget { next with output := t.interrupt }
  else if next.vt = .ground ∧ next.output.previous = some 13 ∧ next.hiddenCR.all (· < limit) then
    Progress.more { next with hiddenCR := some next.pos }
  else Progress.more next

private theorem transitionSpec (p : Filter) (n : Std.Usize) (mark : Boundary) (text : String)
    (pending : Option Std.Usize) (b : Std.U8) (limit budget size : Std.Usize)
    (len : alloc.string.String.len p.out = ok size) (sizeEq : p.out.utf8ByteSize = size.val)
    (valid : Valid p mark text budget)
    (bytes : p.json.val + 9 ≤ Std.Usize.max) (room : n.val < Std.Usize.max) :
    let scan := (Wait.phase p.vt).step (Wait.byte b)
    Agrees (move p n mark pending b limit budget) budget
      (transition b.val.toUInt8 limit.val budget.val
        { advance p n mark text pending with vt := scan.2 } scan.1
        (decide (Wait.phase p.vt = .ground))) := by
  obtain ⟨action, v, feed, model, esc⟩ := Tail.scanByte p.vt b
  let q := { p with vt := v }
  have ready : Valid q mark text budget :=
    ⟨valid.suffix, valid.buffered, valid.paid, valid.fits⟩
  have validNow (k : Std.Usize) : Valid q (k, size) p.out budget :=
    ⟨⟨"", by simp [q], sizeEq⟩, valid.buffered, valid.paid, valid.fits⟩
  have same : { advance p n mark text pending with vt := Wait.phase v } = advance q n mark text pending := rfl
  have see : text_filter.vt.Vt.feed p.vt b = ok (match action with | .Text => .Text | .Escape => .Escape | .Sequence => .Sequence, v) := by
    cases action <;> simp [text_filter.vt.Vt.feed, feed]
  simp only [model, move, see, bind_ok, same]
  cases action with
  | Escape =>
    have ground : Wait.phase p.vt = .ground := by
      rw [((esc.mp rfl).1)]; rfl
    simp only [transition, Wait.text, ground, decide_true, ↓reduceIte, Bool.false_eq_true]
    by_cases zero : n.val = 0
    · have fresh : Valid { q with previous := none } mark text budget :=
        ⟨ready.suffix, ready.buffered, ready.paid, ready.fits⟩
      simpa [zero, show n = 0#usize from UScalar.eq_of_val_eq zero, advance, sample, state] using
        escapes { q with previous := none } n mark text pending budget fresh bytes room
    · simpa [zero, advance, sample] using escapes q n mark text pending budget ready bytes room
  | Sequence =>
    have notGround : Wait.phase p.vt ≠ .ground := by
      intro h
      have x : p.vt = .Ground := by cases h' : p.vt <;> simp [h', Wait.phase] at h ⊢
      rw [x] at feed
      rw [Wait.vtFeed] at feed
      simp at feed
      simp [Wait.vtStep] at feed
      split at feed <;> simp at feed
    simp only [transition, Wait.text, notGround, decide_false, ↓reduceIte, Bool.false_eq_true]
    exact skips q n mark text pending limit budget ready room
  | Text =>
    simp only [transition, Wait.text, ↓reduceIte]
    cases pending with
    | none => exact writes q n mark text b budget ready bytes room
    | some k =>
      have cmp : b.val.toUInt8 = 10 ↔ b.val = 10 := by
        have h : b.val < 256 := by scalar_tac
        rw [← UInt8.toNat_inj, show b.val.toUInt8.toNat = b.val from Nat.mod_eq_of_lt h]
        rfl
      by_cases newline : b.val = 10
      · simp [advance, sample, newline]
        simpa [advance, sample, newline] using writes q n mark text b budget ready bytes room
      · simp [advance, sample, cmp, newline, len]
        by_cases past : limit.val ≤ k.val
        · simp [past, Agrees, Scan.point, state, stop, q]
        · simp only [past, ↓reduceIte]
          exact writes q n (k, size) p.out b budget (validNow k) bytes room

theorem slow (p : Filter) (n : Std.Usize) (mark : Boundary) (text : String)
    (pending : Option Std.Usize) (b : Std.U8) (limit budget : Std.Usize)
    (valid : Valid p mark text budget)
    (bytes : p.json.val + 9 ≤ Std.Usize.max) (room : n.val < Std.Usize.max) :
    Agrees (p.slow (n, mark, pending) b limit budget '�' '\x80' '\x9f') budget
      (V2.Tail.step limit.val budget.val (.more (sample p n mark text pending)) b.val.toUInt8) := by
  have sizeFits : UScalar.inBounds .Usize p.out.utf8ByteSize := by
    have := (V2.Json.textBounds p.out).1
    have := valid.paid
    scalar_tac
  let size := UScalar.ofNatCore _ sizeFits
  have len : alloc.string.String.len p.out = ok size := checkedMk sizeFits
  have sizeEq : p.out.utf8ByteSize = size.val := (UScalar.ofNatCore_val_eq sizeFits).symm
  rw [unpack p n mark pending b limit budget size len, V2.Tail.step]
  by_cases busy : (sample p n mark text pending).openGroup = true
  · have group : (sample p n mark "" pending).openGroup := busy
    simp only [group, busy, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have result := transitionSpec p n mark text pending b limit budget size len sizeEq valid bytes room
    cases pending <;> simpa [transition, advance, sample, Scan.point, Wait.byte, state, Option.all] using result
  · have group : (sample p n mark "" pending).openGroup = false := Bool.eq_false_iff.mpr busy
    have fresh : (sample p n mark text pending).openGroup = false := Bool.eq_false_iff.mpr busy
    simp only [group, fresh, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    change Agrees (if (!p.skip_cut && decide (limit.val ≤ n.val)) = true then _ else _) budget
      (if (!p.skip_cut && decide (limit.val ≤ n.val)) = true then _ else _)
    split
    · exact ⟨_, _, rfl, rfl, rfl, rfl⟩
    · have updated : Valid p (n, size) p.out budget :=
        ⟨⟨"", by simp, sizeEq⟩, valid.buffered, valid.paid, valid.fits⟩
      have result := transitionSpec p n (n, size) p.out pending b limit budget size len sizeEq updated bytes room
      cases pending <;> simpa [transition, advance, sample, Scan.point, Wait.byte, state, Option.all] using result

end TailCaller
