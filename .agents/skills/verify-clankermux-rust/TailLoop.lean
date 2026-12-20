import TailByte

open Aeneas Aeneas.Std Result text_filter V2.Tail
namespace TailCaller

def cast (p : entry.read.Filter) : Filter :=
  ⟨p.out, p.vt, p.utf8, p.previous, p.skip_cut, p.json⟩

private def asEntry (p : Filter) : entry.read.Filter :=
  ⟨p.out, p.vt, p.utf8, p.previous, p.skip_cut, p.json⟩

def eligible (p : Filter) (n limit : Std.Usize) (pending : Option Std.Usize) : Bool :=
  Wait.phase p.vt == .ground && p.utf8.val.isEmpty && pending.isNone && !p.skip_cut && n < limit

def batch (p : Filter) (n limit budget : Std.Usize) (pending : Option Std.Usize)
    (bytes : List Std.U8) (split : Nat) : Result (Option (Std.Usize × Std.Usize) × Filter) := do
  if eligible p n limit pending then
    if fits : (Tail.front bytes split).length ≤ Std.Usize.max then
      let (k, q) ← (asEntry p).plain_window (Slice.from (Tail.front bytes split) fits) n limit budget
      if k.val = 0 then ok (none, cast q)
      else
        let total ← n + k
        ok (some (k, total), cast q)
    else fail .maximumSizeExceeded
  else ok (none, p)

noncomputable def drive (limit budget : Std.Usize) (ended : Bool) :
    Nat → Nat → List Std.U8 → Filter → Run → Result (text_filter.Ran × Filter)
  | _, _, [], p, (n, mark, pending) => finish p n mark pending limit budget ended
  | 0, _, _ :: _, _, _ => fail .maximumSizeExceeded
  | fuel + 1, split, b :: rest, p, (n, mark, pending) => do
    let block ← batch p n limit budget pending (b :: rest) split
    match block with
    | (some (k, total), q) =>
      let len ← alloc.string.String.len p.out
      drive limit budget ended fuel (split - k.val) ((b :: rest).drop k.val) q (total, (n, len), pending)
    | (none, filtered) =>
      let (outcome, q) ← filtered.slow (n, mark, pending) b limit budget '�' '\x80' '\x9f'
      match outcome with
      | .Ok next => drive limit budget ended fuel (split - 1) rest q next
      | .Err r => ok (r, q)

private theorem stopFold (bytes : List UInt8) (limit budget : Nat) (pt : Point) :
    bytes.foldl (step limit budget) (.stop pt) = .stop pt := by
  induction bytes <;> simp [step, *]

def remaining (limit budget : Std.Usize) (ended : Bool) (bytes : List Std.U8) (s : Scan) : V2.Tail.Ran :=
  V2.Tail.settle limit.val budget.val ended ((bytes.map Wait.byte).foldl
    (step limit.val budget.val) (.more s))

private theorem reset (limit budget : Std.Usize) (ended : Bool) (bytes : List Std.U8)
    (s : Scan) (point : Point) (clean : s.openGroup = false) :
    remaining limit budget ended bytes s =
      remaining limit budget ended bytes { s with saved := point } := by
  have fresh : ({ s with saved := point } : Scan).openGroup = false := clean
  cases bytes with
  | nil => simp only [remaining, List.map_nil, List.foldl_nil, V2.Tail.settle, clean, fresh]; rfl
  | cons b rest =>
    have identical : step limit.val budget.val (.more s) (Wait.byte b) =
        step limit.val budget.val (.more { s with saved := point }) (Wait.byte b) := by
      rw [step, step]
      simp only [clean, fresh, Bool.false_eq_true, ↓reduceIte, Scan.point]
    simp only [remaining, List.map_cons, List.foldl_cons, identical]

theorem unchanged {p q : entry.read.Filter} {s : Slice Std.U8} {n limit budget k : Std.Usize}
    (more : n.val < limit.val) (fits : p.json.val ≤ budget.val)
    (call : p.plain_window s n limit budget = ok (k,q)) (zero : k.val = 0) : q = p := by
  obtain ⟨i,r,run,count,fields,_⟩ := Tail.window p s n limit budget more fits
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective (run.symm.trans call))
  rw [List.length_eq_zero_iff.mp (count.symm.trans zero)] at fields
  simp [Tail.appended] at fields
  obtain ⟨out,charge,previous,vt,bytes,cut⟩ := fields
  have same := UScalar.eq_of_val_eq charge
  cases p
  cases r
  simp only [entry.read.Filter.mk.injEq]
  exact ⟨out,vt,bytes,previous,cut,same⟩

private def Jump (p : Filter) (n : Std.Usize) (mark : Boundary) (pending : Option Std.Usize) (text : String)
    (bytes : List Std.U8) (split : Nat) (limit budget : Std.Usize) (ended : Bool) : Prop :=
  let start := sample p n mark text pending
  batch p n limit budget pending bytes split = ok (none, p) ∨
    ∃ k total len q, batch p n limit budget pending bytes split = ok (some (k, total), q) ∧
      0 < k.val ∧ k.val ≤ bytes.length ∧ total.val = n.val + k.val ∧
      alloc.string.String.len p.out = ok len ∧ Valid q (n, len) p.out budget ∧
      Fits budget.val total.val (.more (sample q total (n, len) p.out pending)) ∧
      remaining limit budget ended bytes start =
        remaining limit budget ended (bytes.drop k.val) (sample q total (n, len) p.out pending)

private theorem jump (p : Filter) (n : Std.Usize) (mark : Boundary) (pending : Option Std.Usize) (text : String)
    (bytes : List Std.U8) (split : Nat) (limit budget : Std.Usize) (ended : Bool)
    (valid : Valid p mark text budget) (count : n.val + bytes.length ≤ Std.Usize.max) :
    Jump p n mark pending text bytes split limit budget ended := by
  by_cases active : eligible p n limit pending
  case neg => exact Or.inl (by simp [batch, active])
  obtain ⟨⟨⟨⟨ground, empty⟩, no⟩, cut⟩, more⟩ :
      (((Wait.phase p.vt = .ground ∧ p.utf8.val = []) ∧ pending = none) ∧ p.skip_cut = false) ∧
      n.val < limit.val := by simpa [eligible] using active
  subst pending
  have vt : p.vt = .Ground := by cases h : p.vt <;> simp [h, Wait.phase] at ground ⊢
  have ready : Tail.Ready (asEntry p) := ⟨vt, empty, cut⟩
  have width : (Tail.front bytes split).length ≤ Std.Usize.max := by
    unfold Tail.front
    split <;> (try simp only [List.length_take]) <;> omega
  let slice := Slice.from (Tail.front bytes split) width
  obtain ⟨k, q, total, last, call, add, sum, _, within, suffix, next, paid, bounded, packed⟩ :=
    Tail.burst (asEntry p) ready n limit budget more valid.paid valid.fits bytes split slice
      (by simp [slice]) ⟨text, mark.1.val⟩
  have action : batch p n limit budget none bytes split =
      if k.val = 0 then ok (none, cast q) else ok (some (k, total), cast q) := by
    unfold slice at call
    simp [batch, active, width, call, add]
  by_cases zero : k.val = 0
  · have idle := unchanged more valid.fits call zero
    exact Or.inl (by rw [action, ite_eq_left zero, idle]; rfl)
  have size : UScalar.inBounds .Usize p.out.utf8ByteSize := by
    have := (V2.Json.textBounds p.out).1
    have := valid.paid
    scalar_tac
  let len := UScalar.ofNatCore _ size
  have prefixOut : Saved (n, len) p.out q.out := by
    obtain ⟨rest, suffix⟩ := suffix; exact ⟨_, suffix, UScalar.ofNatCore_val_eq size |>.symm⟩
  have packedValid : Valid (cast q) (n, len) p.out budget :=
    ⟨prefixOut, by simp [state, cast, Text.Buffered, next.2.1], paid, bounded⟩
  right
  refine ⟨k, total, len, cast q, by rw [action, ite_eq_right zero], Nat.pos_of_ne_zero zero, within, sum,
    checkedMk size, packedValid, ?_, ?_⟩
  · simp [Fits, sample, state, cast, next.2.1, next.1, Wait.phase, Scan.openGroup]
    have charge := valid.paid
    have first := valid.fits
    omega
  · let after := sample (cast q) total (n, len) p.out none
    have clear : after.openGroup = false := by
      simp [after, sample, Scan.openGroup, cast, state, next.1, next.2.1, Wait.phase]
    rw [reset limit budget ended _ after last clear]
    unfold remaining
    rw [← List.take_append_drop k.val bytes, List.map_append, List.foldl_append]
    have stepMatch : ((bytes.take k.val).map Wait.byte).foldl (step limit.val budget.val)
        (.more (sample p n mark text none)) = .more { after with saved := last } := by
      simpa [after, sample, cast, state, asEntry, vt, empty, cut, next.1, next.2.1, next.2.2, Wait.phase, show Wait.byte = (fun b : Std.U8 => b.val.toUInt8) by rfl] using packed
    rw [stepMatch]
    simp

theorem fold (limit budget : Std.Usize) (ended : Bool) (bytes : List Std.U8)
    (p : Filter) (n : Std.Usize) (mark : Boundary) (pending : Option Std.Usize) (text : String)
    (valid : Valid p mark text budget)
    (fits : Fits budget.val n.val (.more (sample p n mark text pending)))
    (charges : budget.val + 9 ≤ Std.Usize.max)
    (count : n.val + bytes.length ≤ Std.Usize.max)
    (split fuel : Nat) (enough : bytes.length ≤ fuel) :
    Ended (drive limit budget ended fuel split bytes p (n, mark, pending))
      (remaining limit budget ended bytes (sample p n mark text pending)) := by
  induction fuel generalizing bytes p n mark pending text split with
  | zero =>
    simp only [Nat.le_zero, List.length_eq_zero_iff] at enough
    subst bytes
    have cost := valid.fits
    exact settle p n mark text pending limit budget ended valid.suffix valid.paid cost (by omega)
  | succ fuel ih =>
    have cost := valid.fits
    cases bytes with
    | nil => exact settle p n mark text pending limit budget ended valid.suffix valid.paid cost (by omega)
    | cons b rest =>
      rw [drive]
      simp only [List.length_cons] at count enough
      rcases jump p n mark pending text (b :: rest) split limit budget ended valid count with
        skip | ⟨k, total, len, q, okBatch, positive, within, sum, length, ready, bound, spec⟩
      · have turn := slow p n mark text pending b limit budget valid (by omega) (by omega)
        have next := stepFits fits limit.val (Wait.byte b)
        dsimp only [Wait.byte] at next
        simp only [skip, bind_ok, remaining, List.map_cons, List.foldl_cons]
        generalize h : step limit.val budget.val (.more (sample p n mark text pending)) b.val.toUInt8 =
          spec at next turn
        change step limit.val budget.val (.more (sample p n mark text pending)) (Wait.byte b) = spec at h
        rw [h]
        cases spec with
        | stop pt =>
          obtain ⟨r, q, call, done, out, pos⟩ := turn
          rw [call, bind_ok, stopFold]
          exact ⟨r, q, rfl, by simp [V2.Tail.settle, Point.report, done, out, pos]⟩
        | more s =>
          obtain ⟨k, anchor, i, q, call, good, sampled⟩ := turn
          have pos : k.val = n.val + 1 :=
            (congrArg Scan.pos sampled).trans next.2.1
          rw [call, bind_ok]
          have ready : Fits budget.val k.val (.more (sample q k anchor s.saved.text i)) := by
            rw [pos, sampled]; exact next
          have tail := ih rest q k anchor i s.saved.text good ready (by omega) (split-1) (by omega)
          rw [sampled] at tail
          exact tail
      · simp only [okBatch, bind_ok, length, spec]
        simp only [List.length_cons] at within
        exact ih _ q total (n, len) pending p.out ready bound
          (by simp only [List.length_drop, List.length_cons]; omega) (split-k.val)
          (by simp only [List.length_drop, List.length_cons]; omega)

theorem run (prev : Option Std.U8) (cut : Bool) (bytes : List Std.U8)
    (limit budget : Std.Usize) (ended : Bool) (charge : budget.val + 9 ≤ Std.Usize.max)
    (count : bytes.length ≤ Std.Usize.max) (split : Nat) :
    ∃ p, entry.read.Filter.new prev cut = ok p ∧
      Ended (drive limit budget ended bytes.length split bytes (cast p) (0#usize, (0#usize, 0#usize), none))
        (V2.Tail.run (prev.map Wait.byte) cut (bytes.map Wait.byte) limit.val budget.val ended) := by
  obtain ⟨p, init, out, vt, empty, previous, skipped, j⟩ := Tail.fresh prev cut
  have valid : Valid (cast p) (0#usize, 0#usize) "" budget := by
    refine ⟨⟨"", by simp [cast, out], rfl⟩, ?_, ?_, ?_⟩
    · simp [Text.Buffered, state, cast, empty]
    · simp [cast, out, j, V2.Json.textBytes]
    · simp [cast, j]
  have seen : initial (prev.map Wait.byte) cut =
      .more (sample (cast p) 0#usize (0#usize, 0#usize) "" none) := by
    simp [state, sample, cast, initial, Wait.phase, vt, out, empty, previous, skipped]
    rfl
  have first : Fits budget.val 0 (initial (prev.map Wait.byte) cut) := by
    simp [initial, Fits, V2.Json.textBytes, Scan.openGroup]
  rw [seen] at first
  refine ⟨p, init, ?_⟩
  unfold V2.Tail.run
  rw [seen]
  exact fold limit budget ended bytes (cast p) 0#usize (0#usize, 0#usize) none "" valid first charge
    (by simpa using count) split bytes.length le_rfl

end TailCaller
