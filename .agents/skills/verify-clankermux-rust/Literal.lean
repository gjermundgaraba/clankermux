import Trim
open Aeneas Aeneas.Std Result entry entry.plain
namespace Wait

theorem firstSome {hay needle : List Std.U8} {i : Nat} (h : first hay needle = some i) :
    needle <+: hay.drop i ∧ ∀ j < i, ¬ needle <+: hay.drop j := by
  simp [first] at h
  refine ⟨h.1, fun j hj => ?_⟩
  simp [← List.isPrefixOf_iff_prefix, h.2.2 j hj]

private theorem firstNone {hay needle : List Std.U8} (h : first hay needle = none)
    (nonempty : needle ≠ []) : ∀ i, ¬ needle <+: hay.drop i := by
  simp [first] at h
  intro i
  by_cases inside : i ≤ hay.length
  · exact h i inside
  · simp [List.drop_of_length_le (show hay.length ≤ i by omega), nonempty]

theorem findText (p : Plain) (text : alloc.vec.Vec Std.U8) (new : Std.Usize)
    (nonempty : text.val ≠ []) (bound : p.searched.val ≤ p.bytes.val.length)
    (space : p.bytes.val.length < Std.Usize.max) :
    ∃ found k, p.find (.Text text) new = ok (found, {p with searched := k}) ∧
      k.val = p.bytes.val.length + 1 - text.val.length ∧
      found.map (fun r => (r.1.val, r.2.val)) =
        (first (p.bytes.val.drop p.searched.val) text.val).map
          (fun i => (p.searched.val + i, p.searched.val + i + text.val.length)) := by
  obtain ⟨s, index, suffix⟩ : ∃ s,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
        p.bytes {start := p.searched} = ok s ∧ s.val = p.bytes.val.drop p.searched.val := by
    have h := alloc.vec.Vec.index_RangeFrom_spec p.bytes {start := p.searched} bound
    cases r : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
        p.bytes {start := p.searched} <;> simp [r] at h ⊢
    exact h.1
  obtain ⟨n, inc, count⟩ := checkedSum (alloc.vec.Vec.len p.bytes) 1#usize
    (n := p.bytes.val.length + 1) (by scalar_tac) (by simp)
  let k := core.num.Usize.saturating_sub n (alloc.vec.Vec.len text)
  have frontier : k.val = p.bytes.val.length + 1 - text.val.length := by
    simp [k, core.num.Usize.saturating_sub, satVal, count]
  simp only [Plain.find, index, bind_ok, memchr_1.memmem.find, suffix, alloc.vec.Vec.deref, Slice.from_val]
  cases hit : first (p.bytes.val.drop p.searched.val) text.val with
  | none =>
    exact ⟨none, k, by simp [core.option.Option.map, inc, k, lift], frontier, rfl⟩
  | some i =>
    have len := (firstSome hit).1.length_le
    simp only [List.length_drop] at len
    have pos := List.length_pos_of_ne_nil nonempty
    have fits : UScalar.inBounds .Usize i := by scalar_tac
    let offset := UScalar.ofNatCore i fits
    have relative : offset.val = i := UScalar.ofNatCore_val_eq fits
    obtain ⟨a, start, av⟩ := checkedSum p.searched offset
      (n := p.searched.val + i) (by scalar_tac) (by rw [relative])
    obtain ⟨b, finish, bv⟩ := checkedSum a (alloc.vec.Vec.len text)
      (n := p.searched.val + i + text.val.length) (by scalar_tac) (by simp [av])
    refine ⟨some (a, b), k, ?_, frontier, by simp [av, bv]⟩
    have mk : UScalar.tryMk .Usize i = ok offset := checkedMk fits
    simp [mk, core.option.Option.map,
      Plain.find.closure.Insts.CoreOpsFunctionFnOnceTupleUsizePairUsizeUsize.call_once,
      start, finish, inc, k, lift]

def NoMatch (h needle : List Std.U8) : Prop := ∀ i, ¬ needle <+: h.drop i

private theorem noMatchBeforeFrontier {old needle : List Std.U8} (more : List Std.U8)
    (miss : NoMatch old needle) {i : Nat} (hi : i < old.length + 1 - needle.length) :
    ¬ needle <+: (old ++ more).drop i := by
  rw [List.drop_append_of_le_length (by omega), List.prefix_iff_eq_take,
    List.take_append_of_le_length (by rw [List.length_drop]; omega), ← List.prefix_iff_eq_take]
  exact miss i

theorem firstOverlap {old needle : List Std.U8} (more : List Std.U8)
    (valid : 0 < needle.length) (miss : NoMatch old needle) :
    let F := old.length + 1 - needle.length
    first (old ++ more) needle = (first ((old ++ more).drop F) needle).map (F + ·) := by
  intro F
  have split : (old ++ more).length + 1 = F + (((old ++ more).drop F).length + 1) := by
    rw [List.length_drop, List.length_append]
    unfold F
    omega
  have skipped : (List.range F).find? (fun i => needle.isPrefixOf ((old ++ more).drop i)) = none := by
    rw [List.find?_eq_none]
    intro i hi
    rw [List.isPrefixOf_iff_prefix]
    exact noMatchBeforeFrontier more miss (List.mem_range.mp hi)
  unfold first
  rw [split, List.range_add, List.find?_append, skipped, List.find?_map]
  simp only [Option.none_or, Function.comp_def, List.drop_drop]

def armed (w : Waiter) (needle : Needle) : Search := ⟨⟨some needle⟩, w.scanned, w.plain⟩

theorem scanLiteral (w : Waiter) (start : Std.U64) (chunk : alloc.vec.Vec Std.U8)
    (needle : Needle) :
    (armed w needle).scan (some (start, chunk)) = (do
      let input ← w.scan start chunk
      let (found, p) ← input.2.plain.find needle input.1
      if found.isNone then
        let q ← p.trim
        ok (found, armed {input.2 with plain := q} needle)
      else ok (found, armed {input.2 with plain := p} needle)) := by
  simp [armed, Search.scan, Waiter.scan, entry.core.option.Option.as_ref,
    entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.unwrap_or,
    _root_.Aeneas.Std.core.option.Option.is_none, lift]

structure Pending (w : Waiter) (needle h : List Std.U8) (pos : List Nat) (d : Nat) : Prop where
  size : h.length = pos.length
  bytes : w.plain.bytes.val = h.drop d
  writer : Writer w.plain (pos.drop d) w.scanned
  missed : NoMatch h needle
  frontier : d + w.plain.searched.val = h.length + 1 - needle.length

theorem beginSearch (start : Std.U64) (needle : List Std.U8) (valid : 0 < needle.length) :
    ∃ p, Plain.Insts.CoreDefaultDefault.default = ok p ∧ p.vt = .Ground ∧
      Pending ⟨start, p⟩ needle [] [] 0 := by
  obtain ⟨p, init, ground, frontier, writer⟩ := emptyWriter start
  refine ⟨p, init, ground, rfl, List.eq_nil_of_length_eq_zero writer.size, writer, ?_, ?_⟩
  · intro i h
    have := h.length_le
    simp only [List.drop_nil, List.length_nil] at this
    omega
  · simp [frontier]; omega

theorem missTrim {p : Plain} {start : Std.U64} {h n : List Std.U8} {xs d}
    (a : Pending ⟨start,p⟩ n h xs d) (limit : n.length ≤ 131073) :
    ∃ q k, p.trim = ok q ∧ q.vt = p.vt ∧ Pending ⟨start,q⟩ n h xs k := by
  by_cases small : p.bytes.val.length ≤ 262144
  · exact ⟨p, d, belowLimit p small, rfl, a⟩
  have eq := a.bytes
  have w : Writer p (xs.drop d) start := a.writer
  change p.bytes.val = _ at eq
  obtain ⟨q, done, ⟨bs, _, next, vt, _⟩, _, writer⟩ := trimText w (by rw [← w.size]; omega)
  refine ⟨q, d + ((xs.drop d).length - 131072), done, vt, a.size, ?_, ?_, a.missed, ?_⟩
  · simp [bs, eq, List.drop_drop]
  · simpa only [List.drop_drop] using writer
  · have F := a.frontier
    change d + p.searched.val = _ at F
    simp only [eq, List.length_drop] at small
    simp only [next, List.length_drop, ← a.size]
    omega

private theorem byteBound (v : vt.Vt) (start : Nat) (chunk : List Std.U8) :
    (filtered v start chunk).2.1.length ≤ chunk.length := by
  induction chunk generalizing v start with
  | nil => simp [filteredNil]
  | cons b tail ih =>
    specialize ih (vtStep v b).2 (start + 1)
    rw [filtered]
    split <;> simp only [List.length_cons] <;> omega

theorem literalStep {w h xs d} (text : alloc.vec.Vec Std.U8)
    (valid : 0 < text.val.length) (limit : text.val.length ≤ 131073)
    (prior : Pending w text.val h xs d)
    (chunk : alloc.vec.Vec Std.U8) (last : Std.U64)
    (total : last.val = w.scanned.val + chunk.val.length)
    (space : w.plain.bytes.val.length + chunk.val.length < Std.Usize.max) :
    let r := filtered w.plain.vt w.scanned.val chunk.val
    let history := h ++ r.2.1
    let positions := xs ++ r.2.2
    ∃ found q, (armed w (.Text text)).scan (some (w.scanned, chunk)) = ok (found, armed q (.Text text)) ∧
      q.scanned = last ∧ q.plain.vt = r.1 ∧
      match found with
      | none => ∃ k, Pending q text.val history positions k
      | some (i,j) => first history text.val = some (d + i.val) ∧
          j.val = i.val + text.val.length ∧
          j.val ≤ (positions.drop d).length ∧ q.plain.bytes.val = history.drop d ∧
          Writer q.plain (positions.drop d) q.scanned ∧
          ∃ offset after, q.resolve i j = ok (offset, after) ∧
            MatchOffsets (positions.drop d) last i j offset after := by
  intro r history positions
  obtain ⟨before, ⟨stop,p⟩, scan, _, finish, vt, bytes, saved, writer⟩ :=
    contiguous prior.writer chunk space.le last total
  change stop = last at finish
  subst stop
  change p.bytes.val = w.plain.bytes.val ++ r.2.1 at bytes
  change p.searched = w.plain.searched at saved
  change Writer p (xs.drop d ++ r.2.2) last at writer
  have F := prior.frontier
  have bound : d ≤ h.length := by omega
  have posbound : d ≤ xs.length := by rw [← prior.size]; exact bound
  have len : p.bytes.val.length < Std.Usize.max := by
    have few : r.2.1.length ≤ chunk.val.length := byteBound ..
    rw [bytes, List.length_append]
    omega
  have suffix : p.bytes.val = history.drop d := by
    rw [bytes, prior.bytes, List.drop_append_of_le_length bound]
  have index : p.searched.val ≤ p.bytes.val.length := by
    rw [saved, suffix, List.length_drop, List.length_append]
    omega
  have sz : history.length = positions.length := by
    have lengths := writer.size
    rw [suffix, List.length_drop, List.length_append, List.length_append, List.length_drop] at lengths
    simp only [history, positions, List.length_append]
    omega
  have overlap := firstOverlap r.2.1 valid prior.missed
  dsimp only at overlap
  rw [← F, ← saved, ← List.drop_drop, ← suffix] at overlap
  have nonempty := List.ne_nil_of_length_pos valid
  obtain ⟨found, k, call, frontier, result⟩ := findText p text before nonempty index len
  let post := {p with searched := k}
  have updated : Writer post (positions.drop d) last := by
    rw [List.drop_append_of_le_length posbound]
    exact ⟨⟨writer.size, writer.bounded, writer.increasing, writer.sorted, writer.starts, writer.covers⟩, writer.next⟩
  rw [scanLiteral, scan, bind_ok]
  simp only [call, bind_ok]
  cases found with
  | none =>
    have miss : first history text.val = none := by
      rw [overlap]
      cases e : first (p.bytes.val.drop p.searched.val) text.val <;> simp_all only
        [Option.map_none, Option.map_some, reduceCtorEq]
    have a : Pending ⟨last,post⟩ text.val history positions d := by
      refine ⟨sz, suffix, updated, firstNone miss nonempty, ?_⟩
      change d + k.val = _
      rw [frontier, suffix, List.length_drop, List.length_append]
      omega
    obtain ⟨q, n, done, same, pending⟩ := missTrim a limit
    refine ⟨none, ⟨last,q⟩, ?_, rfl, same.trans vt, n, pending⟩
    simp [post] at done
    simp [done]
  | some pair =>
    obtain ⟨i,j⟩ := pair
    have hit : first history text.val = some (d + i.val) ∧ j.val = i.val + text.val.length := by
      rw [overlap]
      cases e : first (p.bytes.val.drop p.searched.val) text.val <;>
        simp [e] at result ⊢
      simp [result, Nat.add_assoc]
    have length := (firstSome hit.1).1.length_le
    rw [List.length_drop] at length
    have endPos : j.val ≤ (positions.drop d).length := by
      rw [List.length_drop, ← sz]
      omega
    refine ⟨some (i,j), ⟨last,post⟩, ?_, rfl, vt, hit.1, hit.2, endPos, suffix, updated, ?_⟩
    · simp [post]
    · exact resolveOffsets (w := ⟨last,post⟩) updated.toMapped i j (by omega) endPos

namespace Example

private def pin := alloc.vec.Vec.from [112#u8, 105#u8, 110#u8] (by scalar_tac)
private def g := alloc.vec.Vec.from [103#u8] (by scalar_tac)
private def ping := alloc.vec.Vec.from [112#u8, 105#u8, 110#u8, 103#u8] (by scalar_tac)

theorem splitLiteral :
    ∃ p q r i j offset after,
      Plain.Insts.CoreDefaultDefault.default = ok p ∧
      (armed ⟨100#u64,p⟩ (.Text ping)).scan (some (100#u64, pin)) = ok (none, armed q (.Text ping)) ∧
      (armed q (.Text ping)).scan (some (103#u64, g)) = ok (some (i,j), armed r (.Text ping)) ∧
      r.resolve i j = ok (offset,after) ∧ offset.val = 100 ∧ after.val = 104 := by
  have valid : 0 < ping.val.length := by simp [ping]
  have limit : ping.val.length ≤ 131073 := by simp [ping]
  obtain ⟨p, init, ground, start⟩ := beginSearch 100#u64 ping.val valid
  obtain ⟨found,q,firstCall,stop,vt,one⟩ := literalStep ping valid limit start pin 103#u64
    (by simp [pin]) (by simpa [start.bytes, pin] using (show 3 < Std.Usize.max by scalar_tac))
  have left : filtered p.vt 100 pin.val = (.Ground,pin.val,[100,101,102]) := by rw [ground]; rfl
  simp only [show (100#u64).val = 100 by rfl, left, List.nil_append] at vt one
  cases found with
  | some a =>
    have miss : first pin.val ping.val = none := by decide +kernel
    simp [miss] at one
  | none =>
    obtain ⟨d,h⟩ := one
    have zero := h.frontier
    simp [ping,pin] at zero
    obtain ⟨rfl, _⟩ := zero
    obtain ⟨found,r,secondCall,_,_,two⟩ := literalStep ping valid limit h g 104#u64
      (by simp [stop,g]) (by simp [h.bytes, g, pin]; scalar_tac)
    rw [stop] at secondCall two
    have right : filtered q.plain.vt (103#u64).val g.val = (.Ground,g.val,[103]) := by rw [vt]; rfl
    rw [right] at two
    cases found with
    | none =>
      obtain ⟨_, pending⟩ := two
      exact False.elim (pending.missed 0 (by exact List.prefix_refl _))
    | some pair =>
      obtain ⟨i,j⟩ := pair
      obtain ⟨hit, len, _, _, _, offset, after, resolve, range⟩ := two
      have answer : first (pin.val ++ g.val) ping.val = some 0 := by decide +kernel
      rw [answer] at hit
      have idx : i.val = 0 := by simpa using hit.symm
      refine ⟨p,q,r,i,j,offset,after,init,firstCall,secondCall,resolve,?_⟩
      simpa [MatchOffsets, idx, len, raw, ping] using range
end Example

end Wait
