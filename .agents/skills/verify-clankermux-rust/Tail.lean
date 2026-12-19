import Filter
open Aeneas Aeneas.Std Result entry entry.read
namespace Tail

def safe (b : Std.U8) : Bool :=
  32 ≤ b.val && b.val ≤ 126 && b.val != 34 && b.val != 92

def appended (p q : Filter) (xs : List Std.U8) :=
  q.out = p.out ++ String.ofList (xs.map (fun b => Char.ofNat b.val)) ∧
    q.json.val = p.json.val + xs.length ∧
    q.previous = xs.getLast?.or p.previous ∧
    q.vt = p.vt ∧ q.utf8 = p.utf8 ∧ q.skip_cut = p.skip_cut

theorem plainPredicate (b : Std.U8) :
    Filter.plain.closure.Insts.CoreOpsFunctionFnTupleU8Bool.call () b = ok (safe b) := by
  simp [Filter.plain.closure.Insts.CoreOpsFunctionFnTupleU8Bool.call,
    core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
    core.cmp.impls.PartialOrdU8.le, safe]
  split <;> simp_all
  split <;> simp_all
  split
  · simp [UScalar.val]
  · simp [UScalar.val]
  · rename_i _ h₁ h₂
    have hq : b.val ≠ 34 := fun e => h₁ (UScalar.eq_of_val_eq e)
    have hb : b.val ≠ 92 := fun e => h₂ (UScalar.eq_of_val_eq e)
    simp [hq, hb]

theorem plain (p : Filter) (s : Slice Std.U8)
    (room : UScalar.inBounds .Usize (p.json.val + (s.val.takeWhile safe).length)) :
    ∃ n q, p.plain s = ok (n, q) ∧ n.val = (s.val.takeWhile safe).length ∧
      appended p q (s.val.takeWhile safe) := by
  obtain ⟨n, run, hn⟩ := Wait.prefixLength
    Filter.plain.closure.Insts.CoreOpsFunctionFnTupleU8Bool s () safe plainPredicate
  rw [Filter.plain, run, bind_ok]
  by_cases pos : 0 < n.val
  · rw [ite_eq_left (show n > 0#usize from pos)]
    have hlen : n.val ≤ s.val.length := hn ▸ (List.takeWhile_prefix safe).length_le
    have take : s.val.take n.val = s.val.takeWhile safe := by
      rw [hn, ← List.prefix_iff_eq_take.mp (List.takeWhile_prefix safe)]
    have ascii : (s.val.takeWhile safe).all (fun b => b.val < 128) := by
      refine List.all_eq_true.mpr fun b hb => ?_
      have := List.all_eq_true.mp (List.all_takeWhile (l := s.val) (p := safe)) b hb
      simp [safe] at this ⊢
      omega
    obtain ⟨j, sum, hj⟩ := checkedSum p.json n room (by rw [hn])
    obtain ⟨i, sub, hi⟩ := checkedDiff n 1#usize pos
    simp at hi
    have lt : n.val - 1 < s.val.length := by omega
    have last : (s.val.takeWhile safe).getLast? = some s.val[n.val - 1] := by
      rw [List.getLast?_eq_getElem?, ← hn, ← take, List.getElem?_take,
        ite_eq_left (by omega), List.getElem?_eq_getElem lt]
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, hlen, List.slice, take,
      core.str.converts.from_utf8, Str, -List.all_eq_true, ascii, core.result.Result.expect,
      alloc.string.String.push_str, sum, sub, Slice.index_usize, hi, List.getElem?_eq_getElem lt,
      appended, last, hj]
    exact hn
  · rw [ite_eq_right (show ¬ n > 0#usize from pos)]
    have empty : s.val.takeWhile safe = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨n, p, rfl, hn, by simp [appended, empty]⟩

theorem fresh (previous : Option Std.U8) (cut : Bool) :
    ∃ p, Filter.new previous cut = ok p ∧ p.out = "" ∧ p.vt = .Ground ∧ p.utf8.val = [] ∧
      p.previous = previous ∧ p.skip_cut = cut ∧ p.json.val = 0 := by
  simp [Filter.new, alloc.string.String.new, alloc.vec.Vec.new]

theorem window (p : Filter) (s : Slice Std.U8) (used max budget : Std.Usize)
    (more : used.val < max.val) (fits : p.json.val ≤ budget.val) :
    let input := s.val.take (min (max.val - used.val) (budget.val - p.json.val))
    let text := input.takeWhile safe
    ∃ n q, p.plain_window s used max budget = ok (n, q) ∧ n.val = text.length ∧
      appended p q text ∧ used.val + n.val ≤ max.val ∧ q.json.val ≤ budget.val := by
  obtain ⟨m, sub, mv⟩ := checkedDiff max used more.le
  obtain ⟨b, dec, bv⟩ := checkedDiff budget p.json fits
  let k := core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min s.len m) b
  have kv : k.val = min s.val.length (min (max.val - used.val) (budget.val - p.json.val)) := by
    simp [k, mv, bv, Nat.min_assoc]
  have valid : k.val ≤ s.length := by simp [kv]
  let t := Slice.from (s.val.slice 0 k.val) (by scalar_tac)
  have tv : t.val = s.val.take (min (max.val - used.val) (budget.val - p.json.val)) := by
    simp [t, List.slice, kv, ← List.take_take]
  have low := (List.takeWhile_prefix (l := t.val) safe).length_le
  have len : t.val.length = k.val := by simp [tv, kv, Nat.min_comm]
  obtain ⟨n, q, run, count, changed⟩ := plain p t (by scalar_tac)
  have charge := changed.2.1
  dsimp only
  rw [← tv]
  refine ⟨n, q, ?_, count, changed, by omega, by omega⟩
  simp only [Filter.plain_window, sub, dec, bind_ok, lift]
  change (core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨k⟩ s >>= fun x => p.plain x) = _
  rw [core.slice.index.SliceIndexRangeToUsizeSlice.index, ite_eq_left valid, bind_tc_eq, bind_ok]
  exact run

namespace Example

private def block := List.replicate 16 120#u8
private def input := Slice.from (block ++ [34#u8]) (by simp [block]; scalar_tac)
private def quote := Slice.from [34#u8] (by scalar_tac)

theorem beforeQuote :
    ∃ p n q m r, Filter.new (some 13#u8) false = ok p ∧
      p.plain_window input 0#usize 17#usize 17#usize = ok (n, q) ∧ n.val = 16 ∧
      q.out = "xxxxxxxxxxxxxxxx" ∧ q.json.val = 16 ∧ q.previous = some 120#u8 ∧
      q.plain_window quote 16#usize 17#usize 17#usize = ok (m, r) ∧
      m.val = 0 ∧ r.out = q.out ∧ r.json.val = 16 ∧ r.previous = some 120#u8 := by
  obtain ⟨p, init, out, _, _, _, _, cost⟩ := fresh (some 13#u8) false
  obtain ⟨n, q, run, len, step, _⟩ := window p input 0#usize 17#usize 17#usize
    (by simp) (by simp [cost])
  have first : ((input.val.take 17).takeWhile safe) = block := by
    simp only [input, Slice.from_val]
    rfl
  simp [cost, first] at len step
  have paid : q.json.val = 16 := by rw [step.2.1, cost]; rfl
  have last : q.previous = some 120#u8 := by rw [step.2.2.1]; rfl
  obtain ⟨m, r, again, empty, stop, _⟩ := window q quote 16#usize 17#usize 17#usize
    (by simp) (by simp [paid])
  have rejected : ((quote.val.take 1).takeWhile safe) = [] := by
    simp only [quote, Slice.from_val]
    rfl
  simp [paid, rejected, appended, last] at empty stop
  exact ⟨p, n, q, m, r, init, run, len, by rw [step.1, out, String.empty_append]; rfl,
    paid, last, again, empty, stop.1, stop.2.1, stop.2.2.1⟩

end Example

end Tail
