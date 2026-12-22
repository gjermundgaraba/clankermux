import V2.Activity
import KeyScanProof
import ActivityModel.Funs

open Aeneas Aeneas.Std Result sizing
open sizing.activity (Activity ActivityState)
open V2.Client.Activity

namespace ActivityProof

abbrev Bytes := alloc.vec.Vec Std.U8

def fresh : Activity := ⟨alloc.vec.Vec.new _, .Keys⟩

def valid (s : Activity) : Prop :=
  match s.state with
  | .Keys => s.partial.val.length < 64
  | .Paste n => s.partial.val = [] ∧ n.val < 6
  | _ => s.partial.val = []

def view (s : Activity) : V2.Client.Activity.State :=
  match s.state with
  | .Keys => if s.partial.val = [] then .ready else .escape (s.partial.val.map U8.bv)
  | .Mouse n more => if more then .continuation n.val else .mouse n.val
  | .LongCsi => .oversized
  | .MaybeReply kind => .ambiguous kind.bv
  | .Reply => .reply
  | .Paste n => .paste (pasteEnd.drop n.val)

def matchesStep (result : Result (Bool × Activity)) (expected : Bool × State) : Prop :=
  ∃ t, result = ok (expected.1, t) ∧ valid t ∧ view t = expected.2

theorem start : sizing.initial = ok fresh ∧ valid fresh ∧ view fresh = .ready := by
  refine ⟨?_,Nat.zero_lt_succ _,rfl⟩
  simp [initial,Activity.Insts.CoreDefaultDefault.default,ActivityState.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default,fresh]

private theorem plain (v : Bytes) (b : Std.U8) (empty : v.val = []) :
    Activity.key ⟨v,.Keys⟩ b = ok (true, ⟨v,.Keys⟩) := by
  rw [Activity.key]
  simp [alloc.vec.Vec.is_empty,empty]

private theorem reply (v : Bytes) (b : Std.U8) (empty : v.val = []) (notEsc : b ≠ 27#u8) :
    matchesStep (Activity.feed ⟨v,.Reply⟩ b) (feed .reply b.bv) := by
  have esc : b.val ≠ 27 := fun h => notEsc (UScalar.eq_of_val_eq h)
  simp [Activity.feed, notEsc, feed, esc, plain _ _ empty]
  split <;> simp [matchesStep, valid, view, empty] <;> try decide

  rename_i h7 h24 h26 h13 h10
  simp [show b.val ≠ 7 from fun e => h7 (UScalar.eq_of_val_eq e),
    show b.val ≠ 24 from fun e => h24 (UScalar.eq_of_val_eq e),
    show b.val ≠ 26 from fun e => h26 (UScalar.eq_of_val_eq e),
    show b.val ≠ 13 from fun e => h13 (UScalar.eq_of_val_eq e),
    show b.val ≠ 10 from fun e => h10 (UScalar.eq_of_val_eq e)]

private theorem oversized (v : Bytes) (b : Std.U8) (empty : v.val = []) (notEsc : b ≠ 27#u8) :
    matchesStep (Activity.feed ⟨v,.LongCsi⟩ b) (feed .oversized b.bv) := by
  have esc : b.val ≠ 27 := fun h => notEsc (UScalar.eq_of_val_eq h)
  simp [Activity.feed, notEsc, feed, esc, core.ops.range.RangeInclusive.new,
    core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdU8.le]
  by_cases lo : 32 ≤ b.val <;> by_cases hi : b.val ≤ 63 <;> simp [lo, hi, matchesStep, valid, view, empty]

private theorem restart (v : Bytes) (state : ActivityState)
    (ordinary : ∀ n, state ≠ .Paste n) :
    matchesStep (Activity.feed ⟨v,state⟩ 27#u8) (feed (view ⟨v,state⟩) (27#u8).bv) := by
  cases state
  case Paste n => exact False.elim (ordinary n rfl)
  all_goals simp [Activity.feed,alloc.vec.Vec.clear, alloc.vec.Vec.push, matchesStep, valid, view, feed,
      show 0 < U32.max by scalar_tac]
  all_goals split_ifs <;> simp

private theorem ambiguous (v : Bytes) (b tag : Std.U8) (empty : v.val = []) (notEsc : b ≠ 27#u8) :
    matchesStep (Activity.feed ⟨v,.MaybeReply tag⟩ b) (feed (.ambiguous tag.bv) b.bv) := by
  have esc : b.val ≠ 27 := fun h => notEsc (UScalar.eq_of_val_eq h)
  simp [Activity.feed, notEsc, feed, esc, plain _ _ empty, starter, sizing.core.num.U8.is_ascii_digit]
  split
  case h_3 =>
    rename_i a c
    have ne : tag.val ≠ 93 := fun h => a (UScalar.eq_of_val_eq h)
    have ne' : tag.val ≠ 80 := fun h => c (UScalar.eq_of_val_eq h)
    split <;> try contradiction
    by_cases h : b = 71#u8 <;> simp [h, matchesStep, valid, view, empty]; grind
  all_goals
    by_cases hd : 48 ≤ b.val ∧ b.val ≤ 57 <;>
      simp [hd, matchesStep, valid, view, empty, show (93#8#uscalar : Std.U8).val = 93 from rfl,
        show (80#8#uscalar : Std.U8).val = 80 from rfl]
  all_goals split <;> simp [empty] <;> try decide
  all_goals
    rename_i i j
    grind [UScalar.eq_of_val_eq]

private theorem paste (v : Bytes) (b : Std.U8) (n : Std.Usize) (small : n.val < 6) (empty : v.val = []) :
    matchesStep (Activity.feed ⟨v,.Paste n⟩ b) (feed (.paste (pasteEnd.drop n.val)) b.bv) := by
  have which : n = 0#usize ∨ n = 1#usize ∨ n = 2#usize ∨ n = 3#usize ∨ n = 4#usize ∨ n = 5#usize := by scalar_tac
  have eq (a b : Std.U8) : a = b ↔ a.val = b.val := ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩
  have digit (x : BitVec 8) : x = b.bv ↔ b.val = x.toNat := by
    rw [← BitVec.toNat_inj]; exact eq_comm
  have stop : (Array.make 6#usize [27#u8,91#u8,50#u8,48#u8,49#u8,126#u8]).to_slice.len = 6#usize := rfl
  have plus (x y : Std.Usize) (h : x.val + 1 = y.val) : x + 1#usize = ok y := by
    obtain ⟨a,e,v⟩ := checkedSum x 1#usize (n := y.val) (by scalar_tac) h
    exact (UScalar.eq_of_val_eq v : a = y) ▸ e
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Activity.feed, Array.index_usize, feed, pasteEnd, lift, stop, eq, digit, core.convert.num.FromUsizeBool.from]
  all_goals split_ifs <;> simp_all [matchesStep,valid,view,pasteEnd,
    plus 0#usize 1#usize rfl,
    plus 1#usize 2#usize rfl,
    plus 2#usize 3#usize rfl,
    plus 3#usize 4#usize rfl,
    plus 4#usize 5#usize rfl,
    plus 5#usize 6#usize rfl]

set_option maxRecDepth 2048 in
private theorem continuation (b : Std.U8) :
    b &&& 192#u8 = 128#u8 ↔ 128 ≤ b.val ∧ b.val ≤ 191 := by
  have table : ∀ i : Fin 256, ((⟨(BitVec.ofFin i)⟩ : Std.U8) &&& 192#u8 = 128#u8 ↔
      128 ≤ i.val ∧ i.val ≤ 191) := by decide +kernel
  exact table b.bv.toFin

private theorem mouse (v : Bytes) (b n : Std.U8) (more : Bool)
    (empty : v.val = []) (notEsc : b ≠ 27#u8) :
    matchesStep (Activity.feed ⟨v,.Mouse n more⟩ b)
      (feed (view ⟨v,.Mouse n more⟩) b.bv) := by
  have esc : b.val ≠ 27 := fun h => notEsc (UScalar.eq_of_val_eq h)
  by_cases zero : n = 0#u8
  · subst n
    cases more <;> simp [Activity.feed, notEsc, view, feed, esc, lift, continuation,
      mouseByte, plain _ _ empty] <;> (try split_ifs) <;> simp [matchesStep,valid,view,empty]
  have pos : n.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
  obtain ⟨x,run,next⟩ := checkedDiff n 1#u8 (by scalar_tac)
  cases more <;> simp [Activity.feed, notEsc, view, feed, esc, lift, continuation,
    mouseByte, zero, pos, run, core.ops.range.RangeInclusive.new,
    core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdU8.le]
  all_goals split_ifs <;> simp_all [matchesStep,valid,view]

def KeyCorrect := ∀ (v : Bytes) (b : Std.U8), v.val ≠ [] → v.val.length < 64 → b ≠ 27#u8 →
  matchesStep (Activity.key ⟨v,.Keys⟩ b) (feed (.escape (v.val.map U8.bv)) b.bv)

theorem one (keys : KeyCorrect) (s : Activity) (b : Std.U8) (good : valid s) :
    matchesStep (s.feed b) (feed (view s) b.bv) := by
  rcases s with ⟨v,state⟩
  by_cases isPaste : ∃ n, state = .Paste n
  · obtain ⟨n,rfl⟩ := isPaste
    simp only [valid] at good
    exact paste _ _ _ good.2 good.1
  by_cases esc : b = 27#u8
  · subst b; exact restart _ _ (not_exists.mp isPaste)
  cases state with
  | Mouse n more => exact mouse _ _ _ _ good esc
  | Reply => exact reply _ _ good esc
  | MaybeReply tag => exact ambiguous _ _ _ good esc
  | LongCsi => exact oversized _ _ good esc
  | Paste n => exact False.elim (isPaste ⟨n,rfl⟩)
  | Keys =>
    by_cases empty : v.val = []
    · have h : b.val ≠ 27 := fun h => esc (UScalar.eq_of_val_eq h)
      simp [Activity.feed, esc, plain _ _ empty, matchesStep, valid, view, feed, h, empty]
    · simpa [Activity.feed, esc, view, empty] using keys v b empty good esc

abbrev Cursor := core.slice.iter.Iter Std.U8

def pending (it : Cursor) := it.slice.val.drop it.i

private theorem advance (it : Cursor) :
    ∃ rest, core.slice.iter.IteratorSliceIter.next it = ok ((pending it).head?, rest) ∧
      pending rest = (pending it).tail := by
  unfold core.slice.iter.IteratorSliceIter.next pending
  split
  next h =>
    refine ⟨⟨it.slice, it.i + 1⟩, ?_, ?_⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem (show it.i < it.slice.val.length from h)]
      rfl
    · simp [List.tail_drop]
  next h =>
    refine ⟨it, ?_, ?_⟩ <;> simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]

theorem fold (keys : KeyCorrect) (s : Activity) (good : valid s) (it : Cursor)
    (xs : List Std.U8) (same : pending it = xs) (prior : Bool) :
    let expected := typed (view s) (xs.map U8.bv)
    matchesStep (Activity.typed_loop it s prior) (prior || expected.1, expected.2) := by
  induction xs generalizing s it prior with
  | nil =>
    obtain ⟨rest, ran, _⟩ := advance it
    rw [Activity.typed_loop, ran, same]
    simp [typed, matchesStep, good]
  | cons b bs ih =>
    obtain ⟨rest, ran, next⟩ := advance it
    rw [same] at next
    obtain ⟨t, step, ready, after⟩ := one keys s b good
    rw [Activity.typed_loop, ran, same]
    simpa [step, typed, after, Bool.or_assoc] using ih t ready rest next (prior || (feed (view s) b.bv).1)

theorem batch (keys : KeyCorrect) (s : Activity) (good : valid s) (xs : Slice Std.U8) :
    matchesStep (s.typed xs) (typed (view s) (xs.val.map U8.bv)) := by
  simpa [Activity.typed, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.slice.Slice.iter] using fold keys s good ⟨xs,0⟩ xs.val rfl false

end ActivityProof
