import ActivityGuards
import KeyEventProof

open Aeneas Aeneas.Std Result sizing
open sizing.activity (Activity ActivityState)
open V2.Client.Activity

namespace ActivityProof

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

private theorem pair (v w : Bytes) (x y : Std.U8) (bytes : w.val = [x,y]) :
    matchesStep (finish ⟨v,.Keys⟩ w) (complete (w.val.map U8.bv)) := by
  let s : Chunk := alloc.vec.Vec.deref w
  have same : s.val = [x,y] := by simp [s,alloc.vec.Vec.deref,bytes]
  obtain ⟨invalid,string,ignored⟩ := prefixGuards s x y [] same
  obtain ⟨mouse,ss⟩ := singleGuards s x y [] same
  obtain ⟨paste,ending⟩ := pasteGuards s x y [] same
  have two : Slice.len s = 2#usize := (lengthEq ..).mpr (by simp [same])
  have kitty : check_kitty s = ok false := by simp [check_kitty,two]
  have fn : check_functional s = ok false := by simp [check_functional,two]
  have short : check_shorter s = ok false := by simp [check_shorter,two]
  have asSlice : sizing.alloc.vec.Vec.as_slice alloc.alloc.Global w = ok s := rfl
  simp only [finish,asSlice,bind_ok,invalid,string,ignored,mouse,ss,paste,
    ending,kitty,fn,short,(head _ _ _ _ same).2,two,alloc.vec.Vec.clear]
  simp [values,bytes,complete]

  split_ifs <;> simp [matchesStep,valid,view] <;> grind

private theorem csiAnswer (xs : V2.WireBytes) (ns : List Nat) (z : Nat) :
    csi xs (ns ++ [z]) =
      if ns ++ [z] = [77] then (false,.mouse 3)
      else if ns ++ [z] = [50,48,48,126] then (true,.paste pasteEnd)
      else if ns ++ [z] = [50,48,49,126] then (false,.ready)
      else if z = 117 then ((V2.Client.KeyEvent.key xs).isSome,.ready) else (functional z && keyParams ns,.ready) := by
  unfold csi
  split
  · simp_all
  · simp_all
  · simp_all
  · rename_i m p e
    simp [functional]
    split <;> simp_all
    rename_i h; rw [← h.2,List.reverse_reverse]

private theorem rest (v w : Bytes) (x y z : Std.U8) (ps : List Std.U8)
    (bytes : w.val = x :: y :: (ps ++ [z])) :
    matchesStep (finish ⟨v,.Keys⟩ w) (complete (w.val.map U8.bv)) := by
  let s : Chunk := alloc.vec.Vec.deref w
  have same : s.val = x :: y :: (ps ++ [z]) := by simp [s,alloc.vec.Vec.deref,bytes]
  obtain ⟨invalid,string,ignored⟩ := prefixGuards s x y _ same
  obtain ⟨mouse,ss⟩ := singleGuards s x y _ same
  obtain ⟨paste,ending⟩ := pasteGuards s x y _ same
  obtain ⟨kitty,fn⟩ := lastGuards s x y z ps same
  have short := shortGuard s x y z ps same
  have params := cut s x y z ps same
  have long : Slice.len s ≠ 2#usize := by rw [Ne, lengthEq];simp [same]
  have asSlice : sizing.alloc.vec.Vec.as_slice alloc.alloc.Global w = ok s := rfl
  obtain ⟨key,call,result,_⟩ := KeyEventProof.classified (alloc.vec.Vec.deref w)
  have sensor : vt.kitty_key (alloc.vec.Vec.deref w) =
      ok (key.map fun item => ⟨item.code,item.mods⟩) := by simp [vt.kitty_key,call]
  have classified : (V2.Client.KeyEvent.key (w.val.map U8.bv)).isSome = key.isSome := by
    simpa [KeyEventProof.raw,alloc.vec.Vec.deref] using congrArg Option.isSome result.symm
  simp only [finish,asSlice,bind_ok,invalid,string,ignored,mouse,ss,paste,
    ending,kitty,fn,short,long,params,alloc.vec.Vec.clear,sensor]
  have sameMap : (BitVec.toNat ∘ U8.bv) = UScalar.val := rfl
  rw [bytes] at classified
  simp [values,bytes,complete,sameMap]
  by_cases esc : x.val = 27
  · simp only [esc,↓reduceIte]
    by_cases csi : y.val = 91
    · simp [csi,csiAnswer]
      split_ifs <;> simp [matchesStep,valid,view,pasteEnd] <;> grind
    · by_cases alt : y.val = 79
      · cases ps <;> simp [alt,matchesStep,valid,view]
      · cases ps <;> simp [csi,alt,matchesStep,valid,view]
  · simp [esc,matchesStep,valid,view]

private theorem scan (s : Chunk) :
    ∃ span, vt.scan s false = ok span ∧
      vt.ActivityScan.Insts.CoreCmpPartialEqActivityScan.eq span .Incomplete =
        ok (decide (V2.Client.KeyScan.scan false (s.val.map U8.bv) = .incomplete)) := by
  obtain ⟨piece,call,same⟩ := KeyScanProof.classify s false
  rw [← same]
  cases piece <;> simp [vt.scan,call,KeyScanProof.view,vt.ActivityScan.Insts.CoreCmpPartialEqActivityScan.eq,vt.ActivityScan.read_discriminant]

private theorem finished (v w : Bytes) (room : 2 ≤ w.val.length) :
    matchesStep (finish ⟨v,.Keys⟩ w) (complete (w.val.map U8.bv)) := by
  rcases bytes : w.val with _|⟨x,_|⟨y,tail⟩⟩
  · simp [bytes] at room
  · simp [bytes] at room
  rw [← bytes]
  induction tail using List.reverseRecOn with
  | nil => exact pair _ _ _ _ bytes
  | append_singleton ps z _ => exact rest _ _ _ _ _ _ bytes

theorem keys : KeyCorrect := by
  intro v b ne room notEsc
  have small : v.val.length < Std.U32.max := by scalar_tac
  obtain ⟨w,push,bytes⟩ : ∃ w, alloc.vec.Vec.push v b = ok w ∧ w.val = v.val ++ [b] := by
    simp [alloc.vec.Vec.push,small]
  have enough : 2 ≤ w.val.length := by rw [bytes];cases e : v.val <;> simp_all
  obtain ⟨span,called,answer⟩ := scan (alloc.vec.Vec.deref w)
  have esc : b.val ≠ 27 := fun h => notEsc (UScalar.eq_of_val_eq h)
  simp only [original, keyBody, alloc.vec.Vec.is_empty,bind_ok,push,called,answer]
  have threshold : alloc.vec.Vec.len w = 64#usize ↔ 63 ≤ v.val.length := by scalar_tac
  have complete := finished v w enough
  simp [bytes] at complete
  simp only [threshold,alloc.vec.Vec.clear]
  simp [ne,feed,esc,alloc.vec.Vec.deref,bytes]
  split
  · split_ifs <;> simp [matchesStep,valid,view,bytes]; omega
  · exact complete

theorem safe (s : Activity) (b : Std.U8) (good : valid s) :
    matchesStep (s.feed b) (feed (view s) b.bv) := one keys s b good

theorem typedBatch (s : Activity) (good : valid s) (xs : Chunk) :
    matchesStep (s.typed xs) (typed (view s) (xs.val.map U8.bv)) := batch keys s good xs

noncomputable def reads : Activity → List Chunk → Result (List Bool × Activity)
  | s, [] => ok ([],s)
  | s, x :: xs => do
    let (first,t) ← s.typed x
    let (rest,u) ← reads t xs
    ok (first :: rest,u)

def inputs (xs : List Chunk) := xs.map fun x => x.val.map U8.bv

theorem partition (xs : List Chunk) (s : Activity) (good : valid s) :
    let expected := batches (view s) (inputs xs)
    ∃ t, reads s xs = ok (expected.1,t) ∧ valid t ∧ view t = expected.2 := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,good,rfl⟩
  | cons x xs ih =>
    obtain ⟨t,first,g,vt⟩ := typedBatch s good x
    obtain ⟨u,rest,gu,vu⟩ := ih t g
    exact ⟨u,by simp [inputs,reads,first,rest,vt,batches],gu,by simp [inputs,vu,vt,batches]⟩

theorem history (xs : List Chunk) :
    let expected := batches .ready (inputs xs)
    ∃ t, (do let s ← sizing.initial; reads s xs) = ok (expected.1,t) ∧
      valid t ∧ view t = expected.2 := by
  rw [start.1,bind_ok]
  exact partition xs fresh start.2.1

private def small (xs : V2.WireBytes) (h : xs.length ≤ Std.Usize.max := by scalar_tac) : Chunk :=
  Slice.from (xs.map fun b => ⟨b⟩) (by simp [h])

private def executes (xs : List Chunk) (answers : List Bool) : Prop :=
  ∃ t, (do let s ← sizing.initial; reads s xs) = ok (answers,t) ∧ valid t ∧ view t = .ready

theorem witnesses :
    executes [small [27,79],small [77]] [false,true] ∧
    executes [small [27,91,50,48],small [48,126,120],small [121,27,91,50,48],small [49,126],small [122]]
      [false,true,false,false,true] ∧
    executes [small [27,91,57,55,59,49,58,50,117],small [27,91,57,55,59,49,58,51,117],
      small [27,91,49,59,49,58,51,65]] [true,false,false] := by
  have run (xs : List Chunk) (answers : List Bool) (rule : batches .ready (inputs xs) = (answers,.ready)) :
      executes xs answers := by
    have h := history xs
    rw [rule] at h
    exact h
  exact ⟨run _ _ examples.1,run _ _ examples.2.1,run _ _ examples.2.2⟩

end ActivityProof
