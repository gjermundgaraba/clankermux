import FilteredPages

open Aeneas Aeneas.Std Result

namespace FilterExample

def request (after limit : Std.U64) : text_filter.proto.message.TailParams :=
  ⟨Record.Example.id, after, some limit⟩

private theorem written (bytes : List Std.U8) (small : bytes.length ≤ 16) :
    ∃ s, Reachable 16#usize 1#usize bytes [] s := by
  obtain ⟨s, new⟩ := constructSuccess 16#usize 1#usize
  obtain ⟨t, appended⟩ := appendSuccess (.start new)
    (Slice.from bytes (by scalar_tac)) (by simp [UScalar.inBounds]; omega) (by scalar_tac)
  exact ⟨t, by simpa only [List.nil_append, Slice.from_val] using Reachable.append (.start new) appended⟩

private theorem page {bytes s ms} (r : Reachable 16#usize 1#usize bytes ms s)
    (small : bytes.length ≤ 16) (split : Nat) (after limit : Std.U64) (ended : Bool)
    (valid : after.val ≤ bytes.length) (size : 0 < limit.val ∧ limit.val ≤ 17) {expected}
    (value : V2.Tail.live (StreamProof.history bytes []) 16 after.val limit.val 16 ended = .ok expected) :
    Tail.Executed s split (request after limit) 4112#u64 ended (.ok expected) := by
  have width : 4112 ≤ Std.Usize.max := by scalar_tac
  have result := Tail.liveRun r (by simp [UScalar.inBounds]; omega) split (request after limit) valid
    4112#u64 ended size.1 (show limit.val ≤ Std.Usize.max by omega)
  rw [V2.cap, min_eq_left (show (4112#u64).val ≤ Std.Usize.max from width)] at result
  change Tail.Executed _ _ _ _ _ (V2.Tail.page after.val (some limit.val) 16 _) at result
  rw [show (16#usize).val = 16 by scalar_tac] at result
  rw [← value]
  unfold V2.Tail.page at result
  rw [Option.getD_some, ite_eq_right (Nat.ne_of_gt size.1)] at result
  exact result

theorem pending :
    ∃ s t, Reachable 16#usize 1#usize [65#u8, 195#u8] [] s ∧
      Tail.Executed s 1 (request 0#u64 1#u64) 4112#u64 false (.ok ⟨"A", 0, 1, false, false⟩) ∧
      Tail.Executed s 1 (request 1#u64 1#u64) 4112#u64 false (.ok ⟨"", 1, 1, true, false⟩) ∧
      Tail.Executed s 1 (request 0#u64 2#u64) 4112#u64 false (.ok ⟨"A", 0, 1, true, false⟩) ∧
      s.append (Slice.from [169#u8] (by scalar_tac)) = ok t ∧
      Tail.Executed t 1 (request 1#u64 1#u64) 4112#u64 false (.ok ⟨"é", 1, 3, true, false⟩) := by
  obtain ⟨s, r⟩ := written [65#u8, 195#u8] (by decide)
  obtain ⟨t, append⟩ := appendSuccess r (Slice.from [169#u8] (by scalar_tac))
    (by simp [UScalar.inBounds])
    (by simp only [Slice.from_val, List.length_cons, List.length_nil]; scalar_tac)
  have ready : Reachable 16#usize 1#usize [65#u8, 195#u8, 169#u8] [] t := by
    simpa only [Slice.from_val, List.cons_append, List.nil_append] using r.append append
  refine ⟨s, t, r, ?_, ?_, ?_, append, ?_⟩
  all_goals first | apply page r | apply page ready
  all_goals decide +kernel

open logcheck

def Completed (bytes : List Std.U8) (stop : Std.U64) (text : String) : Prop :=
  let page : V2.Tail.Page := ⟨text, 0, stop.val, true, false⟩
  (∃ s t, Reachable 16#usize 1#usize bytes [] s ∧ s.add_marker (.Exited (.Code 0#i32)) = ok t ∧
    ∀ split, Tail.Executed t split (request 0#u64 17#u64) 4112#u64 true (.ok page)) ∧
    Record.Executed (some (.Found ⟨.Code 0#i32, stop, false, false⟩)) (.Ok ⟨.Ok stop, bytes, none⟩)
      4112#u64 ⟨Record.Example.id, 0#u64, some 17#u64⟩
      ⟨none, bytes.map Follow.byte, false, bytes.length, 16, true⟩ ⟨text, stop.val, false⟩
      (.ok ⟨.code 0, stop.val, page⟩)

private theorem completed (bytes : List Std.U8) (stop : Std.U64) (text : String)
    (small : bytes.length ≤ 16)
    (value : V2.Tail.live (StreamProof.history bytes []) 16 0 17 16 true =
      .ok ⟨text, 0, stop.val, true, false⟩)
    (selected : V2.Log.record (.ok ⟨.code 0, stop.val, false, false⟩)
      (.opened stop.val (some (bytes.map Follow.byte))) 0 (some 17) =
        .ok (.code 0, ⟨none, bytes.map Follow.byte, 0, stop.val, false⟩))
    (ran : V2.Tail.run none false (bytes.map Follow.byte) bytes.length 16 true =
      ⟨text, stop.val, false⟩) (length : stop.val = bytes.length) :
    Completed bytes stop text := by
  obtain ⟨s, r⟩ := written bytes small
  obtain ⟨t, exit⟩ := markerSuccess r (.Exited (.Code 0#i32)) (by simp [UScalar.inBounds]; omega)
    (by simp [UScalar.inBounds]) (by scalar_tac)
  refine ⟨⟨s, t, r, exit, ?_⟩, ?_⟩
  · intro split
    exact page (r.add exit) small split 0#u64 17#u64 true (by simp) (by decide) value
  have width : 4112 ≤ Std.Usize.max := by scalar_tac
  have result := Record.recordRun (some (.Found ⟨.Code 0#i32, stop, false, false⟩))
    (.Ok ⟨.Ok stop, bytes, none⟩) 4112#u64 ⟨Record.Example.id, 0#u64, some 17#u64⟩
    (by rw [U32.max_eq]; decide) (e := .code 0)
    (w := ⟨none, bytes.map Follow.byte, 0, stop.val, false⟩) selected
  have paid : Record.charge 4112#u64 = 16 := by
    change min 4112 Std.Usize.max - 4096 = 16
    omega
  rw [paid] at result
  change Record.Executed _ _ _ _ _ _
    (V2.Recorded.render 16 (V2.Log.record (.ok ⟨.code 0, stop.val, false, false⟩)
      (.opened stop.val (some (bytes.map Follow.byte))) 0 (some 17))) at result
  rw [selected] at result
  simpa only [V2.Recorded.render, V2.Tail.record, V2.Log.Window.input, V2.Recorded.filter,
    List.length_map, ran, length, ↓reduceIte, Except.bind, Bind.bind, pure, Except.pure] using result

theorem windows :
    Completed [224#u8, 128#u8, 128#u8] 3#u64 "�" ∧
    Completed [97#u8, 27#u8, 93#u8, 120#u8, 120#u8,
      27#u8, 91#u8, 48#u8, 109#u8, 98#u8, 7#u8, 99#u8] 12#u64 "abc" := by
  constructor <;> apply completed <;> decide +kernel

end FilterExample
