import V2.SnapshotStep
import SnapshotTransferProof

open Aeneas Aeneas.Std
open V2.Client.SnapshotStep SnapshotTransferProof

namespace SnapshotStepProof

private def mode : Phase → Mode
  | .records => .page
  | .afterPage => .look

theorem cursor (xs : List Std.U8) (phase : Phase) (pos : Nat) :
    frontier xs (mode phase) pos = (inspect .native (octets xs) phase pos).map Cut.next := by
  rw [frontier,inspect,show (octets xs).length = xs.length from List.length_map _]
  by_cases h : pos + 10 ≤ xs.length
  · simp only [h, ↓reduceIte, wireHeader h, recordEnd]
    cases phase with
    | records =>
      simp only [mode,_root_.rule,V2.Client.SnapshotStep.rule,true_and]
      by_cases page : (tagAt xs pos).val = 3
      · by_cases complete : pos + 10 + (sizeAt xs pos).val ≤ xs.length <;> simp [page,complete]
        exact cursor xs .afterPage _
      · by_cases stop : (tagAt xs pos).val = 6 ∨ (tagAt xs pos).val = 9 <;>
          by_cases complete : pos + 10 + (sizeAt xs pos).val ≤ xs.length <;>
            simp [page,stop,complete]
        exact cursor xs .records _
    | afterPage =>
      simp only [mode,_root_.rule,V2.Client.SnapshotStep.rule,true_and,↓reduceIte]
      by_cases image : (tagAt xs pos).val = 10
      · by_cases complete : pos + 10 + (sizeAt xs pos).val ≤ xs.length <;> simp [image,complete]
      · by_cases known : 1 ≤ (tagAt xs pos).val ∧ (tagAt xs pos).val ≤ 9 <;>
          by_cases complete : pos + 10 + (sizeAt xs pos).val ≤ xs.length <;>
            simp [image,known,complete]
        exact cursor xs .afterPage _
  · simp [h]
termination_by xs.length - pos
decreasing_by all_goals omega

theorem nativeStep {b p} (room : Room b p) :
    reads (snapshot.step_end b p)
      ((inspect .native (octets b.val) .records p.val).map Cut.next) := by
  rw [← cursor]
  exact stepFrontier room

theorem afterPage {b p} (room : Room b p) :
    reads (snapshot.after_page b p)
      ((inspect .native (octets b.val) .afterPage p.val).map Cut.next) := by
  rw [← cursor]
  exact lookFrontier room

theorem whenBuffered {b p} (room : Room b p) (whole : List UInt8) (n : Nat)
    (buffer : octets b.val = whole.take n) {cut : Cut}
    (ready : inspect .native whole .records p.val = some cut) :
    reads (snapshot.step_end b p) (if cut.required ≤ n then some cut.next else none) := by
  have step := nativeStep room
  rw [buffer,cutAt,ready] at step
  by_cases full : cut.required ≤ n <;> simpa [Option.filter,full] using step

open V2.SnapshotTransfer

theorem offeredPrefix {i limit frames observed} (complete : Complete i limit frames)
    (seen : List.IsPrefix observed frames) {b p} (room : Room b p)
    (buffer : octets b.val = observed.flatMap Frame.payload) :
    reads (snapshot.step_end b p)
      (((inspect .native i.bytes .records p.val).filter
        (fun cut => decide (cut.required ≤ b.val.length))).map Cut.next) := by
  have step := nativeStep room
  rw [buffer, received complete seen, ← buffer, show (octets b.val).length = b.val.length from List.length_map _] at step
  exact step

theorem afterPush {i limit frames observed} (complete : Complete i limit frames)
    (seen : List.IsPrefix observed frames) {prior chunk : List UInt8}
    (arrived : observed.flatMap Frame.payload = prior ++ chunk)
    {nextRecord pos : Nat} (consumed : nextRecord ≤ pos) (available : pos ≤ prior.length)
    {b : Slice Std.U8} (buffer : octets b.val = prior.drop nextRecord ++ chunk)
    (room : Room b 0#usize) :
    b.val.length - (pos - nextRecord) = prior.length - pos + chunk.length ∧
    reads (snapshot.step_end b 0#usize)
      (((inspect .native i.bytes .records nextRecord).filter
        (fun cut => decide (cut.required ≤ prior.length + chunk.length))).map
          (fun cut => cut.next - nextRecord)) := by
  have len := congrArg List.length buffer
  rw [List.length_append, List.length_drop, show (octets b.val).length = b.val.length from List.length_map _] at len
  refine ⟨by omega, ?_⟩
  have check := nativeStep room
  have drop := rebase .native (observed.flatMap Frame.payload) .records nextRecord nextRecord le_rfl
  rw [received complete seen, arrived, List.drop_append_of_le_length (consumed.trans available),
    List.length_append, Nat.sub_self, ← buffer] at drop
  change reads _ ((inspect .native (octets b.val) .records 0).map Cut.next) at check
  rw [drop, Option.map_map] at check
  exact check

open Aeneas.Std.Result

theorem compact (s : snapshot.Source)
    (consumed : s.next_record.val ≤ s.pos.val) (available : s.pos.val ≤ s.data.val.length) :
    ∃ t, s.compact = ok t ∧ t.data.val = s.data.val.drop s.next_record.val ∧
      t.pos.val = s.pos.val - s.next_record.val ∧ t.next_record = 0#usize := by
  obtain ⟨p, sub, diff, _⟩ := specResult (UScalar.sub_spec (x := s.pos) (y := s.next_record) (by scalar_tac))
  simp [snapshot.Source.compact, snapshot.alloc.vec.Vec.drain, alloc.vec.Vec.drain,
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound, consumed.trans available, sub, diff]
  simp [alloc.vec.Vec.val]

theorem push (s : snapshot.Source) (chunk : Slice Std.U8)
    (consumed : s.next_record.val ≤ s.pos.val) (available : s.pos.val ≤ s.data.val.length)
    (fits : s.data.val.length - s.next_record.val + chunk.val.length ≤ Std.Usize.max) :
    ∃ t, s.push chunk = ok t ∧ t.data.val = s.data.val.drop s.next_record.val ++ chunk.val ∧
      t.pos.val = s.pos.val - s.next_record.val ∧ t.next_record = 0#usize := by
  obtain ⟨u, call, kept, pos, zero⟩ := compact s consumed available
  simp [snapshot.Source.push, call, alloc.vec.Vec.extend_from_slice, kept, fits, cloneBytes, pos, zero]

def Pushed (i : Image) (prior : List UInt8) (chunk : Slice Std.U8)
    (s : snapshot.Source) (base : Nat) : Prop :=
    let nextRecord := base + s.next_record.val
    ∃ t, s.push chunk = ok t ∧
      octets t.data.val = (prior ++ octets chunk.val).drop nextRecord ∧
      (octets t.data.val).drop t.pos.val = prior.drop (base + s.pos.val) ++ octets chunk.val ∧
      t.pos.val = s.pos.val - s.next_record.val ∧ t.next_record = 0#usize ∧
      (Room t.data.slice t.next_record →
        reads (snapshot.step_end t.data.slice t.next_record)
          (((inspect .native i.bytes .records nextRecord).filter
            (fun cut => decide (cut.required ≤ prior.length + chunk.val.length))).map
              (fun cut => cut.next - nextRecord)))

theorem offeredPush {i limit frames observed} (complete : Complete i limit frames)
    (seen : List.IsPrefix observed frames) {prior : List UInt8} (chunk : Slice Std.U8)
    (arrived : observed.flatMap Frame.payload = prior ++ octets chunk.val)
    (s : snapshot.Source) (base : Nat) (stored : octets s.data.val = prior.drop base)
    (consumed : s.next_record.val ≤ s.pos.val) (available : base + s.pos.val ≤ prior.length)
    (fits : s.data.val.length - s.next_record.val + chunk.val.length ≤ Std.Usize.max) :
    Pushed i prior chunk s base := by
  unfold Pushed
  intro nextRecord
  have size := congrArg List.length stored
  simp only [octets, List.length_map, List.length_drop] at size
  obtain ⟨t, call, kept, pos, zero⟩ := push s chunk consumed (by omega) fits
  have buffer : octets t.data.val = prior.drop nextRecord ++ octets chunk.val := by
    rw [kept]
    simp only [octets, List.map_append, List.map_drop, ← show s.data.val.map StreamProof.byte = _ from stored,
      nextRecord, ← List.drop_drop]
  obtain ⟨whole, unread⟩ := retained prior (octets chunk.val) consumed available
  refine ⟨t, call, buffer.trans whole, by rw [buffer, pos]; exact unread, pos, zero, ?_⟩
  rw [zero]
  intro room
  have step := (afterPush complete seen arrived (Nat.add_le_add_left consumed base) available buffer room).2
  simpa only [octets, List.length_map] using step

theorem readyStore (s : snapshot.Source) :
    s.store_ready = ok {s with next_record := s.pos} := by rfl

theorem stepPush {i limit frames observed} (complete : Complete i limit frames)
    (seen : List.IsPrefix observed frames) {prior : List UInt8} (chunk : Slice Std.U8)
    (arrived : observed.flatMap Frame.payload = prior ++ octets chunk.val)
    (s : snapshot.Source) (base : Nat) (stored : octets s.data.val = prior.drop base)
    (room : Room s.data.slice s.next_record) {cut : Cut}
    (scanned : inspect .native (octets s.data.val) .records s.next_record.val = some cut)
    (consumed : cut.next ≤ s.pos.val) (available : base + s.pos.val ≤ prior.length)
    (fits : s.data.val.length - cut.next + chunk.val.length ≤ Std.Usize.max) :
    ∃ e, snapshot.step_end s.data.slice s.next_record = ok (some e) ∧ e.val = cut.next ∧
      s.store_step e = ok {s with next_record := e} ∧
      Pushed i prior chunk {s with next_record := e} base := by
  obtain ⟨result, call, value⟩ := nativeStep room
  rw [show s.data.slice.val = s.data.val from rfl, scanned] at value
  cases result with
  | none => contradiction
  | some e =>
    have returned : e.val = cut.next := Option.some.inj value
    refine ⟨e, call, returned, rfl, ?_⟩
    rw [← returned] at consumed fits
    exact offeredPush complete seen chunk arrived _ base stored consumed available fits

end SnapshotStepProof
