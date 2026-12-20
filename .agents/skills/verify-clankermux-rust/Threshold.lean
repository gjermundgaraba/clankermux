import Together

open Aeneas Aeneas.Std Result
open V2.SnapshotTransfer SnapshotTransferProof StreamProof
namespace WriterServeProof.Example
def writerAt : writer.Writer := ⟨1048576#usize, 0#usize⟩

def screen (b : Bytes) (r : Std.Usize) (marker : Std.U64) : transfer.Task :=
  ⟨7#u32, ⟨0#u64, marker⟩, 1048576#usize, some ⟨b, r, 0#usize, false⟩, alloc.vec.Vec.new _,
    false, false, none⟩

theorem atExit {limit events finish}
    (delivered : (StreamProof.history [] [⟨1, 0, .Exited (.Code 7#i32)⟩]).Serves
      limit 65536 ⟨0,1⟩ events finish) :
    finish = ⟨0,1⟩ ∧ events = [] := by
  obtain ⟨atEnd, data, records⟩ := delivered.all (by simp [StreamProof.history, StreamProof.marker])
    (by simp [StreamProof.history])
  have empty : events = [] := by
    have tracked := delivered.tracked
    cases events with
    | nil => rfl
    | cons event tail =>
      cases event with
      | marker m => simp [V2.StreamEvent.records, StreamProof.history] at records
      | output offset bytes =>
        simp [V2.StreamEvent.payload, StreamProof.history] at data
        simp [V2.track, data.1] at tracked
  exact ⟨atEnd, empty⟩

theorem exited (q : input.Session) (b : Bytes) (ready : Std.Usize)
    (remaining : ready.val ≤ b.val.length)
    (last : b.val.length ≤ ready.val + 65536)
    (space : ready.val + 65536 ≤ Std.Usize.max) :
    let t := screen b ready 1#u64
    ∃ s, ∃ (y : BatchState) (a : entry.activation.Task) (charged final : transfer.Task) (log : alloc.vec.Vec entry.activation.Effect),
      let u := ActivationProof.carry charged a
      Reachable (1#usize) (1#usize) [] [⟨1, 0, .Exited (.Code 7#i32)⟩] s ∧
      t.completed = false ∧ openTurn writerAt t (.Err .Empty) (withSplit s 0) 0 q = ok (.Poll, t) ∧
      (pulling t).fresh (withSplit s 0) = ok ((y.frames, y.budget), y.task) ∧
      (ActivationProof.post (ActivationProof.observe 3#u64 t) y.task).after
        ⟨some "end", .Live ⟨withSplit s 0⟩, alloc.vec.Vec.new _⟩ y.frames = ok (.Idle, a) ∧
      t.charge y.budget 1 = ok charged ∧
      a.log.val = [] ∧ u.completed = true ∧ after writerAt u .Idle false false = ok (.History, final) ∧
      final.snapshot = none ∧
      (ActivationProof.observe 3#u64 u).commit_chunk b.len b.len =
        ok {ActivationProof.observe 3#u64 final with log} ∧
      log.val = [.Store true .Release] := by
  intro t
  obtain ⟨s, init⟩ := constructSuccess 1#usize 1#usize
  have fits : UScalar.inBounds .U64 ([] : List Std.U8).length := by simp [UScalar.inBounds]
  obtain ⟨endState, finish⟩ := markerSuccess (.start init) (.Exited (.Code 7#i32))
    fits (by simp [UScalar.inBounds]) (by simp only [expired, earlier, List.countP_nil, List.length_nil]; scalar_tac)
  have r := (Reachable.start init).add finish
  simp only [List.nil_append, List.length_nil] at r
  obtain ⟨y, events, a, charged, k, writer, log, opened, fresh, delivered, observed, deferredLog, chargeCall,
      _, completed, _, step, count, _, commit, released⟩ :=
    turn r fits 0 t (by simp [StreamProof.history, V2.History.Genuine, t, screen, SnapshotTransferProof.cut, StreamProof.marker]) 0 q (by rfl) writerAt (by rfl) (by change 8 < (1048576#usize).val;decide)
      (by simp [t, screen, UScalar.inBounds]) (by simp [t, screen]; scalar_tac)
      3#u64 (some "end") (alloc.vec.Vec.new _) ⟨b, ready, 0#usize, false⟩ rfl
      (by intro p active; cases Option.some.inj active; exact ⟨remaining, space, by simp [t, screen]; scalar_tac⟩)
      1 false false
  obtain ⟨atEnd, empty⟩ := atExit delivered
  subst events
  have done : V2.Activation.done (ActivationProof.status (some "end")) 1 (cursor y.task.cursor) := by
    rw [atEnd];rfl
  have lastByte : k = b.len := UScalar.eq_of_val_eq (by change k.val = b.val.length; rw [count]; exact min_eq_left last)
  subst k
  simp [AfterPull, sent, done, StreamProof.history, alloc.vec.Vec.len] at step completed commit released
  exact ⟨_, _, a, charged, _, log, r, rfl, opened, fresh, observed, chargeCall, by simpa using deferredLog, completed, step,
    rfl, commit, released⟩

theorem threshold (q : input.Session) (b : Bytes) (ready : Std.Usize)
    (remaining : ready.val ≤ b.val.length)
    (last : b.val.length ≤ ready.val + 65536)
    (space : ready.val + 65536 ≤ Std.Usize.max)
    (xs : List Std.U8) (length : xs.length = 65536) :
    let t := screen b ready 0#u64
    ∃ s, ∃ (y : BatchState) (a : entry.activation.Task) (charged final : transfer.Task)
        (events : List V2.StreamEvent) (log : alloc.vec.Vec entry.activation.Effect),
      let u := ActivationProof.carry charged a
      Reachable (65536#usize) (1#usize) xs [⟨1, 65536, .Exited (.Code 7#i32)⟩] s ∧
      openTurn writerAt t (.Err .Empty) (withSplit s 2) 0 q = ok (.Poll, t) ∧
      (pulling t).fresh (withSplit s 2) = ok ((y.frames, y.budget), y.task) ∧
      cursor y.task.cursor = ⟨65536,1⟩ ∧
      events.flatMap V2.StreamEvent.payload = xs.map byte ∧
      events.flatMap V2.StreamEvent.records = [⟨1, 65536, .exited (.code 7)⟩] ∧
      (ActivationProof.post (ActivationProof.observe 3#u64 t) y.task).after
        ⟨some "end", .Live ⟨withSplit s 2⟩, alloc.vec.Vec.new _⟩ y.frames = ok (.Sent, a) ∧
      t.charge y.budget 1 = ok charged ∧
      a.log.val.map (ActivationProof.action t.channel) = (events.map V2.Activation.Action.send).map some ∧
      u.completed = true ∧ after writerAt u .Sent false false = ok (.Sent, u) ∧
      before writerAt u (.Err .Empty) = ok (.History, final) ∧ final.snapshot = none ∧
      (ActivationProof.observe 3#u64 u).commit_chunk b.len b.len =
        ok {ActivationProof.observe 3#u64 final with log} ∧
      log.val = [.Store true .Release] := by
  intro t
  obtain ⟨stream, init⟩ := constructSuccess 65536#usize 1#usize
  obtain ⟨_, put⟩ := appendSuccess (.start init) (Slice.from xs (by scalar_tac))
    (by simp [length, UScalar.inBounds]) (by simp [length]; scalar_tac)
  have fits : UScalar.inBounds .U64 xs.length := by simp [length, UScalar.inBounds]
  have appended := (Reachable.start init).append put
  simp at appended
  obtain ⟨s, finish⟩ := markerSuccess appended (.Exited (.Code 7#i32))
    fits (by simp [UScalar.inBounds]) (by scalar_tac)
  have r := appended.add finish
  simp only [List.nil_append, List.length_nil, length] at r
  obtain ⟨y, events, a, charged, k, writer, log, opened, fresh, delivered, observed, deferredLog, chargeCall,
      _, completed, due, step, count, _, commit, released⟩ :=
    turn r fits 2 t (by simp [StreamProof.history, V2.History.Genuine, t, screen, SnapshotTransferProof.cut])
      0 q (by simp [request, V2.Serve.preflight, t, screen, SnapshotTransferProof.cut, StreamProof.history,
        V2.History.minimumTail, V2.Cursor.covers, length, StreamProof.marker, Server.burstDeadline])
      writerAt (by rfl) (by change 8 < (1048576#usize).val;decide)
      (by simp [t, screen, UScalar.inBounds]) (by simp [t, screen, length]; scalar_tac)
      3#u64 (some "end") (alloc.vec.Vec.new _) ⟨b, ready, 0#usize, false⟩ rfl
      (by intro p active; cases Option.some.inj active; exact ⟨remaining, space, by simp [t, screen]; scalar_tac⟩)
      1 false false
  obtain ⟨atEnd, data, records⟩ := delivered.all
    (by simp [StreamProof.history, length, marker])
    (by simp [StreamProof.history, length, SnapshotTransferProof.cut, t, screen])
  have done : V2.Activation.done (ActivationProof.status (some "end")) 1 (cursor y.task.cursor) := by
    rw [atEnd];rfl
  have lastByte : k = b.len := UScalar.eq_of_val_eq (by change k.val = b.val.length; rw [count]; exact min_eq_left last)
  subst k
  have bytes : events.flatMap V2.StreamEvent.payload = xs.map byte := data
  have paid : (events.flatMap V2.StreamEvent.payload).length = 65536 := by simp [bytes, length]
  have nonempty : events ≠ [] := by intro no; simp [no] at paid
  have sentEvents : ActivationProof.result events.length = .Sent := by simp [ActivationProof.result, nonempty]
  rw [sentEvents] at observed
  rw [paid] at due
  rw [AfterPull, ite_eq_right (by simp [nonempty])] at step
  have history := step.2 rfl (by rw [due]; simp [Server.historyDue]) writerAt (by rw [WriterProof.pause]; rfl)
  simp [sent, done, StreamProof.history, alloc.vec.Vec.len] at history completed commit released
  have position : cursor y.task.cursor = ⟨65536, 1⟩ := by
    rw [atEnd];simp [V2.History.cursor, StreamProof.history, length]
  exact ⟨_, _, a, charged, _, events, log, r, opened, fresh, position, data, records, observed, chargeCall, deferredLog,
    completed, step.1, history, rfl, commit, released⟩

end WriterServeProof.Example
