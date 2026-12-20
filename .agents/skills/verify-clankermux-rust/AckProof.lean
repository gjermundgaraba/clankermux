import ProgramProof

open Aeneas Aeneas.Std Result statuscheck statuscheck.proto.message
open core.iter.traits.iterator core.iter.adapters.map

namespace ProgramProof

private abbrev mapper :=
  Session.ack.closure.Insts.CoreOpsFunctionFnMutTupleShared0StatusRecordString

private abbrev iter :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (IteratorSliceIter StatusRecord) mapper

private theorem collectIds (s : Slice StatusRecord) (i : Nat) (acc : List String) :
    alloc.vec.FromIteratorVec.iterToList iter ⟨⟨s, i⟩, ()⟩ acc =
      ok (acc.reverse ++ (s.val.drop i).map (·.id)) := by
  exact IteratorProof.mapSlice mapper (·.id)
    (by simp [Session.ack.closure.Insts.CoreOpsFunctionFnMutTupleShared0StatusRecordString.call_mut,
      alloc.string.String.Insts.CoreCloneClone.clone]) s i acc

private theorem collected (v : alloc.vec.Vec StatusRecord) :
    ∃ ids, core.iter.traits.iterator.Iterator.collect.default iter
        (core.iter.traits.collect.FromIteratorVec String) ⟨⟨v.slice, 0⟩, ()⟩ = ok ids ∧
      ids.val = v.val.map (·.id) := by
  have h : (v.val.map (·.id)).length ≤ Std.Usize.max := by simp
  refine ⟨alloc.vec.Vec.from _ h, ?_, by simp⟩
  simp [core.iter.traits.iterator.Iterator.collect.default,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, collectIds]
  rfl

private def notify (id : String) (r : StatusRecord) :=
  Event.ProgramStatusChanged id r StatusReason.Ack

private theorem messages (items : List StatusRecord) (size : items.length ≤ Std.Usize.max)
    (id : String) (events : alloc.vec.Vec Event)
    (room : events.val.length + items.length ≤ Std.Usize.max) :
    ∃ next, Session.ack_loop (alloc.vec.Vec.from items size) id events = ok next ∧
      next.val = events.val ++ items.map (notify id) := by
  induction items generalizing events with
  | nil =>
    refine ⟨events, ?_, by simp⟩
    have endOfInput : alloc.vec.into_iter.IteratorIntoIter.next
        (alloc.vec.Vec.from ([] : List StatusRecord) size) = ok (none, alloc.vec.Vec.from [] size) := rfl
    have nil : Session.ack_loop.body id (alloc.vec.Vec.from [] size) events = ok (.done events) := by
      unfold Session.ack_loop.body
      erw [endOfInput, bind_ok]
      rfl
    unfold Session.ack_loop
    rw [loop.eq_1]
    simp only [nil, bind_ok]
  | cons r xs ih =>
    simp only [List.length_cons] at room size
    have tail : xs.length ≤ Std.Usize.max := by omega
    obtain ⟨more, add, added⟩ := push events (notify id r) (by omega)
    obtain ⟨next, run, writes⟩ := ih tail more (by simp [added]; omega)
    refine ⟨next, ?_, by simp [writes, added]⟩
    have step : Session.ack_loop.body id (alloc.vec.Vec.from (r :: xs) size) events =
        ok (.cont (alloc.vec.Vec.from xs tail, more)) := by
      unfold Session.ack_loop.body
      erw [nextInput _ _ _ tail, bind_ok]
      change Aeneas.Std.bind (alloc.string.String.Insts.CoreCloneClone.clone id) _ = _
      simp only [alloc.string.String.Insts.CoreCloneClone.clone, bind_ok]
      unfold notify at add
      rw [add, bind_ok]
    unfold Session.ack_loop
    rw [loop.eq_1]
    simp only [step, bind_ok]
    exact run

theorem sessionAck (s : statuscheck.Session) (ids : Option (Slice String))
    (keys : Keyed s.records.by_id) (marks : Marked s.records.by_id)
    (room : s.events.val.length + s.records.by_id.length ≤ Std.Usize.max)
    (call : s.calls.val.length < Std.Usize.max) :
    let requested := ids.map (·.val)
    let rows := (table s.records).rows
    ∃ reply next sent, Session.ack s ids = ok (reply, next) ∧
      next.id = s.id ∧ next.records_limit = s.records_limit ∧ next.records.tick = s.records.tick ∧
      Keyed next.records.by_id ∧ Marked next.records.by_id ∧
      (table next.records).rows = (V2.Program.ack requested rows).2 ∧
      reply.val = (V2.Program.acked requested rows).map (·.id) ∧
      next.events.val = s.events.val ++ sent ∧
      sent.map (status s.id) = (V2.Program.ack requested rows).1.map some ∧
      next.calls.val = s.calls.val ++ [(next.records, next.events)] := by
  obtain ⟨acked, saved, changes, records, k, m, tick, updated⟩ :=
    acknowledge s.records keys marks ids (by omega)
  obtain ⟨reply, collect, values⟩ := collected acked
  have bound : acked.val.length ≤ s.records.by_id.length := by
    have n := congrArg List.length records
    simp only [V2.Program.acked, List.length_map, table] at n
    exact n.le.trans (List.length_filter_le _ _ |>.trans (by simp))
  obtain ⟨events, writes, more⟩ :=
    messages acked.val acked.property s.id s.events (by omega)
  rw [alloc.vec.Vec.val_from] at writes
  obtain ⟨calls, called, proof⟩ := push s.calls (saved, events) call
  refine ⟨reply, {s with records := saved, events, calls}, acked.val.map (notify s.id),
    ?_, rfl, rfl, tick, k, m, updated, ?_, more, ?_, proof⟩
  · unfold Session.ack
    rw [changes, bind_ok]
    have deref : alloc.vec.Vec.deref acked = acked.slice := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    change Aeneas.Std.bind (core.slice.Slice.iter (alloc.vec.Vec.deref acked)) _ = _
    rw [deref]
    rw [core.slice.Slice.iter, bind_ok, Iterator.map.default, bind_ok, collect, bind_ok]
    erw [alloc.vec.IntoIteratorVec.into_iter, bind_ok, writes, bind_ok]
    simp [Session.announce, called]
  · rw [← records, values, List.map_map]
    rfl
  · simp [V2.Program.ack, ← records, status, reason, notify, Function.comp_def]

theorem controlAck (s : statuscheck.Session) (ids : Option (Slice String))
    (keys : Keyed s.records.by_id) (marks : Marked s.records.by_id)
    (room : s.events.val.length + s.records.by_id.length ≤ Std.Usize.max)
    (call : s.calls.val.length < Std.Usize.max) :
    let requested := ids.map (·.val)
    let rows := (table s.records).rows
    ∃ reply next sent, edit s ids = ok ((reply, !sent.isEmpty), next) ∧
      next.id = s.id ∧ next.records_limit = s.records_limit ∧ next.records.tick = s.records.tick ∧
      Keyed next.records.by_id ∧ Marked next.records.by_id ∧
      (table next.records).rows = (V2.Program.ack requested rows).2 ∧
      reply.record_ids.val = (V2.Program.acked requested rows).map (·.id) ∧
      next.events.val = s.events.val ++ sent ∧
      sent.map (status s.id) = (V2.Program.ack requested rows).1.map some ∧
      next.calls.val = s.calls.val ++ [(next.records, next.events)] := by
  obtain ⟨reply, next, sent, run, id, limit, tick, k, m, rows, returned, events, payloads, calls⟩ :=
    sessionAck s ids keys marks room call
  have length := congrArg List.length payloads
  simp only [V2.Program.ack, List.length_map] at length
  refine ⟨⟨reply⟩, next, sent, ?_, id, limit, tick, k, m, rows, returned, events, payloads, calls⟩
  have emptiness : reply.val.length = sent.length := by simp [returned, length]
  have b : decide (reply.val.length = 0) = sent.isEmpty := by
    rw [emptiness]
    cases sent <;> simp
  simp only [edit, run, alloc.vec.Vec.is_empty, bind_ok]
  simp [alloc.vec.Vec.length, ← b]

def inputRecords (info : proto.message.Session) :=
  info.program_status.getD (alloc.vec.Vec.new StatusRecord)

theorem restore (registry : Registry) (info : proto.message.Session)
    (wf : ∀ r ∈ (inputRecords info).val, V2.Program.hasMark (record r))
    (bound : (inputRecords info).val.length ≤ Std.U64.max)
    (space : registry.emitted.val.length < Std.Usize.max) :
    let input := (inputRecords info).val
    ∃ records next calls, Registry.restored registry info = ok (records, next) ∧
      Keyed records.by_id ∧ Marked records.by_id ∧
      table records = (V2.Program.load (input.map record)).2 ∧
      next.emitted.val = registry.emitted.val ++ calls ∧
      calls.map (status info.id) = (V2.Program.load (input.map record)).1.map some := by
  obtain ⟨loaded, run, k, m, gone, post⟩ := load (inputRecords info) wf bound
  have ready : core.option.Option.unwrap_or_default
      (alloc.vec.Vec.Insts.CoreDefaultDefault StatusRecord) info.program_status = ok (inputRecords info) := by
    unfold inputRecords
    cases info.program_status <;> rfl
  unfold drops at gone
  by_cases empty : loaded.dropped.val = []
  · refine ⟨loaded.records, registry, [], ?_, k, m, post, by simp, ?_⟩
    · simp [Registry.restored, ready, run, alloc.vec.Vec.is_empty, empty]
    · simp [V2.Program.load, V2.Program.removed, ← gone, empty]
  · let event := Event.ProgramStatusRemoved info.id loaded.dropped StatusReason.Restore
    obtain ⟨out, add, append⟩ := push registry.emitted event space
    refine ⟨loaded.records, ⟨out⟩, [event], ?_, k, m, post, append, ?_⟩
    · unfold event at add
      simp [Registry.restored, ready, run, alloc.vec.Vec.is_empty, empty, Registry.emit, add]
    · simp [V2.Program.load, V2.Program.removed, ← gone, empty, event, status, reason]

namespace Example

private def saved : proto.message.Session :=
  let input : List StatusRecord :=
    [⟨"z", .Done, none, none, none, none, none, "first", some false⟩,
     ⟨"run", .Working, none, none, none, none, some 8#u8, "second", none⟩,
     ⟨"a", .Error, none, some "runner", some "build", some "log", none, "third", some false⟩]
  ⟨"session", "", .Restored, .new _, "/", none, 80#u16, 24#u16, "", "", .Keep, "created",
    none, none, 0#u64, 0#u64, .new _, none, some (.from input (by simp [input]; scalar_tac)),
    none, ⟨.Fixed, none⟩⟩

private def start (records : Records) : statuscheck.Session :=
  ⟨records, 2#usize, "session", .new _, .new _⟩

private def failed (seen : Bool) : V2.StatusRecord :=
  { id := "a", state := .error, app := some "runner", title := some "build", msg := some "log"
    updatedAt := "third", seen := some seen }

private def done (seen : Bool) : V2.StatusRecord :=
  { id := "z", state := .done, updatedAt := "first", seen := some seen }

private def expected (seen : Bool) : V2.Program.Table :=
  ⟨2, [⟨failed seen, 2⟩, ⟨done seen, 1⟩]⟩

theorem restoreAck :
    ∃ rows registry reply once again twice,
      Registry.restored ⟨.new _⟩ saved = ok (rows, registry) ∧
      registry.emitted.val.map (status "session") = [some (.removed ["run"] .restore)] ∧
      table rows = expected false ∧
      edit (start rows) none = ok ((reply, true), once) ∧
      reply.record_ids.val = ["a", "z"] ∧ table once.records = expected true ∧
      once.events.val.map (status "session") =
        [some (.changed (failed true) .ack), some (.changed (done true) .ack)] ∧
      edit once none = ok ((again, false), twice) ∧
      again.record_ids.val = [] ∧ table twice.records = expected true ∧
      twice.events.val = once.events.val := by
  have wf : ∀ r ∈ (inputRecords saved).val, V2.Program.hasMark (record r) := by
    simp [inputRecords, saved, V2.Program.hasMark, V2.Program.ackable, record, state]
  have bound : (inputRecords saved).val.length ≤ Std.U64.max := by
    simp [inputRecords, saved]; scalar_tac
  obtain ⟨rows, registry, calls, ran, keys, marks, loaded, events, gone⟩ :=
    restore ⟨.new _⟩ saved wf bound (by simp; scalar_tac)
  have initial : table rows = expected false := loaded.trans (by decide +kernel)
  have size : rows.by_id.length = 2 := by
    simpa [table, expected] using congrArg (fun t => t.rows.length) initial
  obtain ⟨reply, once, sent, run, id, _, tick, keys', marks', result, answer, sentEq, items, announce⟩ :=
    controlAck (start rows) none keys marks (by simp [start, size]; scalar_tac)
      (by simp [start]; scalar_tac)
  change (table once.records).rows = (V2.Program.ack none (table rows).rows).2 at result
  change _ = (V2.Program.acked none (table rows).rows).map (·.id) at answer
  change sent.map (status "session") = (V2.Program.ack none (table rows).rows).1.map some at items
  rw [initial] at result answer items
  have seen : table once.records = expected true :=
    V2.Program.Table.mk.injEq _ _ _ _ |>.mpr ⟨(congrArg UScalar.val tick).trans
      (congrArg V2.Program.Table.tick initial), result⟩
  have size' : once.records.by_id.length = 2 := by
    simpa [table, expected] using congrArg (fun t => t.rows.length) seen
  have count : sent.length = 2 := by
    simpa [V2.Program.ack, V2.Program.acked, expected, failed, done,
      V2.Program.target, V2.Program.ackable] using congrArg List.length items
  obtain ⟨again, twice, more, repeatRun, _, _, same, _, _, result', answer', sentEq', items', _⟩ :=
    controlAck once none keys' marks' (by simp [sentEq, start, size', count]; scalar_tac)
      (by simp [announce, start]; scalar_tac)
  rw [seen] at result' answer' items'
  have empty : more = [] := List.map_eq_nil_iff.mp items'
  have still : table twice.records = expected true :=
    V2.Program.Table.mk.injEq _ _ _ _ |>.mpr ⟨(congrArg UScalar.val same).trans
      (congrArg V2.Program.Table.tick seen), result'⟩
  rw [show sent.isEmpty = false from List.isEmpty_eq_false_iff.mpr (by intro h; simp [h] at count)] at run
  rw [empty] at sentEq' repeatRun
  refine ⟨rows, registry, reply, once, again, twice, ran, ?_, initial, run, answer, seen, ?_,
    repeatRun, answer', still, ?_⟩
  · rw [events]; exact gone
  · rw [sentEq]; exact items
  · simpa using sentEq'

end Example

end ProgramProof
