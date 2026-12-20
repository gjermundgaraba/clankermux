import Restore.Convert
import AttentionProof
import Commands

open Aeneas Aeneas.Std Result restoring V2.Restore
namespace Restore
noncomputable section

def toStatus : restoring.proto.message.ProgramState → statuscheck.proto.message.ProgramState
  | .Idle => .Idle
  | .Working => .Working
  | .Blocked => .Blocked
  | .Error => .Error
  | .Done => .Done

def toRow (x : restoring.proto.message.StatusRecord) : statuscheck.proto.message.StatusRecord :=
  ⟨x.id, toStatus x.state, x.kind, x.app, x.title, x.msg, x.progress, x.updated_at, x.seen⟩

def stored (x : statuscheck.proto.message.StatusRecord) : restoring.proto.message.StatusRecord :=
  ⟨x.id, match x.state with
    | .Idle => .Idle
    | .Working => .Working
    | .Blocked => .Blocked
    | .Error => .Error
    | .Done => .Done, x.kind, x.app, x.title, x.msg, x.progress, x.updated_at, x.seen⟩

def cell (x : ProgramProof.Cell) := (stored x.2.1, x.2.2)

def restoreRows (xs : Inputs) : Result records.Loaded := do
  let r ← statuscheck.Records.load (convert toRow xs)
  if h : r.records.by_id.length ≤ Std.Usize.max then
    ok ⟨.from (r.records.by_id.map cell) (by simpa using h), r.dropped⟩
  else fail .maximumSizeExceeded

def toCommand (x : restoring.proto.message.Command) : Saved.proto.message.Command :=
  ⟨x.start, x.output, x.end, x.exit⟩

def storedCommand (x : Saved.proto.message.Command) : restoring.proto.message.Command :=
  ⟨x.start, x.output, x.end, x.exit⟩

def restoreCommands (xs : Commands) : Result Commands := do
  let q ← Saved.history.Commands.load (convert toCommand xs)
  if h : q.list.items.length ≤ Std.Usize.max then
    ok (.from (q.list.items.map storedCommand) (by simpa using h))
  else fail .maximumSizeExceeded

theorem commandLoad (xs : Commands) : restoreCommands xs = ok xs := by
  obtain ⟨q, call, items⟩ := History.loadCommands (convert toCommand xs)
  unfold restoreCommands
  rw [call, bind_ok]
  simp [items, convert_val, xs.property]
  apply alloc.vec.Vec.ext
  simp [Function.comp_def, storedCommand, toCommand]

theorem rowProjection (x : restoring.proto.message.StatusRecord) :
    ProgramProof.record (toRow x) = record x := by
  cases h : x.state <;> simp [toRow, record, ProgramProof.record, ProgramProof.state, toStatus, state, h]

private theorem cells (x : ProgramProof.Cell) :
    (⟨record (cell x).1, (cell x).2.val⟩ : V2.Reported) = ProgramProof.row x := by
  cases h : x.2.1.state <;>
    simp [cell, stored, ProgramProof.row, ProgramProof.record, record, state, ProgramProof.state, h]

structure WellFormed (s : park.Loaded) : Prop where
  marks : ∀ x ∈ (incoming s.file.session).val, V2.Program.hasMark (record x)
  ticks : (incoming s.file.session).val.length ≤ Std.U64.max
  depth : ∀ x ∈ (load retained (saved s)).records, V2.Program.depth x.record.id ≤ Std.Usize.max
  title : s.file.session.title.utf8ByteSize ≤ Std.U32.max
  path : s.file.session.pwd.utf8ByteSize ≤ Std.U32.max

theorem loaders (s : park.Loaded) (h : WellFormed s) :
    corresponding restoreRows restoreCommands s (load retained (saved s)) := by
  let xs := incoming s.file.session
  have marks : ∀ x ∈ (convert toRow xs).val, V2.Program.hasMark (ProgramProof.record x) := by
    rw [convert_val]
    rintro x hx
    obtain ⟨y, mem, rfl⟩ := List.mem_map.mp hx
    rw [rowProjection]
    exact h.marks y mem
  obtain ⟨r, call, _, _, gone, same⟩ :=
    ProgramProof.load (convert toRow xs) marks (by simpa [convert_val] using h.ticks)
  have size := V2.Program.restoredLimit Std.Usize.max ((convert toRow xs).val.map ProgramProof.record)
    (Nat.le_trans (List.length_filter_le ..) (by simp))
  have fit : r.records.by_id.length ≤ Std.Usize.max := by
    have bound : (ProgramProof.table r.records).rows.length ≤ Std.Usize.max := by
      rw [same]; exact size.2
    simpa [ProgramProof.table] using bound
  have inputs : (convert toRow xs).val.map ProgramProof.record =
      (session s.file.session).programStatus.getD [] := by
    simp [convert_val, Function.comp_def, rowProjection, xs, (normalized s.file.session).2]
  let rows : Records := .from (r.records.by_id.map cell) (by simpa using fit)
  have values : reported rows = (ProgramProof.table r.records).rows := by
    simp [reported, rows, Function.comp_def, cells, ProgramProof.table]
  refine ⟨⟨rows, r.dropped⟩, _, ?_, commandLoad _, ?_⟩
  · simp only [restoreRows, show incoming s.file.session = xs from rfl, call, bind_ok, dite_eq_left fit]
    rfl
  · simp only [post, values, same, gone, ProgramProof.drops, inputs, load, V2.Restore.retained, saved, id_eq]

end
end Restore
