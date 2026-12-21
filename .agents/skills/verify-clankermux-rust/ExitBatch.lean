import ExitSnapshot
import PublicationSources
import PublicationRemoval
import ExitJournal

open Aeneas Aeneas.Std Result entry entry.journal.publication
open Publication

namespace ExitBatch

abbrev Event := proto.message.Event
abbrev Snapshot := proto.message.Session

structure Batch where
  key : Std.U64
  drain : alloc.vec.Vec Event
  last : Snapshot

def automatic (b : Batch) := V2.Publication.removeOnExit (Pages.project b.last)

structure Observed (id : String) (b : Batch) : Prop where
  same : b.last.id = id
  status : b.last.status = .Exited
  result : b.last.exit.isSome
  ordinary : ∀ e ∈ b.drain.val, V2.ExitOrder.Ordinary id (project e)

abbrev empty : Pending := ⟨[], 0⟩

def items (b : Batch) := b.drain.val ++ [.SessionExited b.last]

theorem retire (live : lifecycle.State) (id : String)
    (size : id.toByteArray.size ≤ Std.U32.max) (gate : Option Std.U64)
    (lock : Std.U64) (busy : Bool) :
    let winner := terminal (slots live id)
    ∃ next, lifecycle.retire live (toStr id size) = ok (winner, next) ∧
      visible (slots next) id = false ∧
      empty.withdraw id gate winner lock busy = ok (retirementEdges gate winner lock busy,
        if winner.isSome then append empty [.SessionRemoved id] else empty) ∧
      lifecycle.remove_now live id [] = ok (next,
        match winner with
        | some h => [.Mark h true, .Close h .Removed, .Wake h, .Erase id, .SessionRemoved id]
        | none => []) := by
  intro winner
  obtain ⟨next, take, hidden⟩ := retirement live id size
  refine ⟨next, take, hidden, withdraw _ _ _ _ _ _, ?_⟩
  have room : id.utf8ByteSize ≤ Std.U32.max := by simpa using size
  cases h : terminal (slots live id) <;>
    simp [winner, h, lifecycle.remove_now, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
      alloc.string.String.as_str, room, take, lifecycle.Trace.emit,
      alloc.string.String.Insts.CoreCloneClone.clone, List.append_assoc]

end ExitBatch
