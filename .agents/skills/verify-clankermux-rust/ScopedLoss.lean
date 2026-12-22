import ScopedStart
import CloseEvents
import Ownership

open Aeneas Aeneas.Std Result
open OpenProof ScopedEntry ScopedFixture

namespace ScopedLoss

def advanced (s : entry.pages.Session) (a : entry.stream.Stream) :=
  {s with body := entry.pages.Body.Live (page a)}

def offline (s : entry.pages.Session) (z : entry.stream.Stream) (exit : entry.proto.message.Exit) :=
  {advanced s z with exit := some exit, exited_at := some "later"}

def stamped (s : entry.pages.Session) (row : entry.pages.Attachment) (now : String) :=
  {s with attached := .from [marked row now] (by simp; scalar_tac)}

structure Lost (conn : gate.Connection) (site : Site) (current : entry.pages.Session)
    (after : entry.activation.Task) (kept : entry.pages.Session) : Prop where
  handle : ∃ h, Slots.existing conn site.ch = some h ∧ h.id = after.id ∧ h.close = 21#u64
  dropped : ∀ (endpoint : gate.owners.Endpoint) (maps : Std.U64 → gate.PendingMap),
    ∃ key cleared,
      let next := Ticket.put maps key cleared
      Ticket.routes endpoint key ∧ gate.disconnect (maps key) = ok cleared ∧
      Ticket.state cleared = V2.Pending.disconnect (Ticket.state (maps key)) ∧
      (∀ other, other ≠ key → next other = maps other) ∧
      ∀ (c : gate.Claim) (out : Ticket.Answer Unit),
        gate.finish (next key) c out = ok (none, cleared)
  stopped : WriterServeProof.before WriterServeProof.Example.writerAt (WriterServeProof.seed after)
    (.Err .Disconnected) = ok (.Stop .Disconnected, WriterServeProof.seed after)
  withdrawn : ∃ d,
    after.withdraw (Withdrawal.project current false) = ok ((true, .Release), d) ∧
    entry.activation.fields current after.id = ok kept ∧
    (Pages.full kept).attachments = [] ∧ kept.body = current.body ∧
    entry.activation.last (Withdrawal.observe kept) = ok true ∧
    ∀ pending events, Withdrawal.recorded kept after.id none [] pending events

theorem disconnect {s a site conn current task clock} {target : Target} {first events finish after}
    (history : Reachable ring slots [65#u8] [] a)
    (same : target.actual = image s none)
    (installed : Installed site opening target 0 (V2.Client.Scoped.fresh (input opening) target.view)
      conn task none current clock 21#u64)
    (initialized : ScopedStart.Transferred s site current task first)
    (batch : ScopedBatch.Served a (StreamProof.history [65#u8] []) first first.cursor none
      budget events finish after) :
    ∀ now, ∃ row kept, current.attached.val = [row] ∧ row.id = site.id ∧
      Lost conn site (advanced (stamped current row now) a) after kept ∧ kept = image a none := by
  intro now
  obtain ⟨_, _, h, _, _, _, _, _, _, _, close, id, stored⟩ := installed.calls
  have owner : after.id = site.id := batch.state.2.2.2.1.trans initialized.viewer
  obtain ⟨row, rows, matched, _⟩ := installed.row
  let updatedPage := stamped current row now
  obtain ⟨d, kept, withdrawn, fields, _, body, _, _, _, _⟩ :=
    Withdrawal.withdraw (advanced updatedPage a) after false
  have updated : current = {image s none with attached := current.attached} := by
    rw [← same]; exact installed.updated
  have exactRows : current.attached.val = [row] := by rw [rows, same]; rfl
  have empty : entry.activation.fields (advanced updatedPage a) after.id = ok (image a none) := by
    rw [owner]
    have ownerNone : updatedPage.size_owner = none := by unfold updatedPage stamped; rw [updated]; rfl
    have removed : updatedPage.attached.val.filter (fun r => r.id != site.id) = [] := by
      simp [updatedPage, stamped, marked, matched]
    simp only [entry.activation.fields, advanced, alloc.vec.Vec.retain, bind_tc_eq, bind_ok, Sizing.ownerEq,
      entry.activation.fields.closure.Insts.CoreOpsFunctionFnMutTupleShared1AttachmentBool.call_mut,
      filterOk, decide_eq_true_eq, removed, ownerNone, reduceCtorEq, ↓reduceIte, ↓reduceDIte, List.length_nil, Nat.zero_le]
    unfold updatedPage stamped
    rw [updated]; rfl
  have samePage := ok_injective (fields.symm.trans empty)
  refine ⟨row, kept, exactRows, matched, ⟨⟨channelHandle h, stored, id.trans owner.symm, close⟩, ?_, ?_, ?_⟩, samePage⟩
  · intro endpoint maps
    obtain ⟨cleared, clear, lost⟩ := Ticket.clear (maps endpoint.pending)
    refine ⟨_, _, Ticket.owners endpoint, clear, lost, fun _ ne => by simp [Ticket.put, ne], ?_⟩
    intro c out
    obtain ⟨_, actual, _, stale⟩ := Ticket.stopped (maps endpoint.pending) c out
    cases ok_injective (actual.symm.trans clear)
    simpa [Ticket.put] using stale
  · rw [WriterServeProof.gate]; rfl
  · refine ⟨d, withdrawn, fields, by rw [samePage]; rfl, body, ?_, ?_⟩
    · rw [samePage, Withdrawal.last]; rfl
    · have validKept : Pages.Valid kept := by
        rw [samePage]; exact valid history (by simp [UScalar.inBounds]) none
      exact Withdrawal.received kept validKept after.id none []

end ScopedLoss
