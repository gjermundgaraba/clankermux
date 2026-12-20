import V2.WaitAckRecord
import ReportProof
import AckProof
import Epoch

open Aeneas Aeneas.Std Result entry entry.plain.decision

namespace ProgramProof

theorem exitRows (s next : statuscheck.Session)
    (k : Keyed s.records.by_id) (m : Marked s.records.by_id)
    (order : V2.Program.Ordered (table s.records).rows)
    (room : s.records.by_id.length ≤ Std.Usize.max) (capacity : s.events.val.length < Std.Usize.max)
    (run : s.exit_cleanup = ok next) :
    V2.Program.AfterExit (table s.records) (table next.records) := by
  obtain ⟨out, _, call, _, _, rows, _⟩ := ReportProof.onExit s k m order room capacity
  obtain rfl := ok_injective (run.symm.trans call)
  rw [rows]
  exact .cleanup

end ProgramProof

namespace Wait

def Selected (records : Records) (w : Waiter) (answer : Option entry.proto.message.StatusRecord) : Prop :=
  match w.facts.status with
  | none => answer = none
  | some filter => ∃ it rest,
    Records.resolved_since wanted records w.status_since filter = ok it ∧
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next statusIter resolveWaiting it =
      ok (answer, rest)

private theorem selected (records : Records) (key : Keyed records) (w : Waiter) :
    Selected records w (firstRecord records w.status_since w.facts.status) := by
  unfold Selected
  cases w.facts.status with
  | none => rfl
  | some filter => exact selection records key w.status_since filter

theorem ackRecord (s : statuscheck.Session) (ids : Option (Slice String))
    (keys : ProgramProof.Keyed s.records.by_id) (marks : ProgramProof.Marked s.records.by_id)
    (room : s.events.val.length + s.records.by_id.length ≤ Std.Usize.max)
    (call : s.calls.val.length < Std.Usize.max) :
    ∃ reply next, statuscheck.Session.ack s ids = ok (reply, next) ∧
      next.records.tick = s.records.tick ∧
      (∀ {start}, V2.Program.AfterExit start (ProgramProof.table s.records) →
        V2.Program.AfterExit start (ProgramProof.table next.records)) ∧
      ∀ {w : Waiter} {v : V2.Wait.Arm} {compile now}, armedLike compile now w v →
        ∀ before after, asTable before = s.records → asTable after = next.records →
          ∃ initial saved, Selected before w initial ∧ Selected after w saved ∧
            saved.map Pages.record = (initial.map Pages.record).map
              (V2.Wait.markSelected (ids.map (·.val))) := by
  obtain ⟨reply, next, _, run, _, _, tick, postKeys, _, rows, _⟩ := ProgramProof.sessionAck s ids keys marks room call
  refine ⟨reply, next, run, tick, ?_, ?_⟩
  · intro start prior
    have step : ProgramProof.table next.records =
        {ProgramProof.table s.records with rows :=
          (V2.Program.ack (ids.map (·.val)) (ProgramProof.table s.records).rows).2} := by
      rw [← rows]
      simp only [ProgramProof.table, tick]
    rw [step]
    exact prior.edit _
  intro w v compile now armed before after initial saved
  have first : Keyed before := by rwa [Keyed, initial]
  have last : Keyed after := by rwa [Keyed, saved]
  refine ⟨_, _, selected before first w, selected after last w, ?_⟩
  rw [statusSpec armed, statusSpec armed, orderedReports after, orderedReports before,
    initial, saved, rows]
  exact V2.Wait.ackRecord v _ _

end Wait
