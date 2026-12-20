import Observed
import PublicationEffects
import V2.SessionShape

open V2.Payload
open Aeneas Aeneas.Std Result entry entry.proto.message

namespace Publication

theorem stateName (s : statuscheck.proto.message.ProgramState) :
    Pages.program (Observed.state s) = ProgramProof.state s ∧
    V2.Payload.programState.accepts .send (.str (V2.Payload.programName (ProgramProof.state s))) := by
  cases s <;> exact ⟨rfl, by apply Fields.variant; decide⟩

theorem ackNames :
    statuscheck.proto.message.ProgramState.ACKABLE.val.map ProgramProof.state =
      V2.ProgramState.all.filter V2.Program.ackable := by
  simp [statuscheck.proto.message.ProgramState.ACKABLE]
  rfl

theorem reasonName (r : StatusReason) (id : String) (record : V2.StatusRecord) (ids : List String) :
    V2.Payload.statusReason.accepts .send (.str (reason r).name) ∧
    (V2.Publication.Event.valid (.programStatusChanged id record (reason r)) ↔
      r = .Report ∨ r = .Ack) ∧
    (V2.Publication.Event.valid (.programStatusRemoved id ids (reason r)) ↔
      ids ≠ [] ∧ (r = .Clear ∨ r = .Prompt ∨ r = .Exit ∨ r = .Restore ∨ r = .Evicted)) := by
  cases r <;> refine ⟨by apply Fields.variant; decide, ?_, ?_⟩ <;>
    simp [V2.Publication.Event.valid, reason]

open entry.journal.publication

theorem closedName (why : ClosedReason) (msg : Option String) :
    let text := (ending (.Frame (.Closed ⟨why, msg⟩))).reason
    closed_text why = ok text ∧ V2.Payload.closedReason.accepts .send (.str text) := by
  cases why <;> refine ⟨rfl, ?_⟩ <;> simp only [ending] <;>
    apply Fields.variant <;> decide

theorem progressName (s : proto.message.ProgressState) :
    V2.Payload.progressState.accepts .send (.str (progress s).name) ∧
    (progress s).name = match s with
      | .Remove => "remove"
      | .Set => "set"
      | .Error => "error"
      | .Indeterminate => "indeterminate"
      | .Pause => "pause" := by
  cases s <;> exact ⟨by apply Fields.variant; decide, rfl⟩

end Publication
