import Restore.Load
import Observed

open Aeneas Aeneas.Std Result restoring
namespace Restore
noncomputable section

def asTable (rs : Records) (tick : Std.U64) : statuscheck.Records :=
  ⟨rs.val.map fun x => (x.1.id, toRow x.1, x.2), tick⟩

theorem summary (rs : Records) (tick : Std.U64)
    (bound : ∀ r ∈ reported rs, V2.Program.depth r.record.id ≤ Std.Usize.max)
    (p : entry.pages.Session) (valid : Pages.Valid p) (inspect : Bool) :
    ∃ v, Observed.observe p (asTable rs tick) inspect = ok v ∧
      Pages.project v = { Pages.full p with
        programStatus := if inspect then some (V2.Program.resolved (reported rs)) else none
        attention := V2.Program.attention (reported rs) } := by
  have keys : ProgramProof.Keyed (asTable rs tick).by_id := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    rfl
  have proj : (ProgramProof.table (asTable rs tick)).rows = reported rs := by
    simp [ProgramProof.table, asTable, reported, ProgramProof.row, Function.comp_def, rowProjection]
  have depth : ∀ c ∈ (asTable rs tick).by_id, V2.Program.depth c.2.1.id ≤ Std.Usize.max := by
    intro c h
    rw [← proj] at bound
    exact bound (ProgramProof.row c) (List.mem_map_of_mem h)
  simpa only [Observed.view, proj] using Observed.session p valid (asTable rs tick)
    keys (by simp [asTable]) depth inspect

def asCommand (x : Saved.proto.message.Command) : entry.proto.message.Command :=
  ⟨x.start, x.output, x.end, x.exit⟩

def asQueue (cs : Commands) : Saved.history.Commands := ⟨⟨cs.val.map toCommand, 0⟩⟩

def current (cs : Commands) : Result entry.pages.Commands := do
  let x ← (asQueue cs).current
  ok (x.map asCommand)

theorem commandView (cs : Commands) :
    ∃ c, current cs = ok c ∧ c.map Pages.command = V2.Command.current (cs.val.map command) := by
  have h := History.currentV2 (asQueue cs)
  rw [History.current, bind_ok, Result.ok.injEq] at h
  simp only [current, History.current, bind_ok, Result.ok.injEq]
  refine ⟨_, rfl, ?_⟩
  rw [Option.map_map]
  simpa only [asQueue, List.map_map] using! h

end
end Restore
