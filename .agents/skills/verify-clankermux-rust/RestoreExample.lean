import Restored

open Aeneas Aeneas.Std Result restoring V2.Restore
namespace Restore.Example
noncomputable section

def cfg : Config :=
  let z := 0#u64
  ⟨⟨1048576#u64, 256#u64, z, z, z, z, 2#u64, 4#u64, z, 2#u64, 1#u64, 1#u64, z, z, 2#u64, z⟩⟩

def epoch := "1970-01-01T00:00:00Z"

def selected (args : alloc.vec.Vec String) : park.Loaded :=
  let records : Inputs := .from
    [⟨"a", .Working, none, none, none, none, none, epoch, none⟩,
     ⟨"b", .Done, none, some "sh", none, none, none, epoch, some false⟩] (by simp; scalar_tac)
  let commands : Commands := .from [⟨1#u64, some 2#u64, some 5#u64, some 7#i32⟩] (by simp; scalar_tac)
  let s : restoring.proto.message.Session := {
    id := "s", label := "ab", status := .Running, argv := args, cwd := "/tmp", pid := some 42#u32
    cols := 81#u16, rows := 24#u16, title := "abcé", pwd := "/tmp", on_exit := .Keep
    created_at := epoch, exited_at := none, exit := none, offset := 123#u64, marker := 4#u64
    attachments := .new _, command := none, program_status := some records, attention := none
    size := ⟨.Fixed, some 22#u64⟩ }
  ⟨⟨3#u32, Recovery.engine, epoch, s, commands⟩, [50]⟩

theorem valid (args : alloc.vec.Vec String) : WellFormed (selected args) := by
  constructor
  · suffices ∀ r ∈ (saved (selected args)).session.programStatus.getD [], V2.Program.hasMark r by
      change ∀ x ∈ (incoming _).val, _
      intro x mem
      apply this
      rw [saved, ← (normalized _).2]
      exact List.mem_map_of_mem mem
    simp [selected, saved, session, V2.Program.hasMark, record, state, V2.Program.ackable]
  · change 2 ≤ Std.U64.max; scalar_tac
  · change ∀ x : V2.Reported, x ∈ [⟨⟨"b", .done, none, some "sh", none, none, none, epoch, some false⟩, 1⟩] →
      V2.Program.depth x.record.id ≤ Std.Usize.max
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    change 1 ≤ Std.Usize.max; scalar_tac
  · change 5 ≤ Std.U32.max; scalar_tac
  · change 4 ≤ Std.U32.max; scalar_tac

def args : alloc.vec.Vec String := .from ["/bin/true", "xy"] (by simp; scalar_tac)

theorem restored :
    ∃ t v, Observed (selected args) cfg 1#u64 t ∧ read t 1#u64 true = ok v ∧
      (Pages.project v).status = .restored ∧
      (Pages.project v).title = "abc" ∧ (Pages.project v).size = ⟨.fixed, none⟩ ∧
      (Pages.project v).command = some ⟨1, some 2, some 5, some 7⟩ ∧
      ((Pages.project v).programStatus.getD []).map (·.id) = ["b"] ∧
      (Pages.project v).attention.map (·.record) = some "b" ∧
      Fits (advertised cfg.limits) (Pages.project v) := by
  obtain ⟨t, observed⟩ := installedView _ cfg 1#u64 (valid args)
  have ⟨_, _, _, _, _, view⟩ := observed
  obtain ⟨v, call, fields⟩ := view true
  refine ⟨t, v, observed, call, ?_⟩
  rw [fields]
  have text : (limits cfg.limits).text = 4 := by
    change min 4 Std.Usize.max = 4; scalar_tac
  simp only [visible, text]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by change 2 ≤ 2 ∧ 4 ≤ 4 ∧ 11 ≤ 256; decide⟩

end
end Restore.Example
