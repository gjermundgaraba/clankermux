import SaveCaptureProof
import RestoreExample
import IdentityRestore
import V2.Restart

open Aeneas Aeneas.Std Result restoring V2.Restart

namespace Restart
noncomputable section

def decoded (f : park.ParkFile) : V2.SaveCut.File :=
  ⟨f.version.val, f.engine, f.parked_at, Restore.session f.session, f.commands.val.map Restore.command⟩

def Initial (s : park.Loaded) (d : V2.Recovery.Directory) (cfg : Config) (tick : Std.U64)
    (file : V2.SaveCut.File) :=
  ∃ xs attempts t, startup.one (.session d) (alloc.vec.Vec.new _) Recovery.fresh false =
      ok (xs, attempts, false) ∧
    xs.val = [Recovery.loaded d s.snapshot_path (header file)] ∧
    attempts.val = (Recovery.observe d).attempts.map (Recovery.path d) ∧
    Restore.Observed s cfg tick t ∧ IdentityProof.Registered s cfg tick t file.session.id ∧
    ∀ inspect, ∃ v, Restore.read t tick inspect = ok v ∧
      Pages.project v = V2.Restore.visible (loaded file s.snapshot_path) (Restore.limits cfg.limits) inspect

theorem install (s : park.Loaded) (d : V2.Recovery.Directory) (cfg : Config) (tick : Std.U64)
    (file : V2.SaveCut.File) (g : Nat)
    (valid : Recovery.Valid d) (bounds : Recovery.Bounds d)
    (retained : Retained d s.snapshot_path g file) (bound : g < 2^64)
    (format : file.version = V2.Recovery.version) (engine : file.engine = Recovery.engine)
    (readback : decoded s.file = file) (fits : file.session.id.toByteArray.size ≤ Std.U32.max)
    (wf : Restore.WellFormed s) :
    Initial s d cfg tick file := by
  have found := recoverRetained _ _ _ _ retained bound format
  rw [engine] at found
  change (Recovery.observe d).outcome = _ at found
  have quiet : (Recovery.observe d).warn = false := by
    obtain ⟨ns, o, yes, _⟩ := Recovery.perSession d valid bounds
    rw [yes] at found ⊢
    cases o <;> simp [V2.Recovery.finish] at found ⊢
  obtain ⟨xs, attempts, call, rows, actions⟩ :=
    Recovery.startupResult d valid bounds (alloc.vec.Vec.new _) (by simp; scalar_tac)
  rw [quiet] at call
  rw [found] at rows
  obtain ⟨t, obs⟩ := Restore.installedView s cfg tick wf
  refine ⟨xs, attempts, t, call, by simpa [Recovery.restored] using rows, actions, obs,
    IdentityProof.registered obs _ (congrArg (fun f => f.session.id) readback) fits, fun inspect => ?_⟩
  obtain ⟨_, _, _, _, _, views⟩ := obs
  obtain ⟨v, read, projection⟩ := views inspect
  exact ⟨v, read, by rw [projection, ← readback]; rfl⟩

open SaveCapture

theorem roundTrip {encodes screen x a bytes history}
    (issued : Issued encodes screen x a bytes history) (engine : a.engine = Recovery.engine)
    (s : park.Loaded) (wf : Restore.WellFormed s) (d : V2.Recovery.Directory)
    (bounds : Recovery.Bounds d) (names : Recovery.Valid d)
    (cfg : Config) (tick : Std.U64) :
    let p := packet x a bytes
    history.Genuine p.file.session.cursor ∧
    ∃ (f : persist.ParkFile) (n : Std.U64) (r : parking.Finish SaveTurn.Bytes persist.ParkFile),
      let report := SaveTurn.saved a.sys a.root f n bytes.slice
      let image := Persist.image a.sys f n bytes.slice
      let dir := a.root ++ [p.key.id, toString n.val]
      let reply : core.result.Result Unit persist.Error := if report.outcome.ok then .Ok () else .Err .Other
      Persist.file f = p.file ∧ n.val = p.generation ∧ p.file.session.id = p.key.id ∧
      report = Persist.swept a.sys n (V2.Persist.save a.sys.world a.root p.key.id
        (!a.sys.existsDir (a.root ++ [p.key.id])) image) ∧
      (do let gone ← a.after.terminal.gone
          parking.captured ⟨a.last⟩ (.Ok (some (bytes.slice, f))) a.millis (SaveTurn.translated reply) gone) =
        ok (r, ⟨n⟩) ∧
      Parking.writes r = some (f, n.val, bytes.slice) ∧
      persist.write a.sys a.root f n bytes.slice =
        ok (reply, {a.sys with world := report.world}) ∧
      (report.outcome.published = true →
        Replaced a.sys.world a.root p.key.id (!a.sys.existsDir (a.root ++ [p.key.id])) image dir ∧
        (∀ old, V2.Persist.visible old image report.outcome =
          some ⟨p.generation, image.metadata, p.bytes⟩) ∧
        (∀ (read : os.Path → Option (List UInt8)) (parse : List UInt8 → Option park.ParkFile),
          Retained d s.snapshot_path n.val p.file →
          read (dir ++ [V2.Persist.metadataName]) = some image.metadata →
          read (dir ++ [V2.Persist.snapshotName]) = some image.snapshot →
          parse image.metadata = some s.file →
          decoded s.file = p.file →
          (read (dir ++ [V2.Persist.metadataName])).bind parse = some s.file ∧
          read (dir ++ [V2.Persist.snapshotName]) = some p.bytes ∧
          Initial s d cfg tick p.file)) := by
  intro p
  obtain ⟨_, _, _, _, _, _, _, coherent, cursor, _, f, _, file, _, _, delivered⟩ := issued
  obtain ⟨n, r, generation, captured, writes, write, _, _, saved⟩ := delivered
  have number : n.val = p.generation := generation.trans coherent.generation.symm
  have snapshot : (Persist.image a.sys f n bytes.slice).snapshot = p.bytes :=
    SaveCapture.rawBytes bytes
  refine ⟨cursor, f, n, r, file, number, rfl, saved, captured, writes, write, fun published => ⟨?_, ?_, ?_⟩⟩
  · rw [saved, Persist.swept, (V2.Persist.sweepGate ..).1] at published
    exact renamed _ _ _ _ _ published
  · intro old
    rw [V2.Persist.visible, ite_eq_left published]
    exact congrArg some (congrArg₂ (fun g b => V2.Persist.Image.mk g
      (Persist.image a.sys f n bytes.slice).metadata b) number snapshot)
  · intro read parse retained metadata pair parsed readback
    refine ⟨by rw [metadata, Option.bind_some, parsed], pair.trans (congrArg some snapshot), ?_⟩
    exact install s d cfg tick p.file n.val names bounds retained (by scalar_tac) rfl engine readback x.fits wf

end
end Restart
