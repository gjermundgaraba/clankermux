import Restore.Session
import Recovery

open Aeneas Aeneas.Std Result restoring V2.Restore
namespace Restore
noncomputable section

def restart (cfg : Config) (s : park.Loaded) (tick : Std.U64) :=
  Registry.restore callback callback callback (fresh cfg) s restoreRows restoreCommands (publish tick)

def summaryView (cfg : Config) (s : park.Loaded) := visible (saved s) (limits cfg.limits) false

theorem commit (s : park.Loaded) (cfg : Config) (tick : Std.U64) (h : WellFormed s) :
    effect (restart cfg s tick) cfg
      (actions (saved s) (limits cfg.limits) (load retained (saved s)) (summaryView cfg s)) := by
  apply transfer _ _ _ _ _ _ _ (loaders s h)
  intro t hi
  obtain ⟨v, call, projection⟩ := toProto s cfg ⟨"", "", none, none⟩ h t tick hi false
  exact ⟨fromPage v, by simp [publish, call], (pageProjection v).trans projection⟩

def Observed (s : park.Loaded) (cfg : Config) (tick : Std.U64) (t : installed.Session) :=
  ∃ after rest, restart cfg s tick = ok after ∧
    after.actions.val = .Insert s.file.session.id (.Standalone t) :: rest ∧
    image t = some (install (saved s) (limits cfg.limits) (load retained (saved s)) (summaryView cfg s)) ∧
    ∀ inspect, ∃ v, read t tick inspect = ok v ∧
      Pages.project v = visible (saved s) (limits cfg.limits) inspect

theorem installedView (s : park.Loaded) (cfg : Config) (tick : Std.U64) (h : WellFormed s) :
    ∃ t, Observed s cfg tick t := by
  obtain ⟨after, t, rest, run, insert, hi, _⟩ := observed _ _ _ _ _ (commit s cfg tick h)
  exact ⟨t, after, rest, run, insert, hi, toProto s cfg _ h t tick hi⟩

def advertised (l : restoring.proto.limits.Limits) : V2.Limits :=
  ⟨l.max_frame.val, l.control_body.val, l.ring.val, l.input_queue.val, l.scrollback.val,
   l.continuation.val, l.label.val, l.text.val, l.markers.val, l.records.val, l.commands.val,
   l.page.val, l.hello_timeout.val, l.remove_grace.val, l.events.val, l.attachments.val⟩

theorem fields (s : park.Loaded) (cfg : Config) (tick : Std.U64) (h : WellFormed s) :
    ∃ t, Observed s cfg tick t ∧ ∀ inspect, ∃ v, read t tick inspect = ok v ∧
      v.label = s.file.session.label ∧ v.cwd = s.file.session.cwd ∧ v.argv.val = s.file.session.argv.val ∧
      v.title.utf8ByteSize ≤ cfg.limits.text.val ∧ v.pwd.utf8ByteSize ≤ cfg.limits.text.val ∧
      (Fits (advertised cfg.limits) (Pages.project v) ↔
        Fits (advertised cfg.limits) (saved s).session) := by
  obtain ⟨t, seen⟩ := installedView s cfg tick h
  refine ⟨t, seen, fun inspect => ?_⟩
  obtain ⟨_, _, _, _, _, views⟩ := seen
  obtain ⟨v, call, view⟩ := views inspect
  have sizes := bounded (saved s) (limits cfg.limits) inspect (advertised cfg.limits) (Nat.min_le_left ..)
  rw [← view] at sizes
  exact ⟨v, call, congrArg V2.Session.label view, congrArg V2.Session.cwd view,
    congrArg V2.Session.argv view, sizes⟩

abbrev Files := V2.Recovery.FileName → Option park.ParkFile

def header (f : park.ParkFile) : V2.Recovery.Header :=
  ⟨f.version.val, f.engine, f.session.id⟩

def materialize (files : Files) (x : startup.Loaded) : Option park.Loaded :=
  match x.snapshot_path with
  | .leaf _ n _ => (files n).map fun f => ⟨f, n⟩
  | _ => none

theorem fromDirectory (d : V2.Recovery.Directory) (files : Files) (cfg : Config) (tick : Std.U64)
    (valid : Recovery.Valid d) (bounds : Recovery.Bounds d)
    (decode : ∀ n, (files n).map header = (d.files n).header)
    (wf : ∀ n f, files n = some f → WellFormed ⟨f, n⟩) :
    ∃ xs attempts, startup.one (.session d) (alloc.vec.Vec.new _) Recovery.fresh false =
        ok (xs, attempts, (Recovery.observe d).warn) ∧
      match (Recovery.observe d).outcome with
      | .empty | .skip => xs.val = []
      | .loaded n h => ∃ x s t, xs.val = [x] ∧
        materialize files x = some s ∧
        x.file.session.id = s.file.session.id ∧
        matchesSelection (saved s) (.loaded n h) ∧ Observed s cfg tick t := by
  obtain ⟨xs, attempts, run, output, _⟩ :=
    Recovery.startupResult d valid bounds (alloc.vec.Vec.new _) (by simp; scalar_tac)
  refine ⟨xs, attempts, run, ?_⟩
  rw [output]
  cases h : (Recovery.observe d).outcome with
  | empty | skip => simp [Recovery.restored]
  | loaded n hd =>
    have same : (d.files n).header = some hd := by
      unfold Recovery.observe V2.Recovery.recover at h
      split at h
      · contradiction
      next ns _ =>
        have finish (xs : List V2.Recovery.FileName) (o : V2.Recovery.Outcome) :
            (V2.Recovery.finish xs o).outcome = o := by cases o <;> rfl
        simp only [finish] at h
        exact (V2.Recovery.loadedNewest _ _ _ ns n hd h).2.2.2.2.1
    rw [← decode] at same
    obtain ⟨f, atName, rfl⟩ := Option.map_eq_some_iff.mp same
    obtain ⟨t, result⟩ := installedView _ cfg tick (wf n f atName)
    refine ⟨Recovery.loaded d n (header f), ⟨f, n⟩, t, by simp [Recovery.restored],
      ?_, rfl, ⟨_, rfl, rfl⟩, result⟩
    simp [materialize, Recovery.loaded, atName]

end
end Restore
