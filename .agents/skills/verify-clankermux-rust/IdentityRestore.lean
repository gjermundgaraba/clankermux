import IdentityProof
import Restored

open Aeneas Aeneas.Std Result V2.Recovery

namespace IdentityProof
noncomputable section

def project (x : startup.Loaded) : identity.ParkFile :=
  ⟨⟨x.file.session.id⟩⟩

structure Readable (d : Directory) (files : Restore.Files) : Prop where
  valid : Recovery.Valid d
  bounds : Recovery.Bounds d
  headers : ∀ n, (files n).map Restore.header = (d.files n).header
  parsed : ∀ n f, files n = some f → Restore.WellFormed ⟨f, n⟩ ∧
    f.session.id.toByteArray.size ≤ Std.U32.max

def Inserted (files : Restore.Files) (cfg : restoring.Config) (tick : Std.U64)
    (x : startup.Loaded) (s : restoring.park.Loaded) :=
  Restore.materialize files x = some s ∧ s.file.session.id = stored (project x) ∧
    ∃ t, Restore.Observed s cfg tick t

theorem selected (d : Directory) (files : Restore.Files) (cfg : restoring.Config) (tick : Std.U64)
    (ready : Readable d files) (x : startup.Loaded) (found : x ∈ Recovery.fromDir d) :
    (∃ s, Inserted files cfg tick x s) ∧ (stored (project x)).toByteArray.size ≤ Std.U32.max := by
  obtain ⟨xs, attempts, start, choice⟩ :=
    Restore.fromDirectory d files cfg tick ready.valid ready.bounds ready.headers
      (fun n f h => (ready.parsed n f h).1)
  obtain ⟨ys, results, run, rows, _⟩ :=
    Recovery.startupResult d ready.valid ready.bounds (alloc.vec.Vec.new _) (by simp; scalar_tac)
  rw [start] at run
  have same := (Prod.mk.inj (ok_injective run)).1
  have mem : x ∈ xs.val := by
    rw [same, rows]
    simpa [Recovery.fromDir] using found
  cases h : (Recovery.observe d).outcome <;> rw [h] at choice
  · simp [choice] at mem
  · simp [choice] at mem
  obtain ⟨y, s, t, eq, decoded, key, _, obs⟩ := choice
  rw [eq] at mem
  obtain rfl := List.mem_singleton.mp mem
  have fit : s.file.session.id.toByteArray.size ≤ Std.U32.max := by
    unfold Restore.materialize at decoded
    split at decoded
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp decoded
      exact (ready.parsed _ f hf).2
    · contradiction
  exact ⟨⟨s, decoded, key.symm, t, obs⟩, by rw [stored, project, key]; exact fit⟩

open restoring (Config)

def register (cfg : Config) (tick : Std.U64) (state : Result Installed)
    (file : restoring.park.Loaded) : Result Installed := do
  let prior ← state
  let after ← Restore.restart cfg file tick
  match after.actions.val with
  | .Insert _ (.Standalone t) :: _ => identity.install ⟨⟨t.id⟩⟩ prior
  | _ => fail .panic

private theorem registers {s cfg tick t} (obs : Restore.Observed s cfg tick t) (m : Installed) :
    t.id = s.file.session.id ∧
    register cfg tick (ok m) s = identity.install ⟨⟨s.file.session.id⟩⟩ m := by
  obtain ⟨after, rest, call, inserted, image, _⟩ := obs
  have id : t.id = s.file.session.id := by
    unfold Restore.image at image
    split at image
    · contradiction
    · exact congrArg V2.Restore.Image.id (Option.some.inj image)
  exact ⟨id, by simp only [register, bind_ok, call, inserted, id]⟩

def Registered (s : restoring.park.Loaded) (cfg : Config) (tick : Std.U64)
    (t : restoring.installed.Session) (key : String) :=
  t.id = key ∧ ∃ m, register cfg tick (ok fun _ => none) s = ok m ∧
    ∃ fits, ∀ handle, (registry m handle).sessions (toStr key fits) = some (.Standalone (handle t.id))

theorem registered {s cfg tick t} (obs : Restore.Observed s cfg tick t) (key : String)
    (id : s.file.session.id = key) (fits : key.toByteArray.size ≤ Std.U32.max) :
    Registered s cfg tick t key := by
  obtain ⟨same, step⟩ := registers obs (fun _ => none)
  subst key
  rw [install _ ⟨⟨s.file.session.id⟩⟩ fits] at step
  exact ⟨same, _, step, fits, fun handle => by simp [registry, same, stored]⟩

def callback (cfg : Config) (tick : Std.U64) :
    core.ops.function.FnMut (Result Installed) restoring.park.Loaded Unit :=
  ⟨⟨fun _ _ => ok ()⟩, fun m f => ok ((), register cfg tick m f)⟩

def Related (root : Option (List (Option Directory))) (files : Directory → Restore.Files)
    (cfg : Config) (tick : Std.U64) (x : startup.Loaded) (s : restoring.park.Loaded) :=
  ∃ d ∈ listed root, x ∈ Recovery.fromDir d ∧ Inserted (files d) cfg tick x s

theorem sameDirectory {root files cfg tick x s} (related : Related root files cfg tick x s)
    (d : Directory) (n : FileName) (part : Str) (leaf : x.snapshot_path = .leaf d n part) :
    d ∈ listed root ∧ x ∈ Recovery.fromDir d ∧
      (files d) n = some s.file ∧ s.snapshot_path = n := by
  obtain ⟨origin, listed, fromDir, decoded, _⟩ := related
  have source : origin = d := by
    unfold Recovery.fromDir at fromDir
    cases h : (Recovery.observe origin).outcome <;> simp [h, Recovery.restored] at fromDir
    subst x
    exact (startup.std.path.Path.leaf.inj leaf).1
  subst origin
  rw [Restore.materialize, leaf] at decoded
  obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp decoded
  exact ⟨listed, fromDir, found, rfl⟩

private theorem collect {X Y : Type} {r : X → Y → Prop} {xs : List X}
    (ready : ∀ x ∈ xs, ∃ y, r x y) : ∃ ys, List.Forall₂ r xs ys := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, first⟩ := ready x (by simp)
    obtain ⟨ys, rest⟩ := ih fun z hz => ready z (by simp [hz])
    exact ⟨y :: ys, .cons first rest⟩

private theorem agreement {root files cfg tick xs ys}
    (order : List.Forall₂ (Related root files cfg tick) xs ys)
    (fits : ∀ f ∈ xs.map project, (stored f).toByteArray.size ≤ Std.U32.max) (m : Installed) :
    ys.foldl (register cfg tick) (ok m) = load m (xs.map project) := by
  induction order generalizing m with
  | nil => rfl
  | @cons x s xs ys first rest ih =>
    obtain ⟨_, _, _, _, key, t, obs⟩ := first
    have step := (registers obs m).2
    rw [key] at step
    change register cfg tick (ok m) s = identity.install (project x) m at step
    rw [List.foldl_cons, step, List.map_cons, load, install m _ (fits _ (by simp)), bind_ok]
    exact ih (fun f hf => fits f (by simp [hf])) _

abbrev Ready (root : Option (List (Option Directory))) (files : Directory → Restore.Files) :=
  ∀ xs, root = some xs → xs.length ≤ Std.Usize.max ∧ ∀ d, some d ∈ xs → Readable d (files d)

structure Startup (root : Option (List (Option Directory))) (files : Directory → Restore.Files)
    (cfg : Config) (tick : Std.U64) (handle : String → Std.U64)
    (xs : alloc.vec.Vec startup.Loaded) (m : Installed) : Prop where
  loaded : ∃ reports, startup.load (.root root) (alloc.vec.Vec.new _) = ok (xs, reports)
  registered : ∃ ys, List.Forall₂ (Related root files cfg tick) xs.val ys.val ∧
    restoring.startup (callback cfg tick) (ok (fun _ => none)) ys = ok (ok m)
  entries : load (fun _ => none) (xs.val.map project) = ok m
  fits : ∀ f ∈ xs.val.map project, (stored f).toByteArray.size ≤ Std.U32.max
  lookup : ∀ id (fits : id.toByteArray.size ≤ Std.U32.max),
    (registry m handle).sessions (toStr id fits) =
      if id ∈ (xs.val.map project).map stored then some (.Standalone (handle id)) else none

theorem afterStartup (root : Option (List (Option Directory))) (files : Directory → Restore.Files)
    (cfg : Config) (tick : Std.U64) (ready : Ready root files) (handle : String → Std.U64) :
    ∃ xs m, Startup root files cfg tick handle xs m := by
  obtain ⟨xs, rs, call, names, _⟩ := Recovery.loadAll root
    (fun l h => ⟨(ready l h).1, fun d i => ⟨((ready l h).2 d i).valid, ((ready l h).2 d i).bounds⟩⟩)
  have check (x : startup.Loaded) (mem : x ∈ xs.val) :
      (∃ s, Related root files cfg tick x s) ∧
      (stored (project x)).toByteArray.size ≤ Std.U32.max := by
    rw [names] at mem
    obtain ⟨d, origin, fromDir⟩ := List.mem_flatMap.mp mem
    have read : Readable d (files d) := by
      cases h : root with
      | none => simp [listed, h] at origin
      | some ds => apply (ready ds h).2; simpa [listed, h] using origin
    have result := selected d (files d) cfg tick read x fromDir
    obtain ⟨s, inserted⟩ := result.1
    exact ⟨⟨s, d, origin, fromDir, inserted⟩, result.2⟩
  have small : ∀ f ∈ xs.val.map project, (stored f).toByteArray.size ≤ Std.U32.max := by
    intro f mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact (check x hx).2
  obtain ⟨m, loaded, entries⟩ := recovered _ handle small
  obtain ⟨mat, order⟩ := collect fun x hx => (check x hx).1
  let ys := alloc.vec.Vec.from mat (by rw [← order.length_eq]; simp)
  have registered := Restore.startupOrder (callback cfg tick) (register cfg tick)
    (fun _ _ => rfl) ys (ok fun _ => none)
  rw [show ys.val = mat from alloc.vec.Vec.from_val _ _, agreement order small, loaded] at registered
  exact ⟨xs, m, ⟨rs, call⟩, ⟨ys, by simpa [ys] using order, registered⟩, loaded, small, entries⟩

namespace Example
open LaunchCheck

def startupConfig : Config :=
  let n := 64#u64
  ⟨⟨n,n,n,n,n,n,n,n,n,n,n,n,n,n,n,n⟩⟩

theorem createAfterStartup (root : Option (List (Option Directory))) (files : Directory → Restore.Files)
    (tick : Std.U64) (ready : Ready root files) (handle : String → Std.U64)
    (draw : String) (format : V2.Identity.v4 draw) :
    Restore.advertised startupConfig.limits = limits fresh.config.limits ∧
    ∃ xs m l view next events receipt,
      let initial := registry m handle
      let r : Resources := ⟨initial, ⟨[],0⟩, 2#u64, fun _ => view, ⟨false,0#u64⟩, 0#u64⟩
      let key := toStr draw (bounds draw format).1
      Startup root files startupConfig tick handle xs m ∧
      identity.issue draw = ok l ∧ observed l body r .create ∧ view.id = draw ∧
      publish r (createResponse {fresh with id := l.id} "/s" defaultCreate dirs true none) =
        ok (.Ok receipt, next, events) ∧
      receipt.session = draw ∧ Life.lookup next key (.ok 2) ∧
      ∀ id (fits : id.toByteArray.size ≤ Std.U32.max), id ≠ draw →
        Life.slot (next.sessions (toStr id fits)) = Life.slot (initial.sessions (toStr id fits)) := by
  obtain ⟨xs, m, startup⟩ := afterStartup root files startupConfig tick ready handle
  obtain ⟨m',l,v,next,events,receipt,loaded,issue,observation,published,view,same,lookup,_,slots⟩ :=
    afterRestore _ handle startup.fits draw format
  rw [startup.entries] at loaded
  obtain rfl := ok_injective loaded
  refine ⟨rfl, xs, m, l, v, next, events, receipt, startup, issue, observation, view, published, same,
    lookup, fun id fits distinct => ?_⟩
  rw [slots, ite_eq_right distinct, startup.lookup]
  split <;> rfl

end Example
end
end IdentityProof
