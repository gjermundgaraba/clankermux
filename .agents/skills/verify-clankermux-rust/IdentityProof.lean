import V2.Identity
import Shutdown
import Launch
import Subscription
import PagesObservation
import IdentityModel.Funs

open Aeneas Aeneas.Std Result V2.Identity

namespace IdentityProof

theorem boot (s : String) : identity.boot s = ok ⟨s⟩ := rfl

theorem issued (s : String) : identity.issue s = ok ⟨s⟩ := rfl

theorem terminal (l : identity.Launch) : identity.terminal l = ok ⟨⟨l.id⟩⟩ := rfl

theorem history (prior reserved draws : List String) (h : Valid prior) :
    ∃ launches, draws.mapM identity.issue = ok launches ∧
      (Assigns prior reserved (launches.map identity.Launch.id) ↔
        Valid (draws.reverse ++ prior) ∧ ∀ s ∈ draws, s ∉ reserved) := by
  have calls : draws.mapM identity.issue = ok (draws.map identity.Launch.mk) := by
    induction draws with
    | nil => rfl
    | cons a xs ih => simp [List.mapM_cons, issued, ih, Functor.map]
  refine ⟨_, calls, ?_⟩
  simpa [Function.comp_def] using nonreuse prior reserved draws h

theorem welcome (draw : String) (a : gate.Access) (config : gate.Config)
    (h : gate.proto.message.Hello) (version : h.version.val = V2.protocolVersion)
    (engine : String) (bound : engine.toByteArray.size ≤ Std.U32.max)
    (scope : Admission.small (Admission.authority a).scope) :
    ∃ r c w, identity.boot draw = ok r ∧
      gate.Connection.start a ⟨config, r.incarnation⟩ = ok c ∧
      gate.Connection.impl.hello c
        (Rendezvous.rawInput (some (V2.Payload.helloObject (Rendezvous.hello h))))
        (.Ok h) (toStr engine bound) = ok (.Ok (.Welcome, 0#u32, w), {c with hello := some h}) ∧
      w.incarnation = draw := by
  obtain ⟨c, init, _, access, reg, _⟩ := Rendezvous.initial a ⟨config, draw⟩
  obtain ⟨_, w, call, result⟩ := Rendezvous.welcome c h version engine bound (access.symm ▸ scope)
  refine ⟨⟨draw⟩, c, w, boot draw, init, call, ?_⟩
  change (Rendezvous.project w).incarnation = draw
  rw [result]
  change c.registry.incarnation = draw
  rw [reg]

theorem foreign (draw : String) (format : v4 draw) (prior : List String)
    (fresh : draw ∉ prior) (previous : String) (old : previous ∈ prior)
    (config : gate.Config) (cfg : entry.journal.Config) {xs d s}
    (h : Journal.Valid cfg.limits xs d s) (bound : xs.length < Std.U64.max)
    (after : Std.U64) (page : entry.proto.message.Page) :
    ∃ root c w oldest latest, identity.boot draw = ok root ∧
      gate.Connection.start .Control ⟨config, root.incarnation⟩ = ok c ∧
      gate.Connection.impl.hello c (Rendezvous.rawInput (some Rendezvous.Example.hi))
        (.Ok Rendezvous.Example.peer) (toStr "vt") =
          ok (.Ok (.Welcome, 0#u32, w), {c with hello := some Rendezvous.Example.peer}) ∧
      Assigns prior [] [w.incarnation] ∧
      entry.journal.Registry.select ⟨cfg, root.incarnation⟩ s true ⟨some after, some previous⟩ page =
        ok (.Ok (Journal.replyFor oldest latest page .gap), none, true) := by
  obtain ⟨root, c, w, started, init, hello, incarnation⟩ :=
    welcome draw .Control config Rendezvous.Example.peer rfl "vt" (by simp [U32.max_eq]; decide +kernel)
      (by simp [Admission.small, Admission.authority, V2.Authority.scope])
  have valid : Assigns prior [] [draw] := ⟨(spelling _ format).1, fresh, by simp, trivial⟩
  rw [boot] at started
  simp at started
  subst root
  obtain ⟨oldest, latest, _, _, selected⟩ := Journal.selection (r := ⟨cfg, draw⟩)
    h bound false ⟨some after, some previous⟩ page
  simp only [Journal.decision, Option.map, restart previous draw prior old valid] at selected
  exact ⟨⟨draw⟩, c, w, oldest, latest, boot draw, init, hello, by rw [incarnation]; exact valid, selected⟩

abbrev Installed := Str → Option identity.runner.Entry

def load (m : Installed) : List identity.ParkFile → Result Installed
  | [] => ok m
  | f :: fs => do
    let n ← identity.install f m
    load n fs

def stored (f : identity.ParkFile) := f.session.id

theorem install (m : Installed) (f : identity.ParkFile)
    (h : (stored f).toByteArray.size ≤ Std.U32.max) :
    identity.install f m = ok (fun k =>
      if k = toStr (stored f) h then some (.Standalone ⟨stored f⟩) else m k) := by
  have room : f.session.id.utf8ByteSize ≤ Std.U32.max := by simpa [stored] using h
  simp [identity.install, stored, identity.alloc.collections.btree.map.BTreeMap.insert,
    lifecycle.alloc.collections.btree.map.BTreeMap.insert, lifecycle.Key.key,
    lifecycle.alloc.string.String.Insts.CoreBorrowBorrowStr.borrow, alloc.string.String.as_str,
    alloc.string.String.Insts.CoreCloneClone.clone, room]
  rfl

theorem replay (m : Installed) (fs : List identity.ParkFile)
    (h : ∀ f ∈ fs, (stored f).toByteArray.size ≤ Std.U32.max) :
    ∃ n, load m fs = ok n ∧ ∀ id (fits : id.toByteArray.size ≤ Std.U32.max),
      n (toStr id fits) = if id ∈ fs.map stored then some (.Standalone ⟨id⟩) else m (toStr id fits) := by
  induction fs generalizing m with
  | nil => exact ⟨m, rfl, by simp⟩
  | cons f fs ih =>
    rw [load, install m f (h f (by simp)), bind_ok]
    obtain ⟨n, call, read⟩ := ih _ (fun x hx => h x (by simp [hx]))
    refine ⟨n, call, fun id fits => ?_⟩
    rw [read]
    simp only [List.map_cons, List.mem_cons, RustString.toStr_inj]
    split_ifs <;> grind

def registry (n : Installed) (handle : String → Std.U64) : lifecycle.State :=
  ⟨fun key => (n key).map fun (.Standalone s) => .Standalone (handle s.id)⟩

theorem recovered (fs : List identity.ParkFile) (handle : String → Std.U64)
    (h : ∀ f ∈ fs, (stored f).toByteArray.size ≤ Std.U32.max) :
    ∃ n, load (fun _ => none) fs = ok n ∧ ∀ id (fits : id.toByteArray.size ≤ Std.U32.max),
      (registry n handle).sessions (toStr id fits) =
        if id ∈ fs.map stored then some (.Standalone (handle id)) else none := by
  obtain ⟨n, call, read⟩ := replay (fun _ => none) fs h
  refine ⟨n, call, fun id fits => ?_⟩
  simp only [registry, read]
  split <;> rfl

open V2.Launch LaunchCheck

def observed (l : identity.Launch) (body : entry.pages.Session) (r : Resources) (kind : Kind) : Prop :=
  kind.terminal = true → ∃ t, identity.terminal l = ok t ∧
    ({body with id := t.session.id} : entry.pages.Session).to_proto false = ok (r.snapshot r.handle) ∧
    (r.snapshot r.handle).id = l.id

def effect (l : identity.Launch) (r : Resources) (body : entry.pages.Session)
    (call : Fallible Receipt) (expected : Except V2.ErrorCode Start) : Prop :=
  match expected with
  | .error e =>
    ∃ c msg, publish r call = ok (.Err (c, msg), r.state, r.events) ∧ code c = some e
  | .ok x =>
    ∃ (snapshot : entry.proto.message.Session) (next : lifecycle.State)
      (events : entry.journal.publication.Pending) (receipt : Receipt)
      (fits : l.id.toByteArray.size ≤ Std.U32.max),
      let supplies := {r with snapshot := fun _ => snapshot}
      let key := toStr l.id fits
      observed l body supplies x.kind ∧
      publish supplies call = ok (.Ok receipt, next, events) ∧
      receipt.session = l.id ∧ x.cmd.id = l.id ∧
      Life.unchanged r.state next key ∧
      Life.slot (next.sessions key) = allocation x.kind r.handle.val r.token.key.val r.watch.val r.token.cancelled ∧
      Life.lookup next key (visible x.kind r.handle.val)

private theorem bridge (l : identity.Launch) (r : Resources)
    (body : entry.pages.Session) (valid : Pages.Valid body)
    (call : Fallible Receipt) (c : Config) (stopping : Bool) (req : Request)
    (cwd : Option String) (env : Env) (io : Observations) (file : Std.U64)
    (fitsId : l.id.toByteArray.size ≤ Std.U32.max)
    (result : ∀ supplies, published supplies call (start c stopping l.id req cwd env io) file) :
    effect l r body call (start c stopping l.id req cwd env io) := by
  cases outcome : start c stopping l.id req cwd env io with
  | error e =>
    specialize result r
    rw [outcome] at result
    exact result.2
  | ok x =>
    have admitted := (successfulStart _ _ _ _ _ _ _ _ outcome).1
    have same := (cwdOfAdmission _ _ _ _ _ _ _ admitted).2
    have valid' : Pages.Valid {body with id := l.id} :=
      ⟨valid.titleLen, valid.pathLen, valid.ring, valid.offset⟩
    obtain ⟨snapshot, callView, view⟩ := Pages.session _ valid' false
    have id : snapshot.id = l.id := congrArg V2.Session.id view
    let supplies := {r with snapshot := fun _ => snapshot}
    specialize result supplies
    rw [outcome] at result
    have fitsX : x.cmd.id.toByteArray.size ≤ Std.U32.max := same.symm ▸ fitsId
    obtain ⟨next, events, publishedCall, other, allocationEq, seen, _⟩ :=
      result fitsX (fun _ => id.trans same.symm)
    refine ⟨snapshot, next, events, receiptOf x file, fitsId,
      fun _ => ⟨⟨⟨l.id⟩⟩, terminal l, callView, id⟩, publishedCall, same, same, ?_, ?_, ?_⟩
    · simpa only [same, supplies] using other
    · simpa only [supplies, same] using congrArg Prod.snd (Option.some.inj allocationEq).symm
    · simpa only [same, supplies] using seen

theorem bounds (s : String) (h : v4 s) :
    s.toByteArray.size ≤ Std.U32.max ∧ s.utf8ByteSize ≤ Std.Usize.max := by
  simp only [String.size_toByteArray, (spelling _ h).2]
  scalar_tac

theorem create (draw : String) (format : v4 draw) (resources : Resources)
    (body : entry.pages.Session) (valid : Pages.Valid body)
    (r : launch.Registry) (socket : String) (p : launch.proto.message.CreateParams)
    (dirs : String → launch.log.Directory) (engine : Bool)
    (failure : Option launch.core.io.error.ErrorKind)
    (h : fits (p.argv.getD r.config.shell).val (p.cwd.getD r.config.home) (p.env.getD []))
    (label : (p.label.getD "").utf8ByteSize ≤ Std.Usize.max) :
    let dir := r.config.log_dir.map dirs
    let path := dir.bind (fun d =>
      if d.1.create (str draw (bounds draw format).2) (toStr ".log") 0#usize then some d.2.1 else none)
    let req := Request.create (p.argv.map (·.val)) (options p)
    ∃ l : identity.Launch, identity.issue draw = ok l ∧ l.id = draw ∧
      effect l resources body (createResponse {r with id := l.id} socket p dirs engine failure)
        (start (config r socket) r.stopping draw req p.cwd (p.env.getD [])
          ⟨path, engine, failure.map ioKind⟩) := by
  intro dir path req
  refine ⟨⟨draw⟩, issued draw, rfl, ?_⟩
  exact bridge _ _ _ valid _ _ _ _ _ _ _ _ (bounds draw format).1
    (createResult {r with id := draw} socket p dirs engine failure h label (bounds draw format).2)

theorem run (draw : String) (format : v4 draw) (resources : Resources)
    (body : entry.pages.Session) (valid : Pages.Valid body)
    (r : launch.Registry) (socket : String) (p : launch.proto.message.RunParams)
    (dirs : List Std.U8 → launch.log.Directory) (engine : Bool)
    (failure : Option launch.core.io.error.ErrorKind)
    (h : fits p.argv.val (p.cwd.getD r.config.home) (p.env.getD []))
    (hd : ∀ path ∈ r.config.log_dir, path.utf8ByteSize ≤ Std.Usize.max) :
    let dir := dirs (launch.utf8 (r.config.log_dir.getD ""))
    let opened := dir.1.create (str draw (bounds draw format).2) (toStr ".log") 0#usize
    let req := Request.run p.argv.val p.interactive
    ∃ l : identity.Launch, identity.issue draw = ok l ∧ l.id = draw ∧
      effect l resources body (runResponse {r with id := l.id} p dirs engine failure)
        (start (config r socket) r.stopping draw req p.cwd (p.env.getD [])
          ⟨if opened then some dir.2.1 else none, engine, failure.map ioKind⟩) := by
  intro dir opened req
  refine ⟨⟨draw⟩, issued draw, rfl, ?_⟩
  exact bridge _ _ _ valid _ _ _ _ _ _ _ _ (bounds draw format).1
    (response {r with id := draw} socket p dirs engine failure h hd (bounds draw format).2)

namespace Example

open LaunchCheck.Example

def fresh : launch.Registry := {server with config := {server.config with log_dir := none}}

def defaultCreate : launch.proto.message.CreateParams :=
  ⟨none, none, none, none, none, none, none, none⟩

def body : entry.pages.Session :=
  ⟨"", "", fresh.config.shell, "/", .Remove, "", none, none, 64#usize,
   alloc.vec.Vec.new _, .Latest, none, ⟨alloc.vec.Vec.new _, none⟩, none,
   .Live ⟨some 42#u32, ⟨80#u16, 24#u16, "", ""⟩,
    ⟨⟨[],0⟩,0#u64,⟨[],0⟩,0#u64,64#usize,64#usize⟩⟩⟩

theorem valid : Pages.Valid body := by
  constructor
  · change 0 ≤ Std.U32.max; exact Nat.zero_le _
  · change 0 ≤ Std.U32.max; exact Nat.zero_le _
  · intro l e
    cases e
    exact Nat.zero_le _
  · exact Nat.zero_le _

def dirs (_ : String) : launch.log.Directory := (MarkerFile.Example.directory [] false, "", 0#u64)

private theorem sizes : fits ["/bin/sh"] "/" [] := by
  simp [fits]
  change 7 ≤ Std.Usize.max ∧ 1 ≤ Std.Usize.max
  scalar_tac

theorem pipe (draw : String) (format : v4 draw) (r : Resources) (log : launch.log.Directory) :
    let request : launch.proto.message.RunParams := ⟨server.config.shell, none, none, false⟩
    let opened := log.1.create (str draw (bounds draw format).2) (toStr ".log") 0#usize
    let success : Start := ⟨⟨draw, ["/bin/sh"], "/", []⟩, .plain, .eofMergedPipe, some log.2.1⟩
    ∃ l : identity.Launch, identity.issue draw = ok l ∧ l.id = draw ∧
      effect l r body (runResponse {server with id := l.id} request (fun _ => log) true none)
        (if opened then .ok success else .error .internal) := by
  intro request opened success
  have path : ∀ path ∈ server.config.log_dir, path.utf8ByteSize ≤ Std.Usize.max := by
    simp [server]
    change 4 ≤ Std.Usize.max
    scalar_tac
  obtain ⟨l, issue, idEq, result⟩ :=
    run draw format r body valid server "/s" request (fun _ => log) true none sizes path
  refine ⟨l, issue, idEq, ?_⟩
  change effect _ _ _ _ (start _ _ _ _ _ _ ⟨if opened then some log.2.1 else none, true, none⟩) at result
  have allowed : rejectCommand (limits server.config.limits) ["/bin/sh"] "/" [] = none := by decide +kernel
  simp [request, server, alloc.vec.Vec.val, config, start, admit, prepare, Request.kind,
    Request.arguments, Kind.managed, commandKind, Bind.bind, Except.bind] at allowed result
  rw [allowed] at result
  cases e : opened <;> rw [e] at result <;> exact result

set_option maxHeartbeats 700000 in
theorem watched (state : lifecycle.State) :
    let draw := "00000000-0000-4000-8000-000000000001"
    let req : launch.proto.message.RunParams := ⟨server.config.shell, none, none, true⟩
    let path := "/log/" ++ draw ++ ".log"
    let log := (MarkerFile.Example.directory [] false, path, 31#u64)
    let key := toStr draw
    ∃ (l : identity.Launch) (view : entry.proto.message.Session) (next : lifecycle.State)
      (events : entry.journal.publication.Pending),
      let r : Resources := ⟨state, ⟨[],0⟩, 4#u64, fun _ => view, ⟨false,2#u64⟩, 7#u64⟩
      v4 draw ∧ identity.issue draw = ok l ∧ observed l body r .interactive ∧
      publish r (runResponse {server with id := l.id} req (fun _ => log) true none) =
        ok (.Ok ⟨draw, some true, some path, some ⟨31#u64, true⟩⟩, next, events) ∧
      view.id = draw ∧ Life.lookup next key (.ok 4) ∧
      Life.slot (next.sessions key) = V2.Lifecycle.command (some 4) 2 false 7 ∧
      events.items.map Publication.project = V2.Publication.creation (some (Pages.project view)) ∧
      let wait := ShutdownCheck.afterLaunches (next.sessions key).toList
        (fun _ => ShutdownCheck.Observation.waiting)
      wait 6999999999 [] = ok (⟨[], [7], false⟩, []) ∧
      wait 7000000000 [none] = ok (⟨[], [7], true⟩, [.spawnParks, .joinParks, .closeTerminals]) := by
  intro draw req path log key
  have format : v4 draw := by decide +kernel
  have pathBound : ∀ p ∈ server.config.log_dir, p.utf8ByteSize ≤ Std.Usize.max := by
    simp [server]
    change 4 ≤ Std.Usize.max
    scalar_tac
  have current : Pages.Valid {body with id := draw} :=
    ⟨valid.titleLen, valid.pathLen, valid.ring, valid.offset⟩
  obtain ⟨view, present, projection⟩ := Pages.session _ current false
  have same : view.id = draw := congrArg V2.Session.id projection
  let r : Resources := ⟨state, ⟨[],0⟩, 4#u64, fun _ => view, ⟨false,2#u64⟩, 7#u64⟩
  let started : Start := ⟨⟨draw, ["/bin/sh"], "/", []⟩, .interactive,
    .controllingPty ⟨"",⟨80,24⟩,.remove,.latest⟩, some path⟩
  have accepted : start (config server "/s") false draw (.run ["/bin/sh"] true) none []
      ⟨some path,true,none⟩ = .ok started := by
    have allowed : rejectCommand (limits server.config.limits) ["/bin/sh"] "/" [] = none := by
      decide +kernel
    simp [start, admit, prepare, config, Request.kind, Request.options, Request.arguments, commandKind,
      server, Kind.managed, Kind.terminal, Bind.bind, Except.bind] at allowed ⊢
    rw [allowed]
    rfl
  have effect := response {server with id := draw} "/s" req (fun _ => log) true none sizes
    pathBound (bounds draw format).2 r
  change published r _ (start (config server "/s") false draw (.run ["/bin/sh"] true) none []
    ⟨some path,true,none⟩) 31#u64 at effect
  rw [accepted] at effect
  obtain ⟨next, events, called, _, slot, lookup, creation⟩ :=
    effect (bounds draw format).1 (fun _ => same)
  have inserted : Life.slot (next.sessions key) = V2.Lifecycle.command (some 4) 2 false 7 :=
    congrArg Prod.snd (Option.some.inj slot).symm
  refine ⟨⟨draw⟩, view, next, events, format, issued draw,
    fun _ => ⟨_, terminal _, present, same⟩, called, same, lookup, inserted, creation, ?_⟩
  have check (n : Nat) (js : List ShutdownCheck.Join) :=
    ShutdownCheck.registeredWatch next key (some 4) 2 false 7 inserted (next.sessions key).toList
      [] [] (by simp) (fun _ => .waiting) n js (by simp [V2.Shutdown.Settled, V2.Shutdown.watchers]) rfl
  exact ⟨check _ _, check _ _⟩

theorem afterRestore (files : List identity.ParkFile) (handle : String → Std.U64)
    (small : ∀ f ∈ files, (stored f).toByteArray.size ≤ Std.U32.max)
    (draw : String) (format : v4 draw) :
    ∃ m l view next events receipt,
      let initial := registry m handle
      let r : Resources := ⟨initial, ⟨[],0⟩, 2#u64, fun _ => view, ⟨false,0#u64⟩, 0#u64⟩
      let key := toStr draw (bounds draw format).1
      load (fun _ => none) files = ok m ∧ identity.issue draw = ok l ∧
      observed l body r .create ∧
      publish r (createResponse {fresh with id := l.id} "/s" defaultCreate dirs true none) =
        ok (.Ok receipt, next, events) ∧
      view.id = draw ∧ receipt.session = draw ∧ Life.lookup next key (.ok 2) ∧
      (initial.sessions key = none ↔ draw ∉ files.map stored) ∧
      ∀ id (fits : id.toByteArray.size ≤ Std.U32.max),
        Life.slot (next.sessions (toStr id fits)) =
          if id = draw then V2.Lifecycle.standalone 2
          else if id ∈ files.map stored then V2.Lifecycle.standalone (handle id).val
          else V2.Lifecycle.vacant := by
  obtain ⟨m, loaded, read⟩ := recovered files handle small
  obtain ⟨view, _, _⟩ := Pages.session body valid false
  let r : Resources := ⟨registry m handle, ⟨[],0⟩, 2#u64, fun _ => view, ⟨false,0#u64⟩, 0#u64⟩
  obtain ⟨l, issue, idEq, called⟩ := create draw format r body valid fresh "/s" defaultCreate dirs
    true none sizes (Nat.zero_le _)
  let started : Start := ⟨⟨draw, ["/bin/sh"], "/", []⟩, .create,
    .controllingPty ⟨"",⟨80,24⟩,.remove,.latest⟩, none⟩
  have accepted : start (config fresh "/s") false draw (.create none {}) none [] ⟨none,true,none⟩ =
      .ok started := by
    have allowed : rejectCommand (limits fresh.config.limits) ["/bin/sh"] "/" [] = none := by
      decide +kernel
    simp [start, admit, prepare, config, Request.kind, Request.options, Request.arguments, fresh,
      server, alloc.vec.Vec.val, Kind.managed, Kind.terminal, Bind.bind, Except.bind] at allowed ⊢
    rw [allowed]
    rfl
  change effect _ _ _ _ (start (config fresh "/s") false draw (.create none {}) none [] ⟨none,true,none⟩) at called
  rw [accepted] at called
  obtain ⟨snapshot,next,events,receipt,fit,obs,published,session,_,other,inserted,lookup⟩ := called
  have idView : snapshot.id = l.id := (obs rfl).choose_spec.2.2
  refine ⟨m,l,snapshot,next,events,receipt,loaded,issue,obs,published,idView.trans idEq,
    session.trans idEq, ?_, ?_, ?_⟩
  · rw [← (RustString.toStr_inj (hx := fit) (hy := (bounds draw format).1)).mpr idEq]
    exact lookup
  · simp [read]
  · intro id fits
    split
    · next eq =>
      subst id
      rw [← (RustString.toStr_inj (hx := fit) (hy := fits)).mpr idEq]
      exact inserted
    · next ne =>
      rw [other _ (fun eq => ne ((RustString.toStr_inj.mp eq).trans idEq))]
      simp only [r, read]
      split <;> rfl

end Example
end IdentityProof
