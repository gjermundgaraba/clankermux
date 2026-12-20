import Inbound
import PagesExample

open Aeneas Aeneas.Std Result entry proto.message V2.Opening
namespace OpenProof.Example

def peer : gate.proto.message.Hello := { Rendezvous.Example.peer with engine := some "vt" }

def decoded : Open := ⟨"a", false, none, none, none⟩

def payload : Slice Std.U8 :=
  .from ("{\"session\":\"a\"}".toByteArray.data.toList.map (fun b => ⟨b.toBitVec⟩)) (by
    change 15 ≤ Std.Usize.max
    scalar_tac)

def frame : gate.proto.frame.Header := ⟨.Open, 7#u32, 15#u32⟩

def target : Target :=
  ⟨Pages.Example.parked "a", Pages.Example.ready.1 _ (by
    change Pages.Example.parked "a" ∈ [Pages.Example.parked "a", Pages.Example.parked "c"]
    simp)⟩

def registry (site : Site) (s : pages.Session) : pages.Registry :=
  { Pages.Example.standard with
    config := ⟨site.registry.config.limits⟩
    state := ⟨.from [("a", .Standalone s)] (by simp; scalar_tac)⟩ }

private theorem sent (c : gate.Connection) (seen : c.hello = some peer)
    (bounds : Rendezvous.limits c.registry.config.limits = V2.Limits.defaults) :
    c.route frame payload = ok (.Ok (.Open 7#u32 payload)) := by
  obtain ⟨out, call, exactBody, permitted⟩ := Rendezvous.receive c frame payload rfl
  have control := congrArg V2.Limits.controlBody bounds
  change c.registry.config.limits.control_body.val = _ at control
  simp only [Rendezvous.stage, seen, control] at permitted
  change Rendezvous.dispatch out = .attach .open (7#u32).bv at permitted
  rcases out with action | err
  · cases action <;> simp [Rendezvous.dispatch] at permitted
    rename_i channel body
    have matchChannel : channel = 7#u32 := UScalar.eq_of_val_eq (congrArg BitVec.toNat permitted)
    change body = payload at exactBody
    subst channel body
    exact call
  · contradiction

def admitted : V2.Opening.Admission := ⟨"a", false, none, .none⟩

def registeredInfo := register 1 ⟨"cli", "2"⟩ false "now"

def Handshake (conn : gate.Connection) : Prop := ∃ l c w,
    _root_.proto.limits.Limits.Insts.CoreDefaultDefault.default = ok l ∧
    gate.Connection.start .Control ⟨⟨"2", Rendezvous.fromWire l⟩, "a"⟩ = ok c ∧
    gate.Connection.impl.hello c (Rendezvous.rawInput (some (V2.Payload.helloObject (Rendezvous.hello peer))))
      (.Ok peer) (toStr "vt") = ok (.Ok (.Welcome, 0#u32, w), conn)

private theorem limits (c : gate.Connection) (access : c.access = .Control) :
    _root_.Admission.small (_root_.Admission.authority c.access).scope ∧
      "vt".toByteArray.size ≤ Std.U32.max := by
  exact ⟨by simp [access, _root_.Admission.authority, V2.Authority.scope, _root_.Admission.small],
    by change 2 ≤ Std.U32.max; scalar_tac⟩

theorem start :
    ∃ c : gate.Connection, Handshake {c with hello := some peer} ∧
      c.channels.entries = [] ∧ c.access = .Control ∧
      Rendezvous.limits c.registry.config.limits = V2.Limits.defaults := by
  obtain ⟨l, c, defaults, start, _, _, empty, access, bounds, _⟩ :=
    Rendezvous.startDefaults .Control "2" "a"
  obtain ⟨scope, vt⟩ := limits c access
  obtain ⟨w, welcome, _⟩ := (Rendezvous.welcome c peer rfl "vt" vt scope).2
  exact ⟨c, ⟨l, c, w, defaults, start, welcome⟩, empty, access, bounds⟩

def location (target : Target) (c : gate.Connection) (access : c.access = .Control) : Site :=
  let ⟨scope, vt⟩ := limits c access
  ⟨{ c with hello := some peer }, scope, peer, rfl, "vt", vt,
    by intro e h; cases Option.some.inj h; exact vt, 1#u64, 7#u32, some target⟩

theorem keyed (site : Site) {s : pages.Session} (key : s.id = "a") :
    Keyed (registry site s) := by
  intro pair h s live
  simp [registry, Pages.Example.standard] at h
  subst pair
  cases Option.some.inj live
  exact key

theorem negotiated (c : gate.Connection)
    (bounds : Rendezvous.limits c.registry.config.limits = V2.Limits.defaults) {frame : Std.Usize}
    (width : frame.val = V2.cap c.registry.config.limits.max_frame.val Std.Usize.max) :
    frame = 1048576#usize := by
  have mx := congrArg V2.Limits.maxFrame bounds
  change c.registry.config.limits.max_frame.val = 1048576 at mx
  apply UScalar.eq_of_val_eq
  rw [width, mx]
  change V2.cap 1048576 Std.Usize.max = 1048576
  simp [V2.cap]; scalar_tac

structure First (t : Target) (site : Site) (u : pages.Session) (task : activation.Task) : Prop where
  handshake : Handshake site.conn
  route : site.conn.route frame payload = ok (.Ok (.Open 7#u32 payload))
  channel : site.ch = 7#u32
  viewer : site.id = 1#u64
  found : site.found = some t
  free : previous site = none
  passed : process site.ctx (slot ((previous site).map _root_.Admission.handle)) false
    (request (.Ok decoded)) (site.found.map Target.view) = .ok admitted
  entered : Entered site false (.Ok decoded) (.ok admitted) true
  reserve : gate.registry_ids.allocate site.id = ok 1#u64
  access : site.conn.open_access 7#u32 (gated decoded) = ok (.Ok (gated decoded))
  lookup : (registry site t.actual).get "a" = ok (.Ok t.actual)
  capacity : opening.capacity t.count site.limit 1#u64 none = ok (.Ok (), some 1#u64)
  offer : opening.offer ⟨site.inc⟩ decoded t.actual = ok (.Ok none)
  registered : opening.register t.actual 1#u64 decoded site.peer "now" 29#u64 false =
    ok ((1#u64,29#u64,false), u)
  attached : (Pages.full u).attachments = [registeredInfo]
  event : ∃ next,
    journal.publication.opened (eventView u (alloc.vec.Vec.new _)) 1#u64 ⟨false⟩ = ok next ∧
    next.events.val.map Publication.project = [.attachmentOpened "a" 1 registeredInfo.client false]
  begin : activation.begin site.registry 1#u64 7#u32 none = ok (task, none)
  frame : task.max_frame = 1048576#usize
  handle : ∃ h,
    gate.opened.create ⟨u.id⟩ 1#u64 (gated decoded) 29#u64 false false = ok h ∧
    gate.opened.finish 7#u32 (.Ok h) = ok (.Insert 7#u32 h) ∧
    h.id = 1#u64 ∧ h.close = 29#u64 ∧
    _root_.Admission.handle (channelHandle h) = admitted.handle

theorem firstOpen (target : Target) (key : target.actual.id = "a")
    (alone : target.actual.attached.val = []) (stopped : target.running = false) :
    ∃ site u task, First target site u task := by
  let p := decoded
  let a := admitted
  obtain ⟨c, hello, empty, access, bounds⟩ := start
  let site := location target c access
  have route := sent site.conn rfl bounds
  have free : previous site = none := by simp [previous, site, location, empty]
  have passed : process site.ctx (slot ((previous site).map _root_.Admission.handle)) false
      (request (.Ok p)) (site.found.map Target.view) = .ok a := by
    have cap := congrArg V2.Limits.attachments bounds
    change c.registry.config.limits.attachments.val = 16 at cap
    rw [free]
    simp only [Site.ctx, site, location, Site.limit, access, cap, Option.map_some, Target.view, alone, stopped]
    rfl
  obtain ⟨_, _, _, _, _, _, _, _, u, v, prior, reserve, entered⟩ :=
    routed site frame payload payload rfl route (fun _ => .Ok p) (.Ok ()) false
  rw [free] at prior entered
  have taken : u = none := ok_injective prior.symm
  subst u
  have ready : v = {attempt with proceed := true} := ok_injective reserve.symm
  subst v
  have issued : Entered site false (.Ok p) (.ok a) true := by
    simp only [↓reduceIte, Attempt.reply] at entered
    rw [free] at passed
    rw [passed] at entered
    have used : (preflight site.ctx (slot ((none : Option gate.Handle).map _root_.Admission.handle))
        false (request (.Ok p)) (site.found.map Target.view)).toOption.isSome = true := by
      simp only [Site.ctx, site, location, access]; rfl
    exact used ▸ entered
  have keys := keyed site key
  have first : RegistryIds.After 0 site.id := .start RegistryIds.initialized
  obtain ⟨s, t, q, proposal, row, get, _, found, _, permit, room, offer, _, registered, added, opened,
      task, begin, _, width, resume, handle⟩ :=
    joined (site := site) (p := p) keys rfl passed first "now" 29#u64
      (by intro t same; cases Option.some.inj same; rw [alone]; simp; scalar_tac)
      (by change 3 ≤ Std.U32.max; scalar_tac) (by change 1 ≤ Std.U32.max; scalar_tac)
  cases Option.some.inj found
  have same : s = target.actual := by
    have hit := (Pages.get (registry site target.actual) "a").1
    exact core.result.Result.Ok.inj (ok_injective (get.symm.trans hit))
  subst s
  have none : proposal = none := by cases proposal; rfl; contradiction
  subst proposal
  have authorized : site.conn.open_access 7#u32 (gated decoded) = ok (.Ok (gated decoded)) := by
    simp [gate.Connection.open_access, gate.Access.session, site, location, access]
  have exactRequest : q = decoded := by
    have eq := core.result.Result.Ok.inj (ok_injective (permit.symm.trans authorized))
    cases q
    simp [gated, decoded] at eq
    simp [decoded, eq]
  subst q
  have limit := negotiated c bounds (frame := task.max_frame) width
  obtain ⟨next, emit, emitted⟩ := opened (alloc.vec.Vec.new _) (by simp; scalar_tac)
  obtain ⟨h, make, insert, id, sender, seen⟩ := handle false false
  have clear : (Pages.full target.actual).attachments = [] := by simp [Pages.full, alone]
  rw [clear, List.nil_append] at added
  exact ⟨site, row, task, hello, route, rfl, rfl, rfl, free, passed, issued,
    (RegistryIds.step first).1, authorized, get, room, offer, registered, added, ⟨next, emit, emitted⟩,
    begin, limit, ⟨h, make, insert, id, sender, seen⟩⟩

theorem success : ∃ site u task, First target site u task :=
  firstOpen target rfl rfl rfl

end OpenProof.Example
