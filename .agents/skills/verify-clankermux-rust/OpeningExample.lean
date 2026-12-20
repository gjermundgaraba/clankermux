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

def registry (c : gate.Connection) : pages.Registry :=
  let r := Pages.Example.standard
  { r with config := ⟨{r.config.limits with attachments := c.registry.config.limits.attachments}⟩ }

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

theorem success :
    let p := decoded
    let a : V2.Opening.Admission := ⟨"a", false, none, .none⟩
    let info := register 1 ⟨"cli", "2"⟩ false "now"
    ∃ l c w site,
      _root_.proto.limits.Limits.Insts.CoreDefaultDefault.default = ok l ∧
      gate.Connection.start .Control ⟨⟨"2", Rendezvous.fromWire l⟩, "a"⟩ = ok c ∧
      gate.Connection.impl.hello c (Rendezvous.rawInput (some (V2.Payload.helloObject (Rendezvous.hello peer))))
        (.Ok peer) (toStr "vt") = ok (.Ok (.Welcome, 0#u32, w), site.conn) ∧
      site.conn.route frame payload = ok (.Ok (.Open 7#u32 payload)) ∧
      site.ch = 7#u32 ∧ site.id = 1#u64 ∧ site.found = some target ∧ previous site = none ∧
      process site.ctx (slot ((previous site).map _root_.Admission.handle)) false
        (request (.Ok p)) (site.found.map Target.view) = .ok a ∧
      Entered site false (.Ok p) (.ok a) true ∧
      gate.registry_ids.allocate site.id = ok 1#u64 ∧
      ∃ q u next task h,
        (registry site.conn).get "a" = ok (.Ok target.actual) ∧
        opening.register target.actual 1#u64 q site.peer "now" 29#u64 false = ok ((1#u64,29#u64,false), u) ∧
        (Pages.full u).attachments = [info] ∧
        journal.publication.opened (eventView u (alloc.vec.Vec.new _)) 1#u64 ⟨q.read_only⟩ = ok next ∧
        next.events.val.map Publication.project = [.attachmentOpened "a" 1 info.client false] ∧
        activation.begin site.registry 1#u64 7#u32 none = ok (task, none) ∧
        gate.opened.create ⟨u.id⟩ 1#u64 (gated q) 29#u64 false false = ok h ∧
        gate.opened.finish 7#u32 (.Ok h) = ok (.Insert 7#u32 h) ∧
        h.id = 1#u64 ∧ h.close = 29#u64 := by
  intro p a info
  obtain ⟨l, c, defaults, start, _, _, empty, access, bounds, _⟩ :=
    Rendezvous.startDefaults .Control "2" "a"
  have scope : _root_.Admission.small (_root_.Admission.authority c.access).scope := by
    simp [access, _root_.Admission.authority, V2.Authority.scope, _root_.Admission.small]
  have vt : "vt".toByteArray.size ≤ Std.U32.max := by change 2 ≤ Std.U32.max; scalar_tac
  obtain ⟨w, welcome, _⟩ := (Rendezvous.welcome c peer rfl "vt" vt scope).2
  let site : Site := ⟨{ c with hello := some peer }, scope, peer, rfl, "vt", vt,
    by intro e h; cases Option.some.inj h; exact vt, 1#u64, 7#u32, some target⟩
  have route := sent site.conn rfl bounds
  have free : previous site = none := by simp [previous, site, empty]
  have passed : process site.ctx (slot ((previous site).map _root_.Admission.handle)) false
      (request (.Ok p)) (site.found.map Target.view) = .ok a := by
    have cap := congrArg V2.Limits.attachments bounds
    change c.registry.config.limits.attachments.val = 16 at cap
    rw [free]
    simp only [Site.ctx, site, Site.limit, access, cap]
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
      simp only [Site.ctx, site, access]; rfl
    exact used ▸ entered
  have keys : Keyed (registry site.conn) := by
    intro pair h s live
    simp [registry, Pages.Example.standard] at h
    subst pair
    cases Option.some.inj live
    rfl
  have first : RegistryIds.After 0 site.id := .start RegistryIds.initialized
  obtain ⟨s, t, q, proposal, row, get, _, found, _, _, _, _, _, registered, added, opened,
      task, begin, _, _, resume, handle⟩ :=
    joined (site := site) (p := p) keys rfl passed first "now" 29#u64
      (by intro t same; cases Option.some.inj same; change 0 < Std.Usize.max; scalar_tac)
      (by change 3 ≤ Std.U32.max; scalar_tac) (by change 1 ≤ Std.U32.max; scalar_tac)
  cases Option.some.inj found
  have same : s = target.actual := by
    have hit := (Pages.get (registry site.conn) "a").1
    exact core.result.Result.Ok.inj (ok_injective (get.symm.trans hit))
  subst s
  have none : proposal = none := by cases proposal; rfl; contradiction
  subst proposal
  obtain ⟨next, emit, emitted⟩ := opened (alloc.vec.Vec.new _) (by simp; scalar_tac)
  obtain ⟨h, make, insert, id, sender, _⟩ := handle false false
  exact ⟨l, c, w, site, defaults, start, welcome, route, rfl, rfl, rfl, free, passed, issued,
    (RegistryIds.step first).1, q, row, next, task, h, get, registered, added, emit, emitted, begin, make, insert, id, sender⟩

end OpenProof.Example
