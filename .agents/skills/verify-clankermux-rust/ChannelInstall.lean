import ChannelFinish
import ChannelRoute
import Inbound

open Aeneas Aeneas.Std Result gate
open V2.Opening OpenProof

namespace Slots

theorem reserved (site : Site) (sent : core.result.Result Unit Unit) (done stop : Bool)
    (inbox : OpenProof.Decoded) {n} (claimed : RegistryIds.After n site.id) :
    let x := pre site stop inbox
    ∃ r next, before site sent done next r ∧
      ((r.joined → done) →
        match x.ticket n with
        | none =>
          if r.proceed then Entered site stop inbox x.reply false else
            r.ended = some .ChannelInUse ∧ x.reply = .error .channelInUse
        | some k =>
          (erase site.conn site.ch).collect = ok next ∧
          Entered site stop inbox x.reply true ∧
          gate.registry_ids.allocate site.id = ok site.id ∧ site.id.val = Registry.reservation k ∧
          RegistryIds.After (k+1) (site.id.wrapping_add 1#u64)) := by
  intro x
  obtain ⟨p, r, read, run, detail⟩ := reservation site (previous site) sent stop inbox claimed
  obtain ⟨next, trace⟩ := beforeCall (site := site) read run done
  refine ⟨r, next, trace, fun completed => ?_⟩
  rw [show (⟨site.ctx, slot ((previous site).map Admission.handle), stop, request inbox,
    site.found.map Target.view⟩ : Attempt) = x from rfl] at detail
  generalize h : x.ticket n = key at detail ⊢
  cases key with
  | none => exact detail
  | some k => exact ⟨(ready trace detail.1 completed).1, detail.2⟩

private theorem joinedPrior {site : Site} {p : entry.proto.message.Open} {a}
    (passed : process site.ctx (state site) false (some (input p)) (site.found.map Target.view) = .ok a)
    {sent done next r} (trace : before site sent done next r)
    {h : Handle} (found : previous site = some h) :
    r.joined ∧ (h.ended = true ∨ h.task = true) := by
  obtain ⟨rest, prior, _, read, reserved, _⟩ := trace
  obtain ⟨old, prev, run⟩ := channel (previous site) site.ch sent
  cases ok_injective (prev.symm.trans read)
  cases flag : slot ((previous site).map _root_.Admission.handle) with
  | free => simp [found, slot, ite_eq_iff] at flag
  | occupied =>
    change state site = .occupied at flag
    rw [flag] at passed
    cases passed
  | join =>
    rw [flag] at run
    cases ok_injective (run.symm.trans reserved)
    simp [found, slot, _root_.Admission.handle] at flag
    exact ⟨rfl, by cases b : h.task with | false => exact .inl (flag b) | true => exact .inr rfl⟩

structure Started (site : Site) (n : Nat) (p : entry.proto.message.Open)
    (a : V2.Opening.Admission) (t : Target) (effective : entry.proto.message.Open)
    (proposal : Option entry.proto.message.StreamCursor) (task : entry.activation.Task) : Prop where
  claimed : RegistryIds.After n site.id
  ticket : (pre site false (.Ok p)).ticket n = some n
  key : t.actual.id = p.session
  allowed : site.conn.open_access site.ch (gated p) = ok (.Ok (gated effective))
  offered : entry.opening.offer ⟨site.inc⟩ effective t.actual = ok (.Ok proposal)
  begin : entry.activation.begin site.registry site.id site.ch proposal = ok (task, proposal)
  resume : a.resume = proposal.map cursor
  viewer : task.id = site.id
  channel : task.channel = site.ch
  frame : task.max_frame.val = V2.cap site.conn.registry.config.limits.max_frame.val Std.Usize.max

theorem install (e : V2.Channels.Epoch) {site : Site} {r : entry.pages.Registry} (keys : Keyed r)
    {p : entry.proto.message.Open} (same : SameTarget site r p.session) {a}
    (passed : process site.ctx (state site) false (some (input p)) (site.found.map Target.view) = .ok a)
    {n} (claimed : RegistryIds.After n site.id) (clock : String) (sender : Std.U64)
    (space : ∀ t ∈ site.found, t.actual.attached.val.length < Std.Usize.max)
    (text : site.peer.name.utf8ByteSize ≤ Std.U32.max)
    (version : site.peer.version.utf8ByteSize ≤ Std.U32.max)
    (sent : core.result.Result Unit Unit) (ended completed : Bool) :
    let i : V2.Channels.Instance := ⟨e, site.ch.bv, n⟩
    let signal := {a.handle with finished := completed, ending := ended}
    ∃ attempt first t effective u h next proposal task,
      before site sent true first attempt ∧
      (erase site.conn site.ch).collect = ok first ∧
      registry_ids.allocate site.id = ok site.id ∧
      RegistryIds.After (n+1) (site.id.wrapping_add 1#u64) ∧
      site.found = some t ∧ Started site n p a t effective proposal task ∧
      entry.opening.register t.actual site.id effective site.peer clock sender false =
        ok ((site.id, sender, false), u) ∧
      opened.create ⟨u.id⟩ site.id (gated effective) sender ended completed = ok h ∧
      opened.finish site.ch (.Ok h) = ok (.Insert site.ch h) ∧
      h.close = sender ∧ h.id = site.id ∧
      (∀ old, previous site = some old →
        attempt.joined ∧ (old.ended = true ∨ old.task = true) ∧
        ∀ k, RegistryIds.After k old.id → k < n → n < k + Registry.period → old.id ≠ h.id) ∧
      first.store_handle site.ch (channelHandle h) = ok next ∧
      view next = V2.Channels.finishStep (view first) site.ch.bv (some (i.publicId, signal)) ∧
      Rendezvous.slot next site.ch = some (i.publicId, signal) := by
  intro i signal
  obtain ⟨attempt, first, trace, committed⟩ := reserved site sent true false (.Ok p) claimed
  have done := committed (fun _ => rfl)
  have ticket := Attempt.reserved (x := pre site false (.Ok p)) passed n
  rw [ticket] at done
  obtain ⟨collect, _, issuedId, _, later⟩ := done
  obtain ⟨_, t, effective, proposal, u, _, _, found, key, allowed, _, offered, _, reg, _, _,
    task, scheduled, channel, frame, resume, all⟩ :=
    joined keys same passed claimed clock sender space text version
  obtain ⟨h, made, finish, id, close, observed⟩ := all ended completed
  obtain ⟨next, _, write, rows, here, _⟩ := issued claimed first e site.ch h id
  rw [observed] at rows here
  obtain ⟨_, called, _⟩ := ActivationProof.initial site.registry site.id site.ch proposal
  have viewer : task.id = site.id :=
    congrArg (fun x => x.1.id) (ok_injective (scheduled.symm.trans called))
  exact ⟨_, _, _, _, _, _, _, _, _, trace, collect, issuedId, later, found,
    ⟨claimed, ticket, key, allowed, offered, scheduled, resume, viewer, channel, frame⟩, reg,
    made, finish, close, id,
    fun old found => ⟨(joinedPrior passed trace found).1, (joinedPrior passed trace found).2,
      fun _ oldId lt near => by rw [id]; exact RegistryIds.noReuse oldId claimed lt near⟩,
    write, rows, here⟩

end Slots
