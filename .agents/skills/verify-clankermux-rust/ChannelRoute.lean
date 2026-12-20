import ChannelReserve
import Process

open Aeneas Aeneas.Std Result gate
open V2.Opening OpenProof

namespace Slots

def state (site : Site) := slot ((previous site).map Admission.handle)

def pre (site : Site) (stop : Bool) (inbox : OpenProof.Decoded) : Attempt :=
  ⟨site.ctx, state site, stop, request inbox, site.found.map Target.view⟩

def before (site : Site) (sent : core.result.Result Unit Unit) (done : Bool)
    (next : Connection) (r : entry.opening.Attempt) : Prop :=
  let ch := site.ch
  let step := V2.Channels.beginStep (view site.conn) ch.bv (delivered sent) done
  ∃ rest p, site.conn.withdraw ch = ok (previous site, rest) ∧
    prior (previous site) sent = ok p ∧ attempt.reserve ch p = ok r ∧
    commit rest ch (previous site) r done next step.1 ∧ view next = step.2

theorem beforeCall {site : Site} {sent : core.result.Result Unit Unit}
    {p r} (read : prior (previous site) sent = ok p) (call : attempt.reserve site.ch p = ok r)
    (done : Bool) : ∃ next, before site sent done next r := by
  obtain ⟨h, rest, p', r', remove, prev, run, next, trace, seen⟩ := reserve site.conn site.ch sent done
  rw [withdraw] at remove
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective remove.symm)
  have eq := ok_injective (read.symm.trans prev)
  subst p'
  have req := ok_injective (call.symm.trans run)
  subst r'
  exact ⟨next, _, _, withdraw site.conn site.ch, read, call, trace, seen⟩

theorem route (site : Site) (hdr : gate.proto.frame.Header) (body raw : Slice Std.U8)
    (length : (Slice.len body).val = hdr.length.val)
    (seen : site.conn.route hdr body = ok (.Ok (.Open site.ch raw)))
    (decode : Slice Std.U8 → OpenProof.Decoded) (sent : core.result.Result Unit Unit) (stop done : Bool) :
    let x := pre site stop (decode raw)
    let issued := (preflight x.context x.state x.stopping x.request x.session).toOption.isSome
    raw = body ∧ site.conn.hello = some site.handshake ∧
    ∃ r next, before site sent done next r ∧
      ((r.joined → done) →
        if r.proceed then Entered site stop (decode raw) x.reply issued
        else r.ended = some .ChannelInUse ∧ x.reply = .error .channelInUse ∧ issued = false) := by
  obtain ⟨same, _, hello, _, _, _, _, _, p, r, read, call, decided⟩ :=
    routed site hdr body raw length seen decode sent stop
  obtain ⟨next, top⟩ := beforeCall (site := site) read call done
  subst raw
  exact ⟨rfl, hello, r, next, top, fun _ => decided⟩

theorem ready {site : Site} {sent done next r} (trace : before site sent done next r)
    (keep : r.proceed) (complete : r.joined → done) :
    let rest := erase site.conn site.ch
    rest.collect = ok next ∧ view next = V2.Channels.retain (view rest) := by
  obtain ⟨rest, _, removed, _, _, step, _⟩ := trace
  rw [withdraw] at removed
  have eq : rest = erase site.conn site.ch := (Prod.mk.inj (ok_injective removed)).2.symm
  subst rest
  suffices c : (erase site.conn site.ch).collect = ok next from
    ⟨c, (congrArg view (ok_injective (c.symm.trans (collect _)))).trans (retained _)⟩
  generalize (V2.Channels.beginStep _ _ _ _).1 = branch at step
  cases branch with
  | joining => exact False.elim (step.2.1 (complete step.1))
  | vacant => exact step.2.2
  | collision how => cases how <;> exact False.elim (step.1 keep)

end Slots
