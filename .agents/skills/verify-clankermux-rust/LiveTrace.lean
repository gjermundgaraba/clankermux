import Continuation
import TraceCheck
import OpeningExample

open Aeneas Aeneas.Std Result
open V2.Instances V2.Channels V2.Opening
open OpenProof OpenProof.Example

namespace InstanceProof.Example

def screen (s : entry.stream.Stream) : entry.pages.Live := ⟨none, ⟨90#u16, 24#u16, "", "/"⟩, s⟩

def live (s : entry.stream.Stream) : entry.pages.Session :=
  { Pages.Example.parked "a" with body := .Live (screen s) }

private theorem valid {s} (history : Reachable 2#usize 2#usize bytes [size] s) :
    Pages.Valid (live s) := by
  have coords := Pages.history (l := screen s) history
  constructor
  · change 0 ≤ Std.U32.max; exact Nat.zero_le _
  · change 1 ≤ Std.U32.max; scalar_tac
  · intro l hl
    cases entry.pages.Body.Live.inj hl
    change s.ring.items.length ≤ _
    simp [(historyBytes history).2.2, bytes]
    scalar_tac
  · change (Pages.coords (.Live (screen s))).offset ≤ _
    rw [coords]
    change 2 ≤ Std.U64.max
    scalar_tac

theorem liveTrace :
    ∃ (site : Site) (s : entry.stream.Stream) (task : entry.activation.Task)
        (packet : entry.opening.Task) (fs : List entry.Trace) (conn : gate.Connection)
        (first : gate.Connection) (inserted : gate.opened.Handle)
        (q : entry.proto.message.Open) (u : entry.pages.Session) (seen : List Observation),
      let pos : entry.proto.message.StreamCursor := ⟨1#u64,0#u64⟩
      let p : entry.proto.message.Open := ⟨"a", false, none, none, some ⟨site.inc, 1#u64, 0#u64⟩⟩
      let a : V2.Opening.Admission := ⟨"a", false, some ⟨1,0⟩, .none⟩
      Handshake site.conn ∧ site.ch = 7#u32 ∧ site.id = 1#u64 ∧
      Reachable 2#usize 2#usize bytes [size] s ∧
      site.found.map Target.actual = some (live s) ∧
      (Slots.pre site false (.Ok p)).ticket 0 = some 0 ∧
      gate.registry_ids.allocate site.id = ok site.id ∧
      (Slots.erase site.conn site.ch).collect = ok first ∧
      site.conn.open_access site.ch (gated p) = ok (.Ok (gated q)) ∧
      entry.opening.offer ⟨site.inc⟩ q (live s) = ok (.Ok (some pos)) ∧
      entry.opening.register (live s) 1#u64 q site.peer "now" 29#u64 false = ok ((1#u64, 29#u64, false), u) ∧
      gate.opened.create ⟨u.id⟩ 1#u64 (gated q) 29#u64 false false = ok inserted ∧
      inserted.close = 29#u64 ∧ inserted.id = task.id ∧
      gate.opened.finish site.ch (.Ok inserted) = ok (.Insert site.ch inserted) ∧
      first.store_handle site.ch (channelHandle inserted) = ok conn ∧
      Rendezvous.slot conn site.ch = some (i.publicId,a.handle) ∧
      entry.activation.begin site.registry 1#u64 7#u32 (some pos) = ok (task, some pos) ∧
      (entry.opening.Task.mk task.channel task.cursor none).start u (some pos) = ok (true, packet) ∧
      packet.cursor = pos ∧ packet.channel = 7#u32 ∧
      (∃ info, packet.packet = some (.Attached, 7#u32,
        ⟨1#u64, 0#u64, 90#u16, 24#u16, info, none⟩)) ∧
      Finality.Replay 2#usize 2#usize s bytes [size] ⟨packet.cursor, task.max_frame, packet.channel⟩ [fs] ∧
      Consumes 7#u32 1048576 1 [66#u8] [size,last] fs ∧
      markerTags 7#u32 fs = [some .resized, some .exited] ∧
      replaySafe i task.max_frame packet 2#usize 2#usize s bytes [size] ∧
      Interleave i fs seen ∧
      scan i (0, V2.initial) (V2.Instances.install i :: seen) = some (0, .exited) ∧
      Included fs := by
  obtain ⟨s, fs, _, history, replay, _, consumed, _, tags, _, order, done, _⟩ := existsTrace
  have legal := valid history
  obtain ⟨c, hello, empty, access, bounds⟩ := OpenProof.Example.start
  let site := location ⟨live s, legal⟩ c access
  let p : entry.proto.message.Open := ⟨"a", false, none, none, some ⟨site.inc, 1#u64, 0#u64⟩⟩
  let a : V2.Opening.Admission := ⟨"a", false, some ⟨1,0⟩, .none⟩
  have passed : process site.ctx (Slots.state site) false (some (input p)) (site.found.map Target.view) = .ok a := by
    have cap := congrArg V2.Limits.attachments bounds
    change c.registry.config.limits.attachments.val = 16 at cap
    have free : previous site = none := by simp [previous, site, location, empty]
    rw [Slots.state, free]
    simp only [Site.ctx, site, location, Site.limit, access, cap]
    have yes : candidate site.inc (Pages.coords (.Live (screen s))).marker (input p).resume = .ok (some ⟨1, 0⟩) := by
      simp [candidate, input, p]
    change (candidate site.inc (Pages.coords (.Live (screen s))).marker (input p).resume >>=
      fun offered => Except.ok (V2.Opening.Admission.mk "a" false offered .none)) = _
    rw [yes]
    rfl
  have keys := keyed site (s := live s) rfl
  obtain ⟨_, first, target, q, u, inserted, conn, proposed, task, _, collect, allocated, _, found,
      started, added, make, finish, sender, id, _, write, _, slot⟩ :=
    Slots.install (site := site) i.epoch (p := p) keys rfl passed (.start RegistryIds.initialized) "now" 29#u64
      (by intro t same; cases Option.some.inj same; change 0 < Std.Usize.max; scalar_tac)
      (by change 3 ≤ Std.U32.max; scalar_tac) (by change 1 ≤ Std.U32.max; scalar_tac) (.Ok ()) false false
  have offered := started.resume
  let pos : entry.proto.message.StreamCursor := ⟨1#u64,0#u64⟩
  have exactPos : proposed = some pos := by
    cases proposed with
    | none => contradiction
    | some q =>
      obtain ⟨offset, marker⟩ := q
      change some (V2.Cursor.mk 1 0) = some ⟨offset.val, marker.val⟩ at offered
      obtain ⟨o, m⟩ := V2.Cursor.mk.inj (Option.some.inj offered)
      have f : 1#u64 = offset := UScalar.eq_of_val_eq o
      have g : 0#u64 = marker := UScalar.eq_of_val_eq m
      subst offset marker
      rfl
  subst proposed
  cases Option.some.inj found
  obtain ⟨body, _, key, current⟩ := OpenProof.registered legal added
  obtain ⟨point, info, packet, equal, _, _, view, description, atPoint, onChannel, sent, safe⟩ :=
    continueLive started i.epoch (old := screen s) rfl history u key current (l := screen s) body .refl
  cases Option.some.inj equal
  have full := negotiated c bounds (frame := task.max_frame) started.frame
  have cols : info.cols = 90#u16 := by
    apply UScalar.eq_of_val_eq
    have width := congrArg V2.Session.cols view
    change info.cols.val = (Pages.full u).cols at width
    rw [width, Pages.full, body]
    rfl
  have rows : info.rows = 24#u16 := by
    apply UScalar.eq_of_val_eq
    have height := congrArg V2.Session.rows view
    change info.rows.val = (Pages.full u).rows at height
    rw [height, Pages.full, body]
    rfl
  rw [cols, rows, started.channel] at sent
  have sameChannel : packet.channel = 7#u32 := onChannel.trans started.channel
  refine ⟨site, s, task, _, fs, conn, first, inserted, q, u, _, hello, rfl, rfl, history, rfl, started.ticket,
    allocated, collect, started.allowed, started.offered, added, make, sender, id.trans started.viewer.symm,
    finish, write, slot, started.begin, description, atPoint, sameChannel, ⟨info, sent⟩,
    ?_, consumed, tags, safe, order, done, included history replay consumed⟩
  rw [atPoint, sameChannel, full]
  exact replay

end InstanceProof.Example
