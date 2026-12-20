import RefreshRemoval
import PagesExample

open Aeneas Aeneas.Std Result entry
open Pages.Example (standard parked)
open V2.Payload (sessionObject)
open V2.Pages (encoded)

namespace Refresh.Example

def config : pages.Config :=
  ⟨{standard.config.limits with page := 1#u64, events := 32#u64}⟩

def two : pages.Registry :=
  {standard with
    config
    state := ⟨.from [("a", .Standalone (parked "a")), ("c", .Standalone (parked "c"))]
      (by simp; scalar_tac)⟩}

def one : pages.Registry :=
  {standard with
    config
    state := ⟨.from [("c", .Standalone (parked "c"))] (by simp; scalar_tac)⟩}

def registry : journal.Registry := ⟨⟨config.limits⟩, "live"⟩
def writer : journal.Writer := ⟨7#u64, ⟨[], 0⟩, ⟨[()], 0⟩⟩
def empty : Journal.Subscribers := .from [] (by simp)
def a := Pages.listed (parked "a")
def c := Pages.listed (parked "c")

private theorem roomA : "a".toByteArray.size ≤ Std.U32.max := by
  rw [String.size_toByteArray]
  change 1 ≤ Std.U32.max; scalar_tac

private theorem roomC : "c".toByteArray.size ≤ Std.U32.max := by
  rw [String.size_toByteArray]
  change 1 ≤ Std.U32.max; scalar_tac

def live : lifecycle.State :=
  ⟨fun k => if k = toStr "a" roomA then some (.Standalone 10#u64)
    else if k = toStr "c" roomC then some (.Standalone 30#u64) else none⟩

private theorem ready :
    Pages.Ready (encoded sessionObject) two none ∧
    Pages.Ready (encoded sessionObject) one (some "a") ∧
    Pages.model (encoded sessionObject) two none = ⟨[a], some "a"⟩ ∧
    Pages.model (encoded sessionObject) one (some "a") = ⟨[c], none⟩ := by
  have bytes : encoded sessionObject a = 201 ∧ encoded sessionObject c = 201 := by
    simp [a, c, encoded, Pages.listed, Pages.full, parked, V2.Session.view, sessionObject,
      V2.Payload.optionalField, V2.Payload.sizeObject, alloc.vec.Vec.from_val, alloc.vec.Vec.new,
      V2.Json.bytes, V2.Json.compact]
    decide +kernel
  have count : min config.limits.page.val Std.Usize.max = 1 := by
    change min 1 Std.Usize.max = 1; scalar_tac
  have same (s : proto.message.Session) :
      (standard.codec s).length = encoded sessionObject (Pages.project s) := by
    simp [standard, encoded, V2.Json.bytes]
  refine ⟨⟨Pages.Example.ready.valid, same, ?_⟩, ⟨?_, same, ?_⟩, ?_, ?_⟩
  · change encoded sessionObject a + 1 + (encoded sessionObject c + 1 + 0) ≤ Std.Usize.max
    rw [bytes.1, bytes.2]; scalar_tac
  · intro s hs
    apply Pages.Example.ready.valid
    exact List.mem_cons_of_mem _ hs
  · change encoded sessionObject c + 1 + 0 ≤ Std.Usize.max
    rw [bytes.2]; scalar_tac
  · rw [Pages.model, show two.config = config from rfl, count]; rfl
  · rw [Pages.model, show one.config = config from rfl, count]; rfl

private theorem removed :
    ∃ next, lifecycle.remove_now live "a" [] =
        ok (next, [.Mark 10#u64 true, .Close 10#u64 .Removed, .Wake 10#u64,
          .Erase "a", .SessionRemoved "a"]) ∧
      Publication.visible (Publication.slots next) "a" = false ∧ ViewOf one.state next := by
  obtain ⟨next, run, gone⟩ := Publication.removeNow live "a" roomA []
  have first : Publication.terminal (Publication.slots live "a") = some 10#u64 := by
    simp [Publication.slots, -String.size_toByteArray, roomA, live, Publication.terminal]
  rw [first] at run
  obtain ⟨other, out, call, preserved, _⟩ := Life.removeNow live "a" roomA
  rw [run] at call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective call)
  have distinct : toStr "c" roomC ≠ toStr "a" roomA := by decide +kernel
  have visible : Publication.visible (Publication.slots next) "c" = true := by
    simp [Publication.slots, Publication.visible, -String.size_toByteArray, roomC, preserved _ distinct, live,
      Publication.terminal, distinct]
  refine ⟨_, run, gone, ⟨?_, ?_⟩, ?_⟩
  · exact List.pairwise_singleton _ _
  · intro row mem session eq
    change row ∈ [("c", V2.Pages.Entry.standalone (Pages.full (parked "c")))] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := Option.some.inj eq
    rfl
  · intro row mem
    obtain rfl := List.mem_singleton.mp mem
    exact visible.symm

open V2.Refresh

def firstReply : Subscription := ⟨"live", 0, some [a], some "a", false⟩
def lastReply (cut : Nat) : Listed := ⟨some "a", [c], none, cut⟩

theorem late (encode : Publication.Encoder)
    (room : (encode .Event 0#u32 ⟨1#u64, .SessionRemoved "a"⟩).val.length ≤ 1048576) :
    let event := proto.message.Event.SessionRemoved "a"
    let bytes := encode .Event 0#u32 ⟨1#u64, event⟩
    let sent := Publication.sent bytes
    ∃ s p o l last ws item retired q t next,
      journal.init = ok s ∧
      two.page_of two.state none = ok p ∧ Pages.page p = ⟨[a], some "a"⟩ ∧
      journal.request registry writer 8#i64 ⟨none, none⟩ false s p empty = ok (last, true, ws) ∧
      last.trace.items = [.Reply 8#i64 ⟨some p.sessions, p.next, o, l, none⟩] ∧
      read registry.incarnation ⟨some p.sessions, p.next, o, l, none⟩ = firstReply ∧
      ws.val = [last] ∧ item ∈ p.sessions.val ∧ Pages.project item = a ∧
      lifecycle.remove_now live "a" [] = ok (retired, [.Mark 10#u64 true, .Close 10#u64 .Removed,
        .Wake 10#u64, .Erase "a", .SessionRemoved "a"]) ∧
      pages.dispatch one Pages.Example.writer 9#i64 (.List ⟨some "a"⟩) =
        ok (.Ok (), Pages.trace Pages.Example.writer [.Page 9#i64 q]) ∧
      Pages.page q = ⟨[c], none⟩ ∧
      Publication.publish registry (Publication.slots retired) encode s ws (.SessionChanged item) =
        ok (none, s, ws) ∧
      Publication.publish registry (Publication.slots retired) encode s ws event =
        ok (some ⟨⟨1#u64, event⟩, [sent last]⟩, t, next) ∧
      (sent last).id = 7#u64 ∧ (sent last).trace.items = last.trace.items ++ [.Send bytes] ∧
      Watching registry 0 [bytes] t next (sent last)
        [.subscribe firstReply, .list (lastReply 0), .event ⟨1, .remove "a"⟩] ∧
      Watching registry 0 [bytes] t next (sent last)
        [.subscribe firstReply, .event ⟨1, .remove "a"⟩, .list (lastReply 1)] := by
  intro event bytes sent
  obtain ⟨before, after, firstPage, lastPage⟩ := ready
  obtain ⟨s, init, valid⟩ := Journal.initial registry.config.limits
  have bound : ([] : List Journal.Frame).length < Std.U64.max := by simp; scalar_tac
  have size : empty.val.length < Std.Usize.max := by change 0 < Std.Usize.max; scalar_tac
  obtain ⟨p, o, l, last, ws, page, model, request, offered, key, rest, installed, reply, watch⟩ :=
    beginPage before (r := registry) rfl valid bound writer 8#i64 size
  rw [firstPage] at model watch reply
  have member : a ∈ p.sessions.val.map Pages.project := by
    have items := congrArg V2.Pages.Page.sessions model
    change a ∈ (Pages.page p).sessions
    exact items.symm ▸ List.mem_singleton_self a
  obtain ⟨item, member, view⟩ := List.mem_map.mp member
  have id : item.id = "a" := congrArg V2.Session.id view
  obtain ⟨retired, withdraw, gone, current⟩ := removed
  have active : Publication.accepts last := by unfold Publication.accepts; rw [rest]; rfl
  have cap : 2 * registry.config.limits.max_frame.val ≤ Std.U64.max := by
    change 2 * 1048576 ≤ Std.U64.max; scalar_tac
  have count : registry.config.limits.events.val < Std.Usize.max := by
    change 32 < Std.Usize.max; scalar_tac
  have fit (n : Std.U64) (h : n.val = 0 + 1) :
      2 * registry.config.limits.max_frame.val +
        (encode .Event 0#u32 ⟨n, .SessionRemoved item.id⟩).val.length ≤ Std.Usize.max := by
    rw [id, UScalar.eq_of_val_eq (show n.val = (1#u64).val from h)]
    exact Nat.add_le_add_left room _ |>.trans (by change 2 * 1048576 + 1048576 ≤ Std.Usize.max; scalar_tac)
  obtain ⟨q, list, same, _, stale, n, number, t, next, published, owner, calls, watching⟩ :=
    lateRemoval watch (session := item) (by rw [id]; exact gone)
      after current rfl Pages.Example.writer 9#i64 encode active bound cap count fit
  have seq : n = 1#u64 := UScalar.eq_of_val_eq number
  rw [lastPage] at same
  rw [seq, id] at published
  obtain ⟨m, _, t', next', action, _, _, _, sentFirst⟩ :=
    publish watch (Publication.slots retired) encode event rfl active bound cap count
      (by rw [id] at fit; exact fit)
  rw [published] at action
  have sameRun := ok_injective action
  obtain ⟨rfl, rfl, rfl⟩ : 1#u64 = m ∧ t = t' ∧ next = next' := by
    exact ⟨congrArg (fun x => (x.1.map (·.envelope.seq)).getD 0#u64) sameRun, Prod.mk.inj (congrArg Prod.snd sameRun)⟩
  obtain ⟨q', list', _, _, order⟩ :=
    relist sentFirst after rfl Pages.Example.writer 9#i64
  have pageView : Pages.page q' = ⟨[c], none⟩ := by
    rw [list] at list'
    have eq := congrArg (fun x => x.2.trace.items) (ok_injective list')
    have qeq : q = q' := by simpa [Pages.trace] using eq
    rw [← qeq, same]
  rw [pageView] at order
  rw [installed] at published
  rw [seq, id, same] at watching
  exact ⟨s, p, o, l, last, ws, item, retired, q, t, next, init, page, model, request, offered, Option.some.inj reply, installed,
    member, view, withdraw, list, same, stale, published, owner.trans key, rfl, watching, order⟩

theorem restart (encode : Publication.Encoder)
    (room : (encode .Event 0#u32 ⟨1#u64, .Bell "a"⟩).val.length ≤ 1048576)
    (unused : proto.message.Page) :
    let bytes := encode .Event 0#u32 ⟨1#u64, .Bell "a"⟩
    let sent := Publication.sent bytes
    let request : proto.message.SubscribeParams := ⟨some 92#u64, some "prior"⟩
    ∃ s o l last ws t next p low high active q,
      journal.init = ok s ∧
      journal.request registry writer 5#i64 request false s unused empty = ok (last, true, ws) ∧
      last.trace.items = [.Reply 5#i64 ⟨none, none, o, l, some true⟩] ∧
      o.val = 1 ∧ l.val = 0 ∧ ws.val = [last] ∧
      Publication.publish registry (Publication.slots live) encode s ws (.Bell "a") =
        ok (some ⟨⟨1#u64, .Bell "a"⟩, [sent last]⟩, t, next) ∧
      next.val = [sent last] ∧
      two.page_of two.state none = ok p ∧ Pages.page p = ⟨[a], some "a"⟩ ∧
      journal.request registry (sent last) 6#i64 ⟨none, none⟩ true t p next = ok (active, true, next) ∧
      active.id = 7#u64 ∧ active.trace.items =
        [.Reply 5#i64 ⟨none, none, o, l, some true⟩, .Send bytes,
         .Reply 6#i64 ⟨some p.sessions, p.next, low, high, none⟩] ∧
      high.val = 1 ∧
      Watching registry 0 [bytes] t next (sent last)
        [.event ⟨1, .other⟩, .subscribe {firstReply with latest := 1}] ∧
      pages.dispatch two Pages.Example.writer 6#i64 (.List ⟨none⟩) =
        ok (.Ok (), Pages.trace Pages.Example.writer [.Page 6#i64 q]) ∧
      Pages.page q = ⟨[a], some "a"⟩ ∧
      Watching registry 0 [bytes] t next (sent last)
        [.event ⟨1, .other⟩, .list ⟨none, [a], some "a", 1⟩] := by
  intro bytes sent request
  have oneFits : 1 < Std.Usize.max := by scalar_tac
  obtain ⟨s, init, valid⟩ := Journal.initial registry.config.limits
  have bound : ([] : List Journal.Frame).length < Std.U64.max := by simp; scalar_tac
  have size : empty.val.length < Std.Usize.max := by change 0 < Std.Usize.max; scalar_tac
  obtain ⟨o, l, last, ws, low, high, run, key, registered, gap, rest, watch⟩ :=
    beginCursor valid bound writer 5#i64 size "prior" 92#u64 (by decide) unused rfl
  have ack : last.trace.items = [.Reply 5#i64 ⟨none, none, o, l, some true⟩] := gap
  have accepts : Publication.accepts last := by unfold Publication.accepts; rw [rest]; rfl
  obtain ⟨n, seq, t, next, result, survivors, writerKey, send, watching⟩ :=
    publish watch (Publication.slots live) encode (.Bell "a") rfl accepts bound
      (by change 2 * 1048576 ≤ Std.U64.max; scalar_tac)
      (by change 32 < Std.Usize.max; scalar_tac)
      (by
        intro n h
        rw [UScalar.eq_of_val_eq (show n.val = (1#u64).val from h)]
        exact Nat.add_le_add_left room _ |>.trans (by change 2 * 1048576 + 1048576 ≤ Std.Usize.max; scalar_tac))
  have number : n = 1#u64 := UScalar.eq_of_val_eq (seq.trans (congrArg (· + 1) valid.seq))
  subst n
  have singleton : ws.val = [last] := registered
  rw [singleton] at result survivors
  have same : next.val = [sent last] := by
    simpa [V2.Publication.survivors, accepts] using survivors
  obtain ⟨first, _, view, _⟩ := ready
  obtain ⟨p, i, j, active, called, model, again, repeated, writerId, _, value, post⟩ :=
    refreshPage watching first rfl (by simp; scalar_tac) (sent last) rfl 6#i64
      (by rw [same]; exact oneFits)
  obtain ⟨q, listedPage, selected, _, listedOrder⟩ :=
    relist watching first rfl Pages.Example.writer 6#i64
  rw [view] at selected
  rw [selected] at listedOrder
  have cursor := congrArg Subscription.latest (Option.some.inj value)
  rw [view] at post model
  rw [ack] at send
  rw [send] at repeated
  exact ⟨s, o, l, last, ws, t, next, p, i, j, active, q, init, run, ack, low, high,
    registered, result, same, called, model, again, writerId.trans (writerKey.trans key),
    repeated, cursor, post, listedPage, selected, listedOrder⟩

end Refresh.Example
