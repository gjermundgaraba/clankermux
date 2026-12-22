import OrderConnection
import BudgetExample
import PagesExample

open Aeneas Aeneas.Std Result V2.Writer entry.journal
open ExitChoice (Action Choice)
open Pages.Example (standard parked)
open V2.Payload (sessionObject replyObject subscribedObject)
open V2.Pages (encoded)

namespace SummaryQueue

def cost (key : Nat) (ds : List (Delta Packet)) : Nat :=
  ((attempts key ds).map fun d => d.value.bytes.length).sum

theorem delivery (key limit : Nat) (ds : List (Delta Packet)) (small : cost key ds ≤ highWater)
    (order : (attempts key ds).Pairwise fun a b => a.accepted = false → b.accepted = false) :
    ∃ q, Traffic key limit Packet.bytes .initial ds q ∧
      q.written = (taken key ds).map (fun p => ⟨p.bytes, false⟩) := by
  suffices ∃ q, Traffic key limit Packet.bytes .initial ds q ∧
      q.written = (taken key ds).map (fun p => ⟨p.bytes, false⟩) ∧
      q.closing = false ∧ q.pending = [] ∧ q.progress = .more ∧ q.queued ≤ cost key ds ∧
      (q.receiverClosed = true → ∃ d ∈ attempts key ds, d.accepted = false) by
    obtain ⟨q, traffic, written, _⟩ := this
    exact ⟨q, traffic, written⟩
  induction ds using List.reverseRecOn with
  | nil => exact ⟨.initial, .empty, rfl, rfl, rfl, rfl, Nat.zero_le _, by simp [Queue.initial]⟩
  | append_singleton ds d ih =>
    simp only [cost, attemptsAppend, List.map_append, List.sum_append] at small
    rw [attemptsAppend, List.pairwise_append] at order
    obtain ⟨q, traffic, written, opened, idle, live, bound, closed⟩ :=
      ih (by unfold cost; omega) order.1
    obtain ⟨writer, value, accepted⟩ := d
    by_cases here : writer = key
    · subst here
      have one : attempts writer [⟨writer, value, accepted⟩] = [⟨writer, value, accepted⟩] := by simp [attempts]
      rw [one] at small order
      simp only [List.map_cons, List.map_nil, List.sum_singleton] at small
      have total : cost writer (ds ++ [⟨writer, value, accepted⟩]) = cost writer ds + value.bytes.length := by
        simp [cost, attemptsAppend, one]
      have fine : overLimit limit (q.queued + value.bytes.length) = false := by
        simp only [overLimit, decide_eq_false_iff_not]; unfold cost at bound; omega
      have allowed : q.allowsTx accepted := by
        cases accepted with
        | false => simp [Queue.allowsTx]
        | true =>
          cases shut : q.receiverClosed with
          | false => simp [Queue.allowsTx, shut]
          | true =>
            obtain ⟨d, mem, refused⟩ := closed shut
            exact absurd (order.2.2 d mem _ (.head _) refused) (by simp)
      have result : send limit q.queued q.closing accepted value.bytes =
          ⟨some ⟨value.bytes, false⟩, accepted, q.queued + value.bytes.length, false, false⟩ := by
        simp [send, opened, fine]
      have step := traffic.sendHere value accepted allowed
      rw [result] at step
      cases accepted with
      | false =>
        refine ⟨_, step, ?_, rfl, by simp [Queue.offer, idle], live, by simpa [Queue.offer, total] using bound,
          fun _ => ⟨⟨writer, value, false⟩, by simp [attemptsAppend, one], rfl⟩⟩
        simp [Queue.offer, written, taken, attemptsAppend, one]
      | true =>
        refine ⟨_, step.write live (x := ⟨value.bytes, false⟩) (xs := []) (by simp [Queue.offer, idle]) true,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [Queue.write, Queue.offer, written, taken, attemptsAppend, one]
        · simp [Queue.write, Queue.offer]
        · simp [Queue.write, Queue.offer, idle]
        · simp [Queue.write, drain]
        · simp [Queue.write, drain, Queue.offer, total]; omega
        · intro shut
          have : q.receiverClosed = true := by simpa [Queue.write, drain, Queue.offer] using shut
          obtain ⟨d, mem, refused⟩ := closed this
          exact ⟨d, by simp [attemptsAppend, mem], refused⟩
    · have none : attempts key [⟨writer, value, accepted⟩] = [] := by simp [attempts, here]
      refine ⟨q, traffic.elsewhere _ here, ?_, opened, idle, live, ?_, ?_⟩
      · simpa [taken, attemptsAppend, none] using written
      · simpa [cost, attemptsAppend, none] using bound
      · simpa [attemptsAppend, none] using closed

namespace Example

def config : entry.pages.Config := ⟨{standard.config.limits with events := 32#u64}⟩
def registry : Registry := ⟨⟨config.limits⟩, "live"⟩
def limit : Nat := 1048576

def edited : entry.pages.Session := {parked "a" with label := "new"}
def view : entry.pages.Registry :=
  {standard with config, state := ⟨.from [("a", .Standalone edited)] (by simp; scalar_tac)⟩}

def history : Nat → V2.Session
  | 0 => Pages.full (parked "a")
  | 1 => Pages.full (parked "a")
  | _ => Pages.full edited

def shownPage : V2.Pages.Page := ⟨[Pages.listed edited], none⟩

def pageBody (latest : Nat) := replyObject 1 (subscribedObject sessionObject ⟨1, latest⟩ (.inl shownPage))
def cursorBody (latest : Nat) := replyObject 1 (subscribedObject sessionObject ⟨1, latest⟩ (.inr false))
def listedBody := replyObject 1 (V2.Payload.pageObject sessionObject shownPage)

theorem sizes : (pageBody 0).bytes ≤ 2048 ∧ (pageBody 1).bytes ≤ 2048 ∧
    (cursorBody 2).bytes ≤ 2048 ∧ listedBody.bytes ≤ 2048 ∧
    encoded sessionObject (Pages.listed edited) ≤ 2048 := by
  simp [pageBody, cursorBody, listedBody, shownPage, replyObject, subscribedObject, V2.Payload.pageObject,
    V2.Payload.pageFields, encoded, Pages.listed, Pages.full, edited, parked, V2.Session.view, sessionObject,
    V2.Payload.optionalField, V2.Payload.sizeObject, alloc.vec.Vec.from_val, alloc.vec.Vec.new,
    V2.Json.bytes, V2.Json.compact]
  decide +kernel

private theorem parkedValid : Pages.Valid (parked "a") :=
  Pages.Example.ready.valid _ (show parked "a" ∈ [parked "a", parked "c"] by simp)

private theorem editedValid : Pages.Valid edited := by
  obtain ⟨a, b, c, d⟩ := parkedValid
  exact ⟨a, b, c, d⟩

theorem ready : Pages.Ready (encoded sessionObject) view none ∧
    Pages.model (encoded sessionObject) view none = shownPage := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t h
    change t ∈ [edited] at h
    obtain rfl := List.mem_singleton.mp h
    exact editedValid
  · intro s
    simp [view, standard, encoded, V2.Json.bytes]
  · change encoded sessionObject (Pages.listed edited) + 1 + 0 ≤ Std.Usize.max
    have := sizes.2.2.2.2
    scalar_tac
  · have count : min view.config.limits.page.val Std.Usize.max = 32 := by
      change min 32 Std.Usize.max = 32; scalar_tac
    rw [Pages.model, count]; rfl

variable {encode : Publication.Encoder}

theorem oldest {xs : List Journal.Frame} (few : xs.length ≤ 2) (short : ∀ f ∈ xs, f.val.length ≤ 1024) (n : Nat) :
    V2.Journal.fits (fun b : Journal.Frame => b.val.length) 32 1048576 (xs.drop n) = true ∧
    Journal.publicationCut registry.config.limits xs = ⟨1, xs.length⟩ := by
  have total : ∀ ys : List Journal.Frame, (∀ f ∈ ys, f.val.length ≤ 1024) →
      (ys.map fun b => b.val.length).sum ≤ ys.length * 1024 := by
    intro ys h
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have := ih (fun f m => h f (.tail _ m))
      have := h y (.head _)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have generic (k slots room : Nat) (many : 2 ≤ slots) (wide : 1024 ≤ room) :
      V2.Journal.fits (fun b : Journal.Frame => b.val.length) slots room (xs.drop k) = true := by
    have cost := total (xs.drop k) (fun f m => short f (List.mem_of_mem_drop m))
    have size : (xs.drop k).length ≤ 2 := by rw [List.length_drop]; omega
    simp only [V2.Journal.fits, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  have any (k : Nat) := generic k 32 1048576 (by decide) (by decide)
  refine ⟨any n, ?_⟩
  have none := ((V2.Journal.longest (fun b : Journal.Frame => b.val.length) 32 1048576 xs).2 0).mp (any 0)
  change V2.Journal.cut (fun b : Journal.Frame => b.val.length) 32 1048576 xs = _
  simp [V2.Journal.cut, Nat.le_zero.mp none]

theorem answer {w : World} (good : Good registry encode w) (few : w.frames.length ≤ 2)
    (short : ∀ f ∈ w.frames, f.val.length ≤ 1024) (key : Std.U64) (p : entry.proto.message.SubscribeParams)
    (page : entry.proto.message.Page) (n : Nat) (slots : w.subscribers.val.length ≤ 2)
    {body : V2.Json} (small : body.bytes ≤ 2048)
    (shape : ∀ o l : Std.U64, o.val = 1 → l.val = w.frames.length →
      Budget.replyJson (Journal.firstCall 1#i64 p (w.peers key).active o l page
        (Journal.decision registry w.frames (w.peers key).active p)) = some body) :
    let tokens : alloc.collections.vec_deque.VecDeque Unit alloc.alloc.Global := ⟨List.replicate n (), 0⟩
    let choice := Journal.decision registry w.frames (w.peers key).active p
    let install := choice.install (w.peers key).active (decide ((choice.replay w.frames).length ≤ n))
    ∃ last flag next c bytes, w.subscribers.val.length < Std.Usize.max ∧ w.frames.length < Std.U64.max ∧
      request registry { (w.peers key).control with remaining := tokens } 1#i64 p (w.peers key).active
        w.state page w.subscribers = ok (last, flag, next) ∧
      last.trace.items[(w.peers key).control.trace.items.length]? = some c ∧
      Budget.MatchesSelection limit c bytes ∧ bytes.length ≤ 2058 ∧
      fits limit (Budget.replyJson c) = true ∧
      (∃ o l, c = Journal.firstCall 1#i64 p (w.peers key).active o l page choice) ∧
      flag = ((w.peers key).active || install) ∧ last.id = key ∧
      (choice.replay w.frames = [] → last.remaining.items = List.replicate n ()) ∧
      next.val = w.subscribers.val ++ (if install then [last] else []) := by
  intro tokens choice install
  obtain ⟨_, valid⟩ := good.journal
  have slotRoom : w.subscribers.val.length < Std.Usize.max := by scalar_tac
  have sequence : w.frames.length < Std.U64.max := by scalar_tac
  obtain ⟨o, l, ho, hl, next, run, saved⟩ := Journal.dispatch valid sequence
    { (w.peers key).control with remaining := tokens } 1#i64 p (w.peers key).active page w.subscribers slotRoom
  rw [(oldest few short 0).2] at ho
  have json := shape o l ho hl
  obtain ⟨raw, encoded⟩ := Budget.Example.shape .reply body small
  have fine : body.bytes ≤ limit := small.trans (by decide)
  have size : (WriterProof.bytes (Budget.Example.packet .reply body small)).length ≤ 2058 := by
    rw [Budget.frameCharge _ _ _ raw]
    change 10 + body.bytes ≤ 2058
    omega
  have packet : Budget.MatchesSelection limit (Journal.firstCall 1#i64 p (w.peers key).active o l page choice)
      (WriterProof.bytes (Budget.Example.packet .reply body small)) := by
    generalize call : Journal.firstCall 1#i64 p (w.peers key).active o l page choice = c
    change Budget.replyJson (Journal.firstCall 1#i64 p (w.peers key).active o l page choice) = some body at json
    rw [call] at json
    cases c with
    | Reply id sub =>
      obtain ⟨_, _, _, _, _, _, chosen⟩ := Budget.select 1048576#usize id sub body
        (Budget.Example.packet .reply body small) (Budget.Example.packet .reply body small)
        (Budget.Example.packet .reply body small) json
        ⟨raw, fun over => absurd over (Nat.not_lt.mpr fine), fun over => absurd over (Nat.not_lt.mpr fine)⟩
      change Budget.MatchesSelection 1048576 _ _ at chosen
      have same : Budget.outgoing (1048576#usize).val id.val body (Budget.Example.packet .reply body small)
          (Budget.Example.packet .reply body small) (Budget.Example.packet .reply body small) =
          Budget.Example.packet .reply body small := ite_eq_left fine
      rw [same] at chosen
      exact chosen
    | Reject | Send => simp [Budget.replyJson] at json
  have count : tokens.items.length = n := List.length_replicate
  refine ⟨_, _, next, _, _, slotRoom, sequence, run, ?_, packet, size, ?_, ⟨o, l, rfl⟩, ?_, good.identity key, ?_, ?_⟩
  · simp [Journal.attempts, choice]
  · change fits limit (Budget.replyJson (Journal.firstCall 1#i64 p (w.peers key).active o l page
      (Journal.decision registry w.frames (w.peers key).active p))) = true
    rw [json]
    simpa [fits] using fine
  · simp [install, choice, Journal.complete, count]
  · intro none
    change (Journal.decision registry w.frames (w.peers key).active p).replay w.frames = [] at none
    simp [Journal.attempts, none, tokens]
  · rw [saved]
    simp only [install, choice, Journal.complete, count]

def map : publication.Slots publication.runner.Entry :=
  fun k => if k = "a" then some (.Standalone 10#u64) else none

theorem send {w : World} (good : Good registry encode w) (few : w.frames.length ≤ 2) (n : Std.U64)
    (number : n.val = w.frames.length + 1) (e : entry.proto.message.Event)
    (allowed : V2.Publication.allow (Publication.visible map) (Publication.project e))
    (small : (encode .Event 0#u32 ⟨n, e⟩).val.length ≤ 1024) :
    ∃ receipt t next, Room registry encode w e ∧ receipt.envelope = ⟨n, e⟩ ∧
      Publication.publish registry map encode w.state w.subscribers e = ok (some receipt, t, next) ∧
      next.val = (w.subscribers.val.filter Publication.accepts).map (Publication.sent (encode .Event 0#u32 ⟨n, e⟩)) := by
  obtain ⟨_, valid⟩ := good.journal
  have room : Room registry encode w e := by
    refine ⟨by scalar_tac, by change 2 * 1048576 ≤ Std.U64.max; scalar_tac,
      by change 32 < Std.Usize.max; scalar_tac, ?_⟩
    intro k hk
    obtain rfl : k = n := UScalar.eq_of_val_eq (hk.trans number.symm)
    change 2 * 1048576 + _ ≤ Std.Usize.max
    scalar_tac
  obtain ⟨k, hk, t, _, next, call, _, _, saved⟩ :=
    Publication.commit valid map encode w.subscribers e allowed room.sequence room.bytes room.slots room.frame
  obtain rfl : k = n := UScalar.eq_of_val_eq (hk.trans number.symm)
  exact ⟨_, t, next, room, rfl, call, saved⟩

def start (state : State) : World :=
  ⟨state, .from [] (by simp), fun k => ⟨⟨k, ⟨[], 0⟩, ⟨[], 0⟩⟩, ⟨⟨[], 0⟩⟩, false⟩, [], [], [], []⟩

def cuts : Cut := fun _ => 2

theorem page : ∃ p row, view.page_of view.state none = ok p ∧ Pages.page p = shownPage ∧
    p.sessions.val = [row] ∧ Pages.project row = (history 2).view false := by
  obtain ⟨p, made, same⟩ := Pages.pageOf ready.1
  rw [ready.2] at same
  have rows : p.sessions.val.map Pages.project = [Pages.listed edited] := congrArg V2.Pages.Page.sessions same
  obtain ⟨row, one, value⟩ := List.map_eq_singleton_iff.mp rows
  exact ⟨p, row, made, same, one, value⟩

abbrev Event := entry.proto.message.Event
abbrev Request := entry.proto.message.SubscribeParams

def fresh : Request := ⟨none, none⟩
def again : Request := ⟨some 0#u64, some "live"⟩

def rowOf (page : Bool) (i : Nat) : V2.Summary.Observation := ⟨2, page, (history i).view false⟩

def choice (old new : entry.proto.message.Session) : Choice :=
  ⟨map, .changed, ⟨2, 1, false⟩, old, new⟩

def actions (old new : entry.proto.message.Session) : List Action :=
  [.page ⟨2, 2, true⟩ new, .summary (choice old new), .page ⟨2, 2, true⟩ new, .page ⟨2, 2, true⟩ new,
    .event map (.Bell "a")]

open OrderState OrderMap OrderSlot in
theorem pageStep {src : Source} {pending xs} {slots : Slots} {s u : order.Slot} {p : entry.proto.message.Page}
    (id : src.id = "a") (key : (src.row 2).id = "a") (shared : s.shared = src.handle)
    (here : slots "a" = some (Home.standalone.entry s)) (made : view.page_of view.state none = ok p)
    (single : p.sessions.val = [src.row 2]) (observed : s.observe 2#u64 (src.row 2) = ok u)
    (tail : Run src ⟨2, 2, pending, put slots "a" .standalone u⟩ xs) :
    Run src ⟨2, 2, pending, slots⟩ (.page ⟨2, 2, true⟩ (src.row 2) :: xs) := by
  let terms : Pages.Visit.Terminals := fun _ => (edited, 2#u64)
  let table : Pages.Visit.Table := [("a", .Standalone s)]
  have keyed : Pages.Visit.Keyed terms table := by
    intro x member a _
    cases List.mem_singleton.mp member
    rfl
  obtain ⟨_, _, out, _, _, _, table', _, _, _, call, checks⟩ :=
    Pages.Visit.returned ready.1 terms table rfl (by simp [table]) keyed
  cases ok_injective (made.symm.trans call)
  have returned := checks "a"
  have sample : edited.to_proto false = ok (src.row 2) ∧
      OrderState.lookup table' "a" = some u := by
    rcases returned with ⟨_, skipped⟩ | ⟨e, t, row, present, has, call, _, hit, written⟩
    · exact (skipped _ (by rw [single]; exact .head _) key).elim
    · cases Option.some.inj (show some (.Standalone s : Pages.Visit.Entry) = some e from present)
      cases Option.some.inj (show some s = some t from has)
      simp only [single, key, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.cons.injEq, and_true] at hit
      subst row
      refine ⟨call, ?_⟩
      rw [lookup, written]
      exact congrArg some (ok_injective ((Pages.Visit.observe _ _ _).symm.trans observed))
  have before : terminal (slots src.id) = lookup table src.id := by rw [id, here]; rfl
  have after : terminal (put slots "a" .standalone u src.id) = lookup table' src.id := by
    rw [id, OrderMap.read, sample.2]; rfl
  have current : ∀ a, terminal (slots src.id) = some a → a.shared = src.handle := by
    intro a h
    rw [id, here] at h
    cases Option.some.inj (show some s = some a from h)
    exact shared
  have result := visited (src := src) (st := ⟨2, 2, pending, slots⟩) (p := ⟨out, none⟩)
    (checks src.id) before after current rfl sample.1 tail
  simpa [pageActions, single, Pages.project, key, id] using result

open OrderState OrderMap OrderSlot OrderBatch in
theorem traced (old new : Row) (first : Pages.project old = (history 1).view false)
    (second : Pages.project new = (history 2).view false) {p : entry.proto.message.Page}
    (made : view.page_of view.state none = ok p) (singleRow : p.sessions.val = [new]) :
    ∃ src : Source, src.history = history ∧ src.id = "a" ∧ Trace src (actions old new) := by
  let src : Source := ⟨"a", 10#u64, history, (fun i => if i < 2 then old else new), id,
    fun _ => false, 2, by rintro (_ | _ | i) <;> rfl,
    by rintro (_ | _ | i); exact first; exact first; exact second, rfl, strictMono_id, by simp⟩
  let fresh : order.Slot := ⟨10#u64, 0#u64, none⟩
  let empty : Slots := fun _ => none
  let single := put empty "a" .standalone fresh
  let change (n : Std.U64) (row : Row) : Batch := ⟨⟨.new _, n⟩, some (.SessionChanged row)⟩
  have a : Capture src ⟨0, 0, [], single⟩ (change 0#u64 old) 1 :=
    ⟨rfl, by change 0 + 1 ≤ Std.U64.max; scalar_tac, rfl, by decide, fun _ => Iff.rfl⟩
  have b : Capture src ⟨1, 1, [[1]], single⟩ (change 1#u64 new) 2 :=
    ⟨rfl, by change 1 + 1 ≤ Std.U64.max; scalar_tac, rfl, by decide, fun _ => Iff.rfl⟩
  have none : Saved fresh 10#u64 0 0 old := ⟨rfl, rfl, le_rfl, by simp, fun _ => rfl⟩
  obtain ⟨s, observed, saved⟩ := OrderSlot.page none 2#u64 new (Nat.zero_le _)
  obtain ⟨t, selected, pending⟩ := substitute saved 1#u64 old (by decide) (by decide)
  obtain ⟨u, later, again⟩ := OrderSlot.page pending 2#u64 new le_rfl
  obtain ⟨v, latest, final⟩ := OrderSlot.page again 2#u64 new le_rfl
  let seen := put single "a" .standalone s
  let sent := put seen "a" .standalone t
  let reread := put sent "a" .standalone u
  let last := put reread "a" .standalone v
  have oldId : old.id = "a" := congrArg V2.Session.id first
  have here : seen old.id = some (Home.standalone.entry s) := by rw [oldId]; exact OrderMap.read ..
  have call := upsert false here saved.shared selected
  rw [oldId] at call
  have sentMap : erase sent = map := by
    funext k
    by_cases key : k = "a" <;>
      simp [sent, seen, single, erase, map, put, order.Map.write, empty, key, Home.entry, pending.shared]
  have lastMap : erase last = map := by
    funext k
    by_cases key : k = "a" <;>
      simp [last, reread, sent, seen, single, erase, map, put, order.Map.write, empty, key, Home.entry, final.shared]
  have newId : new.id = "a" := congrArg V2.Session.id second
  have tail : Run src ⟨2, 2, [[2], []], last⟩
      [.event (erase last) (.Bell "a")] :=
    .raw (by simp [ExitChoice.Other]) .stop
  have run : Run src ⟨2, 2, [[2], [1]], single⟩
      [.page ⟨2, 2, true⟩ new, .summary (src.item sent 2 1 new), .page ⟨2, 2, true⟩ new,
        .page ⟨2, 2, true⟩ new, .event (erase last) (.Bell "a")] :=
    pageStep rfl newId rfl (OrderMap.read empty "a" .standalone fresh) made singleRow observed
      (.consume (left := [[2]]) (right := []) (tail := []) (p := 1#u64) rfl call
        (pageStep rfl newId pending.shared (OrderMap.read seen "a" .standalone t) made singleRow later
          (pageStep rfl newId again.shared (OrderMap.read sent "a" .standalone u) made singleRow latest tail)))
  have asChoice : src.item sent 2 1 new = choice old new := by
    unfold Source.item choice
    rw [sentMap]
    rfl
  rw [asChoice, lastMap] at run
  exact ⟨src, rfl, rfl, .restore (m := empty) (s := fresh) rfl rfl rfl (granted a (granted b run))⟩

theorem joined : ∃ old new : entry.proto.message.Session,
    Pages.project old = (history 1).view false ∧ Pages.project new = (history 2).view false ∧
    ∀ encode : Publication.Encoder,
      (encode .Event 0#u32 ⟨1#u64, .SessionChanged new⟩).val.length ≤ 1024 →
      (encode .Event 0#u32 ⟨2#u64, .Bell "a"⟩).val.length ≤ 1024 →
      ∃ w seen, Reader registry limit encode w 2 seen ∧ Pairs "a" w.ops (actions old new) ∧
        (∃ src : OrderState.Source, src.history = history ∧ src.id = "a" ∧
          OrderState.Trace src (actions old new)) ∧
        w.wire.map (fun d => (d.writer, d.accepted)) =
          [(7, true), (7, true), (8, false), (7, true), (7, false), (9, true), (9, true), (9, true)] ∧
        observations "a" w.log = [rowOf true 2, rowOf false 2, rowOf true 2, rowOf true 2] ∧
        observations "a" seen = [rowOf true 2, rowOf false 2] ∧
        V2.Summary.Follows history 0 (observations "a" seen) ∧
        ¬ V2.Summary.Follows history 0 (rowOf true 2 :: V2.Summary.observe "a" 2
          (.event (V2.Refresh.change ⟨1, .sessionChanged (Pages.project old)⟩))) := by
  obtain ⟨old, _, first⟩ := Pages.session (parked "a") parkedValid false
  obtain ⟨p, new, made, paged, single, second⟩ := page
  refine ⟨old, new, first, second, ?_⟩
  intro encode small bell
  have ids : new.id = "a" := congrArg V2.Session.id second
  obtain ⟨s, init, _⟩ := Journal.initial registry.config.limits
  have beginning : Initial (start s) := ⟨init, rfl, fun k => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  have good0 : Good registry encode (start s) := .initial beginning
  have pages (n : Nat) (o l : Std.U64) (ho : o.val = 1) (hl : l.val = n) :
      Budget.replyJson (.Reply 1#i64 (Journal.replyFor o l p .page)) = some (pageBody n) := by
    simp only [Budget.replyJson, Journal.replyFor, ho, hl]
    have := congrArg (fun q => some (replyObject 1 (subscribedObject sessionObject ⟨1, n⟩ (.inl q)))) paged
    exact this
  obtain ⟨last1, flag1, next1, c1, b1, room1, seq1, call1, at1, match1, size1, fit1, ⟨o1, l1, head1⟩, active1, key1, tokens1, saved1⟩ :=
    answer good0 (by simp [start]) (by simp [start]) 7#u64 fresh p 1 (by simp [start]) sizes.1
      (fun o l ho hl => pages 0 o l ho hl)
  let w1 := (start s).answered registry limit cuts 7#u64 fresh p 1 c1 b1 true last1 flag1 next1
  have opens1 : Opens registry limit encode 7#u64 .page (start s) w1 :=
    ⟨rfl, 1#i64, fresh, view, p, last1, flag1, next1, c1, b1, cuts, true, ⟨List.replicate 1 (), 0⟩,
      rfl, seq1, room1, fun _ => made, call1, at1, match1, rfl⟩
  have good1 := good0.step opens1.isStep
  have subs1 : w1.subscribers.val = [last1] := saved1
  let f1 := encode .Event 0#u32 ⟨1#u64, .SessionChanged new⟩
  let f2 := encode .Event 0#u32 ⟨2#u64, .Bell "a"⟩
  have shows : V2.Publication.allow (Publication.visible map) (Publication.project (.SessionChanged new)) = true := by
    change Publication.visible map new.id = true
    rw [ids]; rfl
  obtain ⟨sent2, t2, next2, room2, env2, call2, saved2⟩ :=
    send good1 (by simp [w1, World.answered, start]) 1#u64 rfl (.SessionChanged new) shows small
  let w2 := w1.published encode cuts map sent2.envelope t2 next2
  have step2 : Step registry limit encode w1 w2 := .publish cuts room2 call2
  have good2 := good1.step step2
  have open1 : last1.remaining.items = [()] := tokens1 rfl
  have subs2 : w2.subscribers.val = [Publication.sent f1 last1] := by
    change next2.val = _
    rw [saved2, subs1]
    simp [Publication.accepts, open1, f1]
  have frames2 : w2.frames = [f1] := by simp [w2, World.published, w1, World.answered, start, env2, f1]
  obtain ⟨q, call3, listed3⟩ := Pages.list ready.1 (w2.peers 8#u64).pager 1#i64
  have same3 := call3
  simp [entry.pages.dispatch, entry.pages.Registry.reply_page, entry.pages.Guard.lock, core.option.Option.unwrap,
    made, entry.pages.Writer.reply_page, alloc.collections.vec_deque.VecDeque.push_back, Pages.trace] at same3
  subst q
  rw [ready.2] at listed3
  have body3 : listBody 1#i64 p = listedBody := by unfold listBody listedBody; rw [listed3]; rfl
  obtain ⟨raw3, _⟩ := Budget.Example.shape .reply listedBody sizes.2.2.2.1
  let b3 := WriterProof.bytes (Budget.Example.packet .reply listedBody sizes.2.2.2.1)
  have fine3 : listedBody.bytes ≤ limit := sizes.2.2.2.1.trans (by decide)
  have packet3 : Budget.frame (Budget.selectedKind limit (listBody 1#i64 p))
      (Budget.selectedJson limit (1#i64).val (listBody 1#i64 p)) b3 := by
    rw [body3, Budget.selectedKind, Budget.selectedJson, ite_eq_left fine3, ite_eq_left fine3]
    exact raw3
  let w3 := w2.paged registry limit cuts 8#u64 1#i64 none p b3 false
    (Pages.trace (w2.peers 8#u64).pager [.Page 1#i64 p])
  have step3 : Step registry limit encode w2 w3 := .list cuts false ⟨call3, rfl⟩ packet3
  have good3 := good2.step step3
  have active3 : (w3.peers 7#u64).active = true := by
    simpa [w3, w2, w1, World.paged, World.published, World.answered, World.update] using (active1.trans rfl : flag1 = true)
  have frames3 : w3.frames = [f1] := frames2
  have subs3 : w3.subscribers.val = [Publication.sent f1 last1] := subs2
  obtain ⟨last4, flag4, next4, c4, b4, room4, seq4, call4, at4, match4, size4, fit4, ⟨o4, l4, head4⟩, active4, key4, _, saved4⟩ :=
    answer good3 (by simp [frames3]) (by simpa [frames3] using small) 7#u64 fresh p 0 (by simp [subs3]) sizes.2.1
      (fun o l ho hl => pages 1 o l ho (by rw [hl, frames3]; rfl))
  let w4 := w3.answered registry limit cuts 7#u64 fresh p 0 c4 b4 true last4 flag4 next4
  have step4 : Step registry limit encode w3 w4 :=
    .subscribe cuts true ⟨List.replicate 0 (), 0⟩ seq4 room4 (fun _ => made) call4 at4 match4
  have good4 := good3.step step4
  have subs4 : w4.subscribers.val = [Publication.sent f1 last1] := by
    change next4.val = _
    rw [saved4, active3, subs3]; rfl
  have frames4 : w4.frames = [f1] := frames3
  obtain ⟨sent6, t6, next6, room6, env6, call6, saved6⟩ :=
    send good4 (by simp [frames4]) 2#u64 (by rw [frames4]; rfl) (.Bell "a") rfl bell
  let w6 := w4.published encode cuts map sent6.envelope t6 next6
  have step6 : Step registry limit encode w4 w6 := .publish cuts room6 call6
  have good6 := good4.step step6
  have shut : Publication.accepts (Publication.sent f1 last1) = false := by
    simp [Publication.accepts, Publication.sent, Writer.record, open1]
  have subs6 : w6.subscribers.val = [] := by
    change next6.val = _
    rw [saved6, subs4]
    simp [shut]
  have frames6 : w6.frames = [f1, f2] := by
    change w4.frames ++ [_] = _
    rw [frames4, env6]; rfl
  have idle6 : (w6.peers 9#u64).active = false := by
    simp [w6, w4, w3, w2, w1, World.paged, World.published, World.answered, World.update, start]
  have choice7 : Journal.decision registry w6.frames false again = .resume 0 := by
    rw [frames6]
    exact (V2.Journal.continuous _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, Nat.zero_le _,
      (oldest (xs := [f1, f2]) (by simp) (by simp [f1, f2, small, bell]) 0).1⟩
  have short6 : ∀ f ∈ w6.frames, f.val.length ≤ 1024 := by rw [frames6]; simp [f1, f2, small, bell]
  obtain ⟨last7, flag7, next7, c7, b7, room7, seq7, call7, at7, match7, size7, fit7, ⟨o7, l7, head7⟩, active7, key7, _, saved7⟩ :=
    answer good6 (by simp [frames6]) short6 9#u64 again p 2 (by simp [subs6]) sizes.2.2.1
      (fun o l ho hl => by
        rw [idle6, choice7]
        simp only [Journal.firstCall, Budget.replyJson, Journal.replyFor, ho, hl, frames6]
        rfl)
  let w7 := w6.answered registry limit cuts 9#u64 again p 2 c7 b7 true last7 flag7 next7
  have opens7 : Opens registry limit encode 9#u64 (.resume 0) w6 w7 := by
    rw [idle6] at call7
    exact ⟨idle6, 1#i64, again, view, p, last7, flag7, next7, c7, b7, cuts, true, ⟨List.replicate 2 (), 0⟩,
      choice7.symm, seq7, room7, by simp, call7, at7, match7, rfl⟩
  let item1 : Entry := ⟨cuts, .subscribe (Refresh.read "live" (Journal.replyFor o1 l1 p .page))⟩
  let item4 : Entry := ⟨cuts, .subscribe (Refresh.read "live" (Journal.replyFor o4 l4 p .page))⟩
  have row1 : SummaryQueue.rows "live" cuts c1 = some item1 := by rw [head1]; rfl
  have row4 : SummaryQueue.rows "live" cuts c4 = some item4 := by rw [head4]; rfl
  have row7 : SummaryQueue.rows "live" cuts c7 = none := by rw [head7, idle6, choice7]; rfl
  let event1 := eventEntry cuts ⟨1#u64, .SessionChanged new⟩
  let event2 := eventEntry cuts ⟨2#u64, .Bell "a"⟩
  let item3 := listEntry registry w2.frames cuts none p
  have log1 : w1.log = [item1] := by change [] ++ (SummaryQueue.rows "live" cuts c1).toList = _; rw [row1]; rfl
  have log6 : w6.log = [item1, event1, item3, item4, event2] := by
    change (((w1.log ++ [eventEntry cuts sent2.envelope]) ++ [item3]) ++ (SummaryQueue.rows "live" cuts c4).toList) ++
      [eventEntry cuts sent6.envelope] = _
    rw [log1, row4, env2, env6]; rfl
  have log7 : w7.log = w6.log := by
    change w6.log ++ (SummaryQueue.rows "live" cuts c7).toList = _
    rw [row7]; exact List.append_nil _
  let k1 : Packet := ⟨.control c1, b1, some item1⟩
  let k4 : Packet := ⟨.control c4, b4, some item4⟩
  let k7 : Packet := ⟨.control c7, b7, none⟩
  let e1 := eventPacket f1 event1
  let e2 := eventPacket f2 event2
  let k3 := listPacket limit 1#i64 p item3 b3
  have wire1 : w1.wire = [⟨7, k1, true⟩] := by
    change [] ++ [(⟨7, replyPacket "live" limit cuts c1 b1, true⟩ : Delta Packet)] = _
    simp only [replyPacket, fit1, row1]; rfl
  have wire6 : w6.wire = [⟨7, k1, true⟩, ⟨7, e1, true⟩, ⟨8, k3, false⟩, ⟨7, k4, true⟩, ⟨7, e2, false⟩] := by
    change (((w1.wire ++ w1.subscribers.val.map _) ++ [⟨8, k3, false⟩]) ++
      [⟨7, replyPacket "live" limit cuts c4 b4, true⟩]) ++ w4.subscribers.val.map _ = _
    rw [wire1, subs1, subs4, env2, env6]
    simp only [replyPacket, fit4, row4, List.map_cons, List.map_nil, shut]
    have yes : Publication.accepts last1 = true := by simp [Publication.accepts, open1]
    have seven : last1.id.val = 7 := by rw [key1]; rfl
    have still : (Publication.sent f1 last1).id.val = 7 := seven
    rw [yes, seven, still]
    rfl
  have wire7 : w7.wire = w6.wire ++ [⟨9, k7, true⟩, ⟨9, e1, true⟩, ⟨9, e2, true⟩] := by
    change w6.wire ++ (⟨9, replyPacket "live" limit cuts c7 b7, true⟩ ::
      grant 9 2 (w6.replay (Journal.decision registry w6.frames (w6.peers 9#u64).active again))) = _
    rw [idle6, choice7]
    simp only [replyPacket, fit7, row7, World.replay, frames6, log6]
    rfl
  have ops7 : w7.ops = [.page cuts p, .published cuts map (.SessionChanged new), .page cuts p, .page cuts p,
      .published cuts map (.Bell "a")] := by
    change ((((([] ++ [Op.page cuts p]) ++ [.published cuts map sent2.envelope.event]) ++ [.page cuts p]) ++
      [.page cuts p]) ++ [.published cuts map sent6.envelope.event]) ++
      (if Journal.decision registry w6.frames (w6.peers 9#u64).active again = .page then _ else []) = _
    rw [env2, env6, idle6, choice7]; rfl
  have steps6 : Steps registry limit encode w1 w6 :=
    (((Steps.refl.tail step2).tail step3).tail step4).tail step6
  have limits : highWater = 262144 := rfl
  have lengths : k1.bytes.length ≤ 2058 ∧ k4.bytes.length ≤ 2058 ∧ k7.bytes.length ≤ 2058 ∧
      e1.bytes.length ≤ 1024 ∧ e2.bytes.length ≤ 1024 := by
    refine ⟨size1, size4, size7, ?_, ?_⟩
    · change (f1.val.map _).length ≤ 1024
      rw [List.length_map]; exact small
    · change (f2.val.map _).length ≤ 1024
      rw [List.length_map]; exact bell
  have mine6 : attempts 7 w6.wire = [⟨7, k1, true⟩, ⟨7, e1, true⟩, ⟨7, k4, true⟩, ⟨7, e2, false⟩] := by
    rw [wire6]; rfl
  have mine7 : attempts 9 w7.wire = [⟨9, k7, true⟩, ⟨9, e1, true⟩, ⟨9, e2, true⟩] := by
    rw [wire7, wire6]; rfl
  obtain ⟨q6, traffic6, written6⟩ := delivery 7 limit w6.wire
    (by rw [cost, mine6]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    (by rw [mine6]; simp)
  obtain ⟨q7, traffic7, written7⟩ := delivery 9 limit w7.wire
    (by rw [cost, mine7]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    (by rw [mine7]; simp)
  have taken6 : taken 7 w6.wire = [k1, e1, k4] := by rw [taken, mine6]; rfl
  have taken7 : taken 9 w7.wire = [k7, e1, e2] := by rw [taken, mine7]; rfl
  rw [taken6] at written6
  rw [taken7] at written7
  have read6 : Read 7 w6.wire [⟨k1.bytes, false⟩] [k1] :=
    ⟨by rw [taken6]; exact ⟨[e1, k4], rfl⟩, .mine k1⟩
  have read7 : Read 9 w7.wire [⟨k7.bytes, false⟩, ⟨e1.bytes, false⟩, ⟨e2.bytes, false⟩] [k7, e1, e2] :=
    ⟨by rw [taken7], (Labeled.mine k7).append ((Labeled.mine e1).append (.mine e2))⟩
  have reader6 : Reader registry limit encode w6 0 [item1] :=
    .connect (.start beginning) opens1 (by simp) (by simp) steps6 traffic6
      (by rw [written6]; exact ⟨[⟨e1.bytes, false⟩, ⟨k4.bytes, false⟩], rfl⟩) read6
  have fresh7 : after 9 w6 [k7, e1, e2] = [event1, event2] := by
    have none : attempts 9 w6.wire = [] := by rw [wire6]; rfl
    rw [after, none]; rfl
  have reader7 : Reader registry limit encode w7 2 [item1, event1, event2] := by
    have next := Reader.connect reader6 opens7 (by simp) (by intro m h; cases h; rfl) .refl traffic7
      (by rw [written7]; exact List.prefix_refl _) read7
    change Reader registry limit encode w7 (0 + (events (after 9 w6 [k7, e1, e2])).length)
      ([item1] ++ after 9 w6 [k7, e1, e2]) at next
    rw [fresh7] at next
    exact next
  have rowPage : pageActions "a" (cuts "a") p = [.page ⟨2, 2, true⟩ new] := by
    have here : (Pages.project new).id = "a" := ids
    simp [pageActions, single, here, cuts]
  have pairs : Pairs "a" w7.ops (actions old new) := by
    rw [ops7]
    have last : Pairs "a" [.published cuts map (.Bell "a")]
        [.event map (.Bell "a")] :=
      .event .nil cuts map (.Bell "a")
    have chain := Pairs.page (Pairs.summary (Pairs.page (Pairs.page last cuts p) cuts p) (cut := cuts)
      (choice old new) rfl rfl) cuts p
    rw [rowPage] at chain
    exact chain
  obtain ⟨src, sameHistory, idEq, trace⟩ := traced old new first second made single
  have ordered := OrderState.reader trace reader7 (by rw [idEq]; exact pairs)
  rw [sameHistory, idEq] at ordered
  have pageRow (i : Entry) (o l) (eq : i = ⟨cuts, .subscribe (Refresh.read "live" (Journal.replyFor o l p .page))⟩) :
      observations "a" [i] = [rowOf true 2] := by
    subst i
    have here : ((history 2).view false).id = "a" := rfl
    simp [observations, V2.Summary.observe, Refresh.read, Journal.replyFor, single, here, cuts, rowOf, second]
  have changedRow : observations "a" [event1] = [rowOf false 2] := by
    have here : ((history 2).view false).id = "a" := rfl
    simp [observations, event1, eventEntry, V2.Summary.observe, V2.Refresh.change, V2.Refresh.mutation,
      Publication.project, here, cuts, rowOf, second]
  have listRow : observations "a" [item3] = [rowOf true 2] := by
    have here : ((history 2).view false).id = "a" := rfl
    simp [observations, item3, listEntry, V2.Summary.observe, V2.Refresh.listed, Pages.page, single, here,
      cuts, rowOf, second]
  have bellRow : observations "a" [event2] = [] := rfl
  have seenRows : observations "a" [item1, event1, event2] = [rowOf true 2, rowOf false 2] := by
    rw [show [item1, event1, event2] = [item1] ++ ([event1] ++ [event2]) from rfl, observationsAppend,
      observationsAppend, pageRow item1 o1 l1 rfl, changedRow, bellRow]; rfl
  refine ⟨w7, _, reader7, pairs, ⟨src, sameHistory, idEq, trace⟩, ?_, ?_, seenRows, ordered, ?_⟩
  · rw [wire7, wire6]; rfl
  · rw [log7, log6, show [item1, event1, item3, item4, event2] = [item1] ++ ([event1] ++ ([item3] ++ ([item4] ++ [event2]))) from rfl]
    simp only [observationsAppend, pageRow item1 o1 l1 rfl, pageRow item4 o4 l4 rfl, changedRow, listRow, bellRow]
    rfl
  · have here : ((Pages.full (parked "a")).view false).id = "a" := rfl
    have stale : V2.Summary.observe "a" 2 (.event (V2.Refresh.change ⟨1, .sessionChanged (Pages.project old)⟩)) =
        [rowOf false 1] := by
      simp [V2.Summary.observe, V2.Refresh.change, V2.Refresh.mutation, here, rowOf, first, history]
    rw [stale]
    rintro ⟨i, _, _, pageAt, _, j, le, bound, _, value, _⟩
    have one : i = 2 := pageAt rfl
    have : j = 2 := Nat.le_antisymm bound (one ▸ le)
    subst j
    exact absurd (congrArg V2.Session.label value) (by decide)

end Example
end SummaryQueue
