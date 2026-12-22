import RefreshBudget
import V2.Summary

open Aeneas Aeneas.Std Result V2.Writer entry.journal

namespace SummaryQueue

abbrev Cut := String → Nat

structure Entry where
  cut : Cut
  step : V2.Refresh.Step

def Entry.isEvent (e : Entry) : Bool := (V2.Refresh.sequence e.step).isSome

def events (xs : List Entry) := xs.filter Entry.isEvent

def observations (id : String) (xs : List Entry) : List V2.Summary.Observation :=
  xs.flatMap fun e => V2.Summary.observe id (e.cut id) e.step

inductive Sent where
  | control (call : Call)
  | page (id : Std.I64) (body : entry.proto.message.Page)

structure Packet where
  call : Sent
  bytes : List UInt8
  shown : Option Entry

structure Peer where
  control : Writer
  pager : entry.pages.Writer
  active : Bool

inductive Op where
  | published (cut : Cut) (map : publication.Slots publication.runner.Entry) (e : entry.proto.message.Event)
  | suppressed (map : publication.Slots publication.runner.Entry) (e : entry.proto.message.Event)
  | page (cut : Cut) (body : entry.proto.message.Page)

structure World where
  state : State
  subscribers : Journal.Subscribers
  peers : Std.U64 → Peer
  frames : List Journal.Frame
  log : List Entry
  ops : List Op
  wire : List (Delta Packet)

def eventEntry (cut : Cut) (n : entry.proto.message.Numbered) : Entry :=
  ⟨cut, .event (V2.Refresh.change ⟨n.seq.val, Publication.project n.event⟩)⟩

def eventPacket (f : Journal.Frame) (e : Entry) : Packet :=
  ⟨.control (.Send f), WriterProof.bytes f, some e⟩

def rows (epoch : String) (cut : Cut) : Call → Option Entry
  | .Reply _ sub => if sub.sessions.isSome then some ⟨cut, .subscribe (Refresh.read epoch sub)⟩ else none
  | _ => none

def fits (limit : Nat) (body : Option V2.Json) : Bool := body.any fun b => decide (b.bytes ≤ limit)

def replyPacket (epoch : String) (limit : Nat) (cut : Cut) (c : Call) (bytes : List UInt8) : Packet :=
  ⟨.control c, bytes, if fits limit (Budget.replyJson c) then rows epoch cut c else none⟩

def listBody (id : Std.I64) (p : entry.proto.message.Page) : V2.Json :=
  V2.Payload.replyObject id.val (V2.Payload.pageObject V2.Payload.sessionObject (Pages.page p))

def listPacket (limit : Nat) (id : Std.I64) (p : entry.proto.message.Page) (e : Entry)
    (bytes : List UInt8) : Packet :=
  ⟨.page id p, bytes, if fits limit (some (listBody id p)) then some e else none⟩

def grant (key : Nat) : Nat → List Packet → List (Delta Packet)
  | _, [] => []
  | 0, p :: _ => [⟨key, p, false⟩]
  | n + 1, p :: ps => ⟨key, p, true⟩ :: grant key n ps

def World.replay (w : World) : V2.Journal.Decision → List Packet
  | .resume after => List.zipWith eventPacket (w.frames.drop after) ((events w.log).drop after)
  | _ => []

def World.update (w : World) (key : Std.U64) (peer : Peer) : Std.U64 → Peer :=
  fun k => if k = key then peer else w.peers k

def World.published (w : World) (encode : Publication.Encoder) (cut : Cut)
    (m : publication.Slots publication.runner.Entry)
    (n : entry.proto.message.Numbered) (t : State) (next : Journal.Subscribers) : World :=
  let f := encode .Event 0#u32 n
  let item := eventEntry cut n
  { w with
    state := t, subscribers := next, frames := w.frames ++ [f], log := w.log ++ [item]
    ops := w.ops ++ [.published cut m n.event]
    wire := w.wire ++ w.subscribers.val.map fun x =>
      ⟨x.id.val, eventPacket f item, Publication.accepts x⟩ }

def World.answered (w : World) (r : Registry) (limit : Nat) (cut : Cut) (key : Std.U64)
    (p : entry.proto.message.SubscribeParams) (page : entry.proto.message.Page) (tokens : Nat) (c : Call) (bytes : List UInt8)
    (accepted : Bool) (last : Writer) (flag : Bool) (next : Journal.Subscribers) : World :=
  { w with
    subscribers := next
    peers := w.update key { w.peers key with control := last, active := flag }
    log := w.log ++ (rows r.incarnation cut c).toList
    ops := w.ops ++ (if Journal.decision r w.frames (w.peers key).active p = .page then [.page cut page] else [])
    wire := w.wire ++ ⟨key.val, replyPacket r.incarnation limit cut c bytes, accepted⟩ ::
      grant key.val tokens (w.replay (Journal.decision r w.frames (w.peers key).active p)) }

def listEntry (r : Registry) (frames : List Journal.Frame) (cut : Cut) (after : Option String)
    (p : entry.proto.message.Page) : Entry :=
  ⟨cut, .list (V2.Refresh.listed after (Journal.publicationCut r.config.limits frames) (Pages.page p))⟩

def World.paged (w : World) (r : Registry) (limit : Nat) (cut : Cut) (key : Std.U64) (id : Std.I64)
    (after : Option String) (p : entry.proto.message.Page) (bytes : List UInt8) (accepted : Bool)
    (last : entry.pages.Writer) : World :=
  let item := listEntry r w.frames cut after p
  { w with
    peers := w.update key { w.peers key with pager := last }
    log := w.log ++ [item]
    ops := w.ops ++ [.page cut p]
    wire := w.wire ++ [⟨key.val, listPacket limit id p item bytes, accepted⟩] }

structure Room (r : Registry) (encode : Publication.Encoder) (w : World)
    (e : entry.proto.message.Event) : Prop where
  sequence : w.frames.length < Std.U64.max
  bytes : 2 * r.config.limits.max_frame.val ≤ Std.U64.max
  slots : r.config.limits.events.val < Std.Usize.max
  frame : ∀ n : Std.U64, n.val = w.frames.length + 1 →
    2 * r.config.limits.max_frame.val + (encode .Event 0#u32 ⟨n, e⟩).val.length ≤ Std.Usize.max

def Paged (view : entry.pages.Registry) (p : entry.proto.message.Page) : Prop :=
  view.page_of view.state none = ok p

def Listed (view : entry.pages.Registry) (w : entry.pages.Writer) (id : Std.I64)
    (after : Option String) (p : entry.proto.message.Page) (last : entry.pages.Writer) : Prop :=
  entry.pages.dispatch view w id (.List ⟨after⟩) = ok (.Ok (), last) ∧
    last.trace.items = w.trace.items ++ [.Page id p]

inductive Step (r : Registry) (limit : Nat) (encode : Publication.Encoder) : World → World → Prop
  | publish {w : World} {m e receipt t next} (cut : Cut) (room : Room r encode w e)
      (call : Publication.publish r m encode w.state w.subscribers e = ok (some receipt, t, next)) :
      Step r limit encode w (w.published encode cut m receipt.envelope t next)
  | suppressed {w : World} {m e t next}
      (call : Publication.publish r m encode w.state w.subscribers e = ok (none, t, next)) :
      Step r limit encode w { w with state := t, subscribers := next, ops := w.ops ++ [.suppressed m e] }
  | subscribe {w : World} {key : Std.U64} {id p view page last flag next c bytes}
      (cut : Cut) (accepted : Bool) (tokens : alloc.collections.vec_deque.VecDeque Unit alloc.alloc.Global)
      (sequence : w.frames.length < Std.U64.max) (room : w.subscribers.val.length < Std.Usize.max)
      (paged : Journal.decision r w.frames (w.peers key).active p = .page → Paged view page)
      (call : request r { (w.peers key).control with remaining := tokens } id p (w.peers key).active
        w.state page w.subscribers = ok (last, flag, next))
      (first : last.trace.items[(w.peers key).control.trace.items.length]? = some c)
      (packet : Budget.MatchesSelection limit c bytes) :
      Step r limit encode w
        (w.answered r limit cut key p page tokens.items.length c bytes accepted last flag next)
  | list {w : World} {key : Std.U64} {id view after page last bytes}
      (cut : Cut) (accepted : Bool)
      (call : Listed view (w.peers key).pager id after page last)
      (packet : Budget.frame (Budget.selectedKind limit (listBody id page))
        (Budget.selectedJson limit id.val (listBody id page)) bytes) :
      Step r limit encode w (w.paged r limit cut key id after page bytes accepted last)

inductive Steps (r : Registry) (limit : Nat) (encode : Publication.Encoder) : World → World → Prop
  | refl {w} : Steps r limit encode w w
  | tail {a b c} (prior : Steps r limit encode a b) (step : Step r limit encode b c) :
      Steps r limit encode a c

structure Initial (w : World) : Prop where
  state : init = ok w.state
  subscribers : w.subscribers.val = []
  peers : ∀ k, (w.peers k).control.id = k ∧ (w.peers k).active = false
  frames : w.frames = []
  log : w.log = []
  ops : w.ops = []
  wire : w.wire = []

def Reach (r : Registry) (limit : Nat) (encode : Publication.Encoder) (w : World) : Prop :=
  ∃ a, Initial a ∧ Steps r limit encode a w

def attempts (key : Nat) (ds : List (Delta Packet)) := ds.filter fun d => decide (d.writer = key)

def slot (key : Std.U64) (ws : List Writer) := ws.filter fun x => decide (x.id = key)

def visible (xs : List (Option Entry)) : List Entry := xs.flatMap Option.toList

def shown (ps : List Packet) : List Entry := visible (ps.map Packet.shown)

def Applied (log : List Entry) (cursor : Nat) (seen : List Entry) : Prop :=
  ∃ a b, log = a ++ b ∧ (events a).length = cursor ∧ seen.Sublist a

def Encodes (encode : Publication.Encoder) (e : Entry) (f : Journal.Frame) : Prop :=
  ∃ n : entry.proto.message.Numbered, e = eventEntry e.cut n ∧ f = encode .Event 0#u32 n

structure Good (r : Registry) (encode : Publication.Encoder) (w : World) : Prop where
  journal : ∃ d, Journal.Valid r.config.limits w.frames d w.state
  encoded : List.Forall₂ (Encodes encode) (events w.log) w.frames
  numbered : (events w.log).filterMap (V2.Refresh.sequence ·.step) = List.range' 1 w.frames.length
  identity : ∀ k, (w.peers k).control.id = k
  single : ∀ k, (slot k w.subscribers.val).length ≤ 1
  inactive : ∀ k, (w.peers k).active = false → slot k w.subscribers.val = []

inductive Covers : List Entry → List (Option Entry) → Prop
  | nil : Covers [] []
  | skip {post tail} (prior : Covers post tail) (e : Entry) (quiet : e.isEvent = false) :
      Covers (post ++ [e]) tail
  | hide {post tail} (prior : Covers post tail) : Covers post (tail ++ [none])
  | show {post tail} (prior : Covers post tail) (e : Entry) : Covers (post ++ [e]) (tail ++ [some e])

@[simp] theorem visibleAppend (xs ys : List (Option Entry)) :
    visible (xs ++ ys) = visible xs ++ visible ys := by simp [visible]

@[simp] theorem visibleNone : visible [none] = [] := rfl
@[simp] theorem visibleSome (e : Entry) : visible [some e] = [e] := rfl

@[simp] theorem eventsAppend (xs ys : List Entry) : events (xs ++ ys) = events xs ++ events ys := by
  simp [events]

theorem Covers.all {post tail} (h : Covers post tail) :
    (visible tail).Sublist post ∧ events (visible tail) = events post := by
  induction h with
  | nil => exact ⟨.slnil, rfl⟩
  | @skip post tail _ e quiet ih =>
    exact ⟨ih.1.trans (List.sublist_append_left ..), by simp [ih.2, show events [e] = [] by simp [events, quiet]]⟩
  | hide _ ih => simpa using ih
  | «show» _ e ih => exact ⟨by simpa using ih.1.append (List.Sublist.refl [e]), by simp [ih.2]⟩

theorem Covers.before {post tail} (h : Covers post tail) {p} (pre : p <+: tail) :
    ∃ a b, post = a ++ b ∧ (visible p).Sublist a ∧ events (visible p) = events a := by
  induction h generalizing p with
  | nil =>
    obtain rfl := List.prefix_nil.mp pre
    exact ⟨[], [], rfl, .slnil, rfl⟩
  | @skip post tail _ e quiet ih =>
    obtain ⟨a, b, eq, sub, same⟩ := ih pre
    exact ⟨a, b ++ [e], by simp [eq], sub, same⟩
  | @hide post tail prior ih =>
    rcases List.prefix_concat_iff.mp pre with rfl | short
    · obtain ⟨a, b, eq, sub, same⟩ := ih (List.prefix_refl _)
      exact ⟨a, b, eq, by simpa using sub, by simpa using same⟩
    · exact ih short
  | @«show» post tail prior e ih =>
    rcases List.prefix_concat_iff.mp pre with rfl | short
    · obtain ⟨sub, same⟩ := (Covers.show prior e).all
      exact ⟨post ++ [e], [], by simp, sub, same⟩
    · obtain ⟨a, b, eq, sub, same⟩ := ih short
      exact ⟨a, b ++ [e], by simp [eq], sub, same⟩

theorem Covers.replay {post tail} (h : Covers post tail) (more : List Entry) :
    Covers (post ++ more) (tail ++ (events more).map some) := by
  induction more using List.reverseRecOn with
  | nil => simpa [events] using h
  | append_singleton xs x ih =>
    rw [← List.append_assoc]
    cases q : x.isEvent with
    | false => simpa [events, q] using ih.skip x q
    | true => simpa [events, q, ← List.append_assoc] using ih.show x

theorem split (xs : List Entry) (n : Nat) (within : n ≤ (events xs).length) :
    ∃ a b, xs = a ++ b ∧ events a = (events xs).take n ∧ events b = (events xs).drop n := by
  induction xs generalizing n with
  | nil => exact ⟨[], [], rfl, by simp [events], by simp [events]⟩
  | cons x xs ih =>
    cases q : x.isEvent with
    | false =>
      obtain ⟨a, b, eq, l, r⟩ := ih n (by simpa [events, q] using within)
      exact ⟨x :: a, b, by simp [eq], by simpa [events, q] using l, by simpa [events, q] using r⟩
    | true =>
      cases n with
      | zero => exact ⟨[], x :: xs, rfl, by simp [events], by simp⟩
      | succ n =>
        obtain ⟨a, b, eq, l, r⟩ := ih n (by simpa [events, q] using within)
        exact ⟨x :: a, b, by simp [eq], by simpa [events, q] using l, by simpa [events, q] using r⟩

theorem Applied.grow {log c seen} (h : Applied log c seen) (more : List Entry) :
    Applied (log ++ more) c seen := by
  obtain ⟨a, b, eq, count, sub⟩ := h
  exact ⟨a, b ++ more, by simp [eq], count, sub⟩

theorem Applied.sublist {log c seen} (h : Applied log c seen) : seen.Sublist log := by
  obtain ⟨a, b, rfl, _, sub⟩ := h
  exact sub.trans (List.sublist_append_left ..)

theorem observationsSublist {xs ys : List Entry} (h : xs.Sublist ys) (id : String) :
    (observations id xs).Sublist (observations id ys) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => exact ih.trans (List.sublist_append_right ..)
  | cons_cons a _ ih => exact ih.append_left _

theorem Applied.follows {log c seen history id} (h : Applied log c seen)
    (server : V2.Summary.Follows history 0 (observations id log)) :
    V2.Summary.Follows history 0 (observations id seen) :=
  V2.Summary.restrict server (observationsSublist h.sublist id)

theorem published {r : Registry} {m encode s ws e receipt t next} {xs : List Journal.Frame} {d}
    (valid : Journal.Valid r.config.limits xs d s)
    (sequence : xs.length < Std.U64.max)
    (bytes : 2 * r.config.limits.max_frame.val ≤ Std.U64.max)
    (slots : r.config.limits.events.val < Std.Usize.max)
    (room : ∀ n : Std.U64, n.val = xs.length + 1 →
      2 * r.config.limits.max_frame.val + (encode .Event 0#u32 ⟨n, e⟩).val.length ≤ Std.Usize.max)
    (call : Publication.publish r m encode s ws e = ok (some receipt, t, next)) :
    let f := encode .Event 0#u32 receipt.envelope
    receipt.envelope.event = e ∧ receipt.envelope.seq.val = xs.length + 1 ∧
    receipt.attempts = ws.val.map (Publication.sent f) ∧
    (∃ k, Journal.Valid r.config.limits (xs ++ [f]) k t) ∧
    next.val = (V2.Publication.survivors Publication.accepts ws.val).map (Publication.sent f) := by
  by_cases allowed : V2.Publication.allow (Publication.visible m) (Publication.project e)
  · obtain ⟨n, hn, t', k, next', run, post, _, kept⟩ :=
      Publication.commit valid m encode ws e allowed sequence bytes slots room
    rw [run] at call
    obtain ⟨a, rfl, rfl⟩ := (Prod.mk.inj (ok_injective call)).imp_right Prod.mk.inj
    obtain rfl := Option.some.inj a
    exact ⟨rfl, hn, rfl, ⟨k, post⟩, kept⟩
  · exfalso
    obtain ⟨_, n, _, _, stamped⟩ := Publication.envelope ⟨m, s.seq⟩ e (by
      have := valid.seq; simp; scalar_tac)
    simp [V2.Publication.offer, allowed] at stamped
    simp [Publication.publish, stamped] at call

theorem silent {r : Registry} {m encode s ws e t next}
    (call : Publication.publish r m encode s ws e = ok (none, t, next)) : t = s ∧ next = ws := by
  obtain ⟨⟨out, after⟩, _, call⟩ := success.mp call
  cases out with
  | none =>
    simp at call
    exact ⟨call.1.symm, call.2.symm⟩
  | some v =>
    obtain ⟨_, _, call⟩ := success.mp call
    obtain ⟨_, _, call⟩ := success.mp call
    simp at call

theorem called {r : Registry} {xs d s} (valid : Journal.Valid r.config.limits xs d s)
    (sequence : xs.length < Std.U64.max) {x id p active page} {ws : Journal.Subscribers}
    (room : ws.val.length < Std.Usize.max) {last flag next}
    (call : request r x id p active s page ws = ok (last, flag, next)) :
    ∃ o l : Std.U64, l.val = xs.length ∧
      let choice := Journal.decision r xs active p
      let due := choice.replay xs
      let install := choice.install active (Journal.complete x due)
      last.id = x.id ∧
      last.trace.items = x.trace.items ++ Journal.firstCall id p active o l page choice ::
        (due.take (x.remaining.items.length + 1)).map Call.Send ∧
      flag = (active || install) ∧ next.val = ws.val ++ (if install then [last] else []) := by
  obtain ⟨o, l, _, latest, next', run, saved⟩ := Journal.dispatch valid sequence x id p active page ws room
  rw [run] at call
  obtain ⟨rfl, rfl, rfl⟩ := (Prod.mk.inj (ok_injective call)).imp_right Prod.mk.inj
  exact ⟨o, l, latest, rfl, by simp [Journal.attempts], rfl, saved⟩

theorem rowsCall (epoch : String) (cut : Cut) (id : Std.I64) (p : entry.proto.message.SubscribeParams)
    (active : Bool) (o l : Std.U64) (page : entry.proto.message.Page) (choice : V2.Journal.Decision) :
    rows epoch cut (Journal.firstCall id p active o l page choice) =
      if choice = .page then
        some ⟨cut, .subscribe (Refresh.read epoch (Journal.replyFor o l page .page))⟩ else none := by
  cases choice <;> simp [rows, Journal.firstCall, Journal.replyFor]

theorem rowsQuiet {epoch cut c e} (h : rows epoch cut c = some e) : e.isEvent = false := by
  cases c <;> simp [rows] at h
  obtain ⟨_, rfl⟩ := h
  rfl

theorem grantValues (key n : Nat) (ps : List Packet) :
    (grant key n ps).map Delta.value = ps.take (n + 1) := by
  induction ps generalizing n with
  | nil => simp [grant]
  | cons p ps ih => cases n <;> simp [grant, ih]

theorem grantWriter {key n : Nat} {ps : List Packet} : ∀ d ∈ grant key n ps, d.writer = key := by
  induction ps generalizing n with
  | nil => simp [grant]
  | cons p ps ih =>
    cases n with
    | zero => simp [grant]
    | succ n =>
      intro d h
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      · exact ih d h

theorem grantSplit (key n : Nat) (ps : List Packet) :
    if ps.length ≤ n then grant key n ps = ps.map (⟨key, ·, true⟩)
    else ∃ p, grant key n ps = (ps.take n).map (⟨key, ·, true⟩) ++ [⟨key, p, false⟩] := by
  induction ps generalizing n with
  | nil => simp [grant]
  | cons p ps ih =>
    cases n with
    | zero => simp [grant]
    | succ n =>
      have h := ih n
      by_cases le : ps.length ≤ n
      · simp only [le, ↓reduceIte] at h
        simp [grant, le, h]
      · simp only [le, ↓reduceIte] at h
        obtain ⟨q, h⟩ := h
        simp [grant, le, h]

theorem Good.sizes {r encode w} (good : Good r encode w) : (events w.log).length = w.frames.length :=
  good.encoded.length_eq

theorem replayShown {encode : Publication.Encoder} {es : List Entry} {fs : List Journal.Frame}
    (h : List.Forall₂ (Encodes encode) es fs) :
    (List.zipWith eventPacket fs es).map Packet.shown = es.map some ∧
    (List.zipWith eventPacket fs es).map Packet.call = fs.map (fun f => .control (.Send f)) := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [eventPacket, ih]

theorem offered {r encode w} (good : Good r encode w) {key id p page last flag next c bytes}
    (limit : Nat) (cut : Cut) (accepted : Bool)
    {tokens : alloc.collections.vec_deque.VecDeque Unit alloc.alloc.Global}
    (sequence : w.frames.length < Std.U64.max) (room : w.subscribers.val.length < Std.Usize.max)
    (call : request r { (w.peers key).control with remaining := tokens } id p (w.peers key).active
      w.state page w.subscribers = ok (last, flag, next))
    (first : last.trace.items[(w.peers key).control.trace.items.length]? = some c) :
    ∃ ds, (w.answered r limit cut key p page tokens.items.length c bytes accepted last flag next).wire = w.wire ++ ds ∧
      last.trace.items.map Sent.control = (w.peers key).control.trace.items.map Sent.control ++ ds.map (·.value.call) ∧
      ∀ d ∈ ds, d.writer = last.id.val := by
  obtain ⟨_, valid⟩ := good.journal
  obtain ⟨o, l, _, key', trace, _⟩ := called valid sequence room call
  have head : c = Journal.firstCall id p (w.peers key).active o l page
      (Journal.decision r w.frames (w.peers key).active p) := by
    rw [trace] at first
    simpa using first.symm
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [trace, head]
    have calls : ∀ n ps, (grant key.val n ps).map (·.value.call) = (ps.map Packet.call).take (n + 1) := by
      intro n ps
      rw [← List.map_take, ← grantValues key.val, List.map_map]; rfl
    simp only [List.map_append, List.map_cons, calls, replyPacket]
    congr 2
    cases Journal.decision r w.frames (w.peers key).active p <;>
      simp only [World.replay, V2.Journal.Decision.replay, List.map_nil, List.take_nil]
    rename_i after
    have aligned := List.forall₂_drop after good.encoded
    rw [(replayShown aligned).2]
    simp [List.map_take, Function.comp_def]
  · have identity : last.id = key := key'.trans (good.identity key)
    rw [identity]
    intro d h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact grantWriter d h

theorem keyVal {a b : Std.U64} : a.val = b.val ↔ a = b :=
  ⟨UScalar.eq_of_val_eq, congrArg _⟩

theorem slotSent (k : Std.U64) (f : Journal.Frame) (ws : List Writer) :
    slot k ((V2.Publication.survivors Publication.accepts ws).map (Publication.sent f)) =
      ((slot k ws).filter Publication.accepts).map (Publication.sent f) := by
  simp only [slot, V2.Publication.survivors, List.filter_map, List.filter_filter, Bool.and_comm]
  rfl

theorem slotAppend (k : Std.U64) (xs ys : List Writer) : slot k (xs ++ ys) = slot k xs ++ slot k ys := by
  simp [slot]

theorem attemptsAppend (k : Nat) (xs ys : List (Delta Packet)) :
    attempts k (xs ++ ys) = attempts k xs ++ attempts k ys := by simp [attempts]

theorem attemptsHere {k : Nat} {ds : List (Delta Packet)} (same : ∀ d ∈ ds, d.writer = k) :
    attempts k ds = ds := List.filter_eq_self.mpr (by simpa using same)

theorem attemptsElsewhere {k key : Nat} {ds : List (Delta Packet)} (same : ∀ d ∈ ds, d.writer = key)
    (other : k ≠ key) : attempts k ds = [] := by
  refine List.filter_eq_nil_iff.mpr fun d h => ?_
  rw [same d h]
  simpa using other.symm

theorem attemptsLive (k : Std.U64) (p : Packet) (ws : List Writer) :
    attempts k.val (ws.map fun x => ⟨x.id.val, p, Publication.accepts x⟩) =
      (slot k ws).map fun x => ⟨k.val, p, Publication.accepts x⟩ := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    simp only [attempts, slot] at ih ⊢
    by_cases same : x.id = k
    · subst same; simp [ih]
    · have different : x.id.val ≠ k.val := fun h => same (keyVal.mp h)
      simp [same, different, ih]

theorem updateSame (w : World) (key : Std.U64) (p : Peer) : w.update key p key = p := by simp [World.update]

theorem updateOther (w : World) {k key : Std.U64} (p : Peer) (h : k ≠ key) :
    w.update key p k = w.peers k := by simp [World.update, h]

theorem oneFrame {r encode} {w : World} (good : Good r encode w) {n : entry.proto.message.Numbered}
    (cut : Cut) (number : n.seq.val = w.frames.length + 1) :
    List.Forall₂ (Encodes encode) (events (w.log ++ [eventEntry cut n])) (w.frames ++ [encode .Event 0#u32 n]) ∧
    (events (w.log ++ [eventEntry cut n])).filterMap (V2.Refresh.sequence ·.step) =
      List.range' 1 (w.frames ++ [encode .Event 0#u32 n]).length := by
  have single : events [eventEntry cut n] = [eventEntry cut n] := rfl
  rw [eventsAppend, single]
  constructor
  · exact List.rel_append good.encoded (.cons ⟨n, rfl, rfl⟩ .nil)
  · rw [List.filterMap_append, good.numbered, List.length_append, List.length_singleton, List.range'_concat]
    simp [eventEntry, V2.Refresh.sequence, V2.Refresh.change, number, Nat.add_comm]

theorem quietEntries {w : World} {ls : List Entry}
    (quiet : ∀ e ∈ ls, e.isEvent = false) : events (w.log ++ ls) = events w.log := by
  rw [eventsAppend, show events ls = [] from List.filter_eq_nil_iff.mpr (by simpa using quiet), List.append_nil]

variable {r : Registry} {limit : Nat} {encode : Publication.Encoder}

theorem Good.initial {w : World} (h : Initial w) : Good r encode w := by
  obtain ⟨state, subscribers, peers, frames, log, _, _⟩ := h
  obtain ⟨s, start, valid⟩ := Journal.initial r.config.limits
  rw [state] at start
  obtain rfl := ok_injective start
  exact ⟨⟨0, frames ▸ valid⟩, by simp [frames, log, events], by simp [frames, log, events],
    fun k => (peers k).1, fun k => by simp [subscribers, slot], fun k _ => by simp [subscribers, slot]⟩

theorem installIdle {active complete : Bool} {d : V2.Journal.Decision}
    (h : d.install active complete = true) : active = false := by
  cases d <;> simp_all [V2.Journal.Decision.install]

theorem Good.step {a b : World} (good : Good r encode a) (step : Step r limit encode a b) :
    Good r encode b := by
  obtain ⟨d, valid⟩ := good.journal
  cases step with
  | publish cut room call =>
    obtain ⟨_, number, _, post, kept⟩ :=
      published valid room.sequence room.bytes room.slots room.frame call
    obtain ⟨encoded, numbered⟩ := oneFrame good cut number
    refine ⟨post, encoded, numbered, good.identity, ?_, ?_⟩ <;> intro k <;>
      simp only [World.published, kept, slotSent]
    · rw [List.length_map]
      exact (List.length_filter_le ..).trans (good.single k)
    · intro idle
      rw [good.inactive k idle]; rfl
  | suppressed call =>
    obtain ⟨rfl, rfl⟩ := silent call
    exact ⟨good.journal, good.encoded, good.numbered, good.identity, good.single, good.inactive⟩
  | @subscribe key id p view page last flag next c bytes cut accepted tokens sequence room paged call first packet =>
    obtain ⟨o, l, _, same, _, active, saved⟩ := called valid sequence room call
    have identity : last.id = key := same.trans (good.identity key)
    have still : events (a.log ++ (rows r.incarnation cut c).toList) = events a.log :=
      quietEntries fun e h => rowsQuiet (Option.mem_toList.mp h)
    refine ⟨good.journal, by simpa only [World.answered, still] using good.encoded,
      by simpa only [World.answered, still] using good.numbered, ?_, ?_, ?_⟩ <;> intro k <;>
      by_cases here : k = key
    · subst here; simpa [World.answered, updateSame] using identity
    · simpa [World.answered, updateOther _ _ here] using good.identity k
    · subst here
      simp only [World.answered, saved, slotAppend]
      have one := good.single k
      split
      next installed =>
        rw [good.inactive k (installIdle installed)]
        simp [slot, identity]
      next => simpa [slot] using one
    · simp only [World.answered, saved, slotAppend]
      split <;> simp [slot, identity, Ne.symm here] <;> exact good.single k
    · subst here
      intro idle
      simp only [World.answered, updateSame, active] at idle
      simp only [Bool.or_eq_false_iff] at idle
      simp [World.answered, saved, idle.2, good.inactive k idle.1]
    · intro idle
      simp only [World.answered, updateOther _ _ here] at idle
      simp only [World.answered, saved, slotAppend, good.inactive k idle]
      split <;> simp [slot, identity, Ne.symm here]
  | @list key id view after page last bytes cut accepted call packet =>
    have still : events (a.log ++ [listEntry r a.frames cut after page]) = events a.log :=
      quietEntries (by simp [listEntry, Entry.isEvent, V2.Refresh.sequence])
    refine ⟨good.journal, by simpa only [World.paged, still] using good.encoded,
      by simpa only [World.paged, still] using good.numbered, ?_, good.single, ?_⟩ <;> intro k <;>
      by_cases here : k = key
    · subst here; simpa [World.paged, updateSame] using good.identity k
    · simpa [World.paged, updateOther _ _ here] using good.identity k
    · subst here
      simpa [World.paged, updateSame] using good.inactive k
    · simpa [World.paged, updateOther _ _ here] using good.inactive k

theorem Good.steps {a b : World} (good : Good r encode a) (steps : Steps r limit encode a b) :
    Good r encode b := by
  induction steps with
  | refl => exact good
  | tail _ step ih => exact ih.step step

theorem Reach.good {w : World} (h : Reach r limit encode w) : Good r encode w := by
  obtain ⟨_, start, steps⟩ := h
  exact (Good.initial start).steps steps

def Stream (k : Std.U64) (early : List (Delta Packet)) (pre : List Entry) (w : World) : Prop :=
  ∃ post tail, Covers post (tail.map (·.value.shown)) ∧
    ((w.log = pre ++ post ∧ attempts k.val w.wire = early ++ tail ∧ (w.peers k).active = true ∧
        ∃ x, slot k w.subscribers.val = [x]) ∨
      ∃ rest d more, w.log = pre ++ post ++ rest ∧
        attempts k.val w.wire = early ++ tail ++ d :: more ∧ d.accepted = false)

theorem extends_ {a b : World} (step : Step r limit encode a b) :
    ∃ ls ds, b.log = a.log ++ ls ∧ b.wire = a.wire ++ ds := by
  cases step with
  | suppressed => exact ⟨[], [], by simp, by simp⟩
  | _ => exact ⟨_, _, rfl, rfl⟩

theorem Stream.step {k early pre} {a b : World} (good : Good r encode a)
    (stream : Stream k early pre a) (step : Step r limit encode a b) : Stream k early pre b := by
  obtain ⟨post, tail, covers, ⟨log, wire, active, x, sole⟩ | ⟨rest, d, more, log, wire, refused⟩⟩ := stream
  · obtain ⟨_, valid⟩ := good.journal
    cases step with
    | @publish m e receipt t next cut room call =>
      obtain ⟨_, _, _, _, kept⟩ :=
        published valid room.sequence room.bytes room.slots room.frame call
      let item := eventEntry cut receipt.envelope
      let sent : Delta Packet :=
        ⟨k.val, eventPacket (encode .Event 0#u32 receipt.envelope) item, Publication.accepts x⟩
      have added : attempts k.val (a.published encode cut m receipt.envelope t next).wire = early ++ tail ++ [sent] := by
        simp only [World.published, attemptsAppend, attemptsLive, wire, sole]
        rfl
      cases ok : Publication.accepts x with
      | true =>
        refine ⟨post ++ [item], tail ++ [sent], ?_, .inl ⟨by simp [World.published, log, item], by simp [added], active, ?_⟩⟩
        · simpa [sent, eventPacket] using covers.show item
        · refine ⟨Publication.sent (encode .Event 0#u32 receipt.envelope) x, ?_⟩
          simp only [World.published, kept, slotSent, sole]
          simp [ok]
      | false =>
        exact ⟨post, tail, covers, .inr ⟨[item], sent, [], by simp [World.published, log, item], by simp [added], ok⟩⟩
    | suppressed call =>
      obtain ⟨rfl, rfl⟩ := silent call
      exact ⟨post, tail, covers, .inl ⟨log, wire, active, x, sole⟩⟩
    | @subscribe key id p view page last flag next c bytes cut accepted tokens sequence room paged call first packet =>
      obtain ⟨o, l, _, same, trace, flagged, saved⟩ := called valid sequence room call
      have identity : last.id = key := same.trans (good.identity key)
      by_cases here : k = key
      · subst here
        have once := V2.Journal.once (Journal.publicationCut r.config.limits a.frames) r.incarnation
          (p.after.map (·.val)) p.incarnation
        have choice : Journal.decision r a.frames (a.peers k).active p =
            if p.after.map (·.val) = none ∧ p.incarnation = none then .page else .invalidRequest := by
          rw [active]; exact once.1
        have empty : a.replay (Journal.decision r a.frames (a.peers k).active p) = [] := by
          rw [choice]; split <;> rfl
        have unchanged : next.val = a.subscribers.val := by
          rw [saved, active]
          cases Journal.decision r a.frames true p <;> simp [V2.Journal.Decision.install]
        let sent : Delta Packet := ⟨k.val, replyPacket r.incarnation limit cut c bytes, accepted⟩
        have added : attempts k.val (a.answered r limit cut k p page tokens.items.length c bytes accepted last flag next).wire =
            early ++ tail ++ [sent] := by
          simp only [World.answered, empty, grant, attemptsAppend, wire]
          rw [attemptsHere (by simp)]
        have on : ((a.answered r limit cut k p page tokens.items.length c bytes accepted last flag next).peers k).active = true := by
          simp [World.answered, updateSame, flagged, active]
        have item : ∃ more, more = (rows r.incarnation cut c).toList ∧
            Covers (post ++ more) ((tail ++ [sent]).map (·.value.shown)) := by
          refine ⟨_, rfl, ?_⟩
          simp only [sent, replyPacket, List.map_append, List.map_cons, List.map_nil]
          cases row : rows r.incarnation cut c with
          | none => simpa using covers.hide
          | some e =>
            split
            · simpa using covers.show e
            · simpa using (covers.skip e (rowsQuiet row)).hide
        obtain ⟨more, rfl, item⟩ := item
        exact ⟨_, _, item, .inl ⟨by simp [World.answered, log], by simp [added], on,
          x, by simpa [World.answered, unchanged] using sole⟩⟩
      · have elsewhere : attempts k.val (a.answered r limit cut key p page tokens.items.length c bytes accepted last flag next).wire =
            early ++ tail := by
          simp only [World.answered, attemptsAppend, wire]
          rw [attemptsElsewhere (key := key.val) ?_ (fun h => here (keyVal.mp h)), List.append_nil]
          intro d h
          rcases List.mem_cons.mp h with rfl | h
          · rfl
          · exact grantWriter d h
        have on : ((a.answered r limit cut key p page tokens.items.length c bytes accepted last flag next).peers k).active = true := by
          simpa [World.answered, updateOther _ _ here] using active
        have sole' : slot k next.val = [x] := by
          rw [saved, slotAppend, sole]
          split <;> simp [slot, identity, Ne.symm here]
        cases row : rows r.incarnation cut c with
        | none => exact ⟨post, tail, covers, .inl ⟨by simp [World.answered, log, row], elsewhere, on, x, sole'⟩⟩
        | some e =>
          exact ⟨post ++ [e], tail, covers.skip e (rowsQuiet row),
            .inl ⟨by simp [World.answered, log, row], elsewhere, on, x, sole'⟩⟩
    | @list key id view after page last bytes cut accepted call packet =>
      let item := listEntry r a.frames cut after page
      have quiet : item.isEvent = false := rfl
      by_cases here : k = key
      · subst here
        let sent : Delta Packet := ⟨k.val, listPacket limit id page item bytes, accepted⟩
        refine ⟨post ++ [item], tail ++ [sent], ?_, .inl ⟨by simp [World.paged, log, item], ?_, ?_, x, sole⟩⟩
        · simp only [sent, listPacket, List.map_append, List.map_cons, List.map_nil]
          split
          · exact covers.show item
          · exact (covers.skip item quiet).hide
        · simp only [World.paged, attemptsAppend, wire]
          rw [attemptsHere (by simp), List.append_assoc]
        · simpa [World.paged, updateSame] using active
      · refine ⟨post ++ [item], tail, covers.skip item quiet, .inl ⟨by simp [World.paged, log, item], ?_, ?_, x, sole⟩⟩
        · simp only [World.paged, attemptsAppend, wire]
          rw [attemptsElsewhere (key := key.val) (by simp) (fun h => here (keyVal.mp h)), List.append_nil]
        · simpa [World.paged, updateOther _ _ here] using active
  · obtain ⟨ls, ds, grown, sent⟩ := extends_ step
    exact ⟨post, tail, covers, .inr ⟨rest ++ ls, d, more ++ attempts k.val ds, by simp [grown, log],
      by simp [sent, attemptsAppend, wire], refused⟩⟩

theorem Stream.steps {k early pre} {a b : World} (good : Good r encode a)
    (stream : Stream k early pre a) (steps : Steps r limit encode a b) : Stream k early pre b := by
  induction steps with
  | refl => exact stream
  | tail prior step ih => exact ih.step (good.steps prior) step

def Starts (log pre : List Entry) : V2.Journal.Decision → Prop
  | .invalidRequest => False
  | .resume after => ∃ rest, log = pre ++ rest ∧ (events pre).length = after
  | _ => pre = log

structure Opens (r : Registry) (limit : Nat) (encode : Publication.Encoder) (key : Std.U64)
    (choice : V2.Journal.Decision) (a b : World) : Prop where
  idle : (a.peers key).active = false
  step : ∃ (id : Std.I64) (p : entry.proto.message.SubscribeParams) (view : entry.pages.Registry)
      (page : entry.proto.message.Page) (last : Writer) (flag : Bool) (next : Journal.Subscribers)
      (c : Call) (bytes : List UInt8) (cut : Cut) (accepted : Bool)
      (tokens : alloc.collections.vec_deque.VecDeque Unit alloc.alloc.Global),
    choice = Journal.decision r a.frames false p ∧
    a.frames.length < Std.U64.max ∧ a.subscribers.val.length < Std.Usize.max ∧
    (choice = .page → Paged view page) ∧
    request r { (a.peers key).control with remaining := tokens } id p false
      a.state page a.subscribers = ok (last, flag, next) ∧
    last.trace.items[(a.peers key).control.trace.items.length]? = some c ∧
    Budget.MatchesSelection limit c bytes ∧
    b = a.answered r limit cut key p page tokens.items.length c bytes accepted last flag next

theorem Opens.isStep {key choice} {a b : World} (h : Opens r limit encode key choice a b) :
    Step r limit encode a b := by
  obtain ⟨idle, id, p, view, page, last, flag, next, c, bytes, cut, accepted, tokens, rfl,
    sequence, room, paged, call, first, packet, rfl⟩ := h
  rw [← idle] at paged call
  exact .subscribe cut accepted tokens sequence room paged call first packet

theorem Stream.opened {key choice pre} {a b : World} (good : Good r encode a)
    (opens : Opens r limit encode key choice a b) (starts : Starts a.log pre choice) :
    Stream key (attempts key.val a.wire) pre b := by
  obtain ⟨_, valid⟩ := good.journal
  obtain ⟨idle, id, p, view, page, last, flag, next, c, bytes, cut, accepted, tokens, choose,
    sequence, room, _, call, first, _, rfl⟩ := opens
  obtain ⟨o, l, _, same, trace, flagged, saved⟩ := called valid sequence room call
  have identity : last.id = key := same.trans (good.identity key)
  have head : c = Journal.firstCall id p false o l page choice := by
    rw [trace, ← choose] at first
    simpa using first.symm
  let sent : Delta Packet := ⟨key.val, replyPacket r.incarnation limit cut c bytes, accepted⟩
  have added : attempts key.val (a.answered r limit cut key p page tokens.items.length c bytes accepted last flag next).wire =
      attempts key.val a.wire ++ sent :: grant key.val tokens.items.length (a.replay choice) := by
    simp only [World.answered, attemptsAppend, idle, ← choose]
    rw [attemptsHere (k := key.val) (ds := _ :: _)]
    intro d h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact grantWriter d h
  have on (yes : choice.install false (Journal.complete
      { (a.peers key).control with remaining := tokens } (choice.replay a.frames)) = true) :
      ((a.answered r limit cut key p page tokens.items.length c bytes accepted last flag next).peers key).active = true ∧
      slot key (a.answered r limit cut key p page tokens.items.length c bytes accepted last flag next).subscribers.val = [last] := by
    rw [← choose] at flagged saved
    rw [yes] at flagged saved
    exact ⟨by simp [World.answered, updateSame, flagged], by
      simp only [World.answered, saved, slotAppend, good.inactive key idle]
      simp [slot, identity]⟩
  have shows := rowsCall r.incarnation cut id p false o l page choice
  rw [← head] at shows
  have log : (a.answered r limit cut key p page tokens.items.length c bytes accepted last flag next).log =
      a.log ++ (rows r.incarnation cut c).toList := rfl
  rw [shows] at log
  have hidden (no : choice ≠ .page) : sent.value.shown = none := by
    simp [sent, replyPacket, shows, no]
  cases choice with
  | invalidRequest => exact starts.elim
  | page =>
    obtain rfl := starts
    obtain ⟨active, sole⟩ := on (by simp [V2.Journal.Decision.install, V2.Journal.Decision.replay, Journal.complete])
    simp only [↓reduceIte, Option.toList_some] at log
    refine ⟨_, [sent], ?_, .inl ⟨log, by simp [added, World.replay, grant], active, last, sole⟩⟩
    simp only [sent, replyPacket, shows, List.map_cons, List.map_nil, ↓reduceIte]
    split
    · exact Covers.nil.show _
    · exact (Covers.nil.skip _ rfl).hide
  | gap =>
    obtain rfl := starts
    obtain ⟨active, sole⟩ := on (by simp [V2.Journal.Decision.install, V2.Journal.Decision.replay, Journal.complete])
    refine ⟨[], [sent], ?_, .inl ⟨by simpa using log, by simp [added, World.replay, grant], active, last, sole⟩⟩
    simp only [List.map_cons, List.map_nil, hidden (by simp)]
    exact Covers.nil.hide
  | resume after =>
    obtain ⟨rest, whole, count⟩ := starts
    simp at log
    have due : (events a.log).drop after = events rest := by
      rw [whole, eventsAppend, ← count, List.drop_left]
    have aligned := List.forall₂_drop after good.encoded
    rw [due] at aligned
    have packets : a.replay (.resume after) =
        List.zipWith eventPacket (a.frames.drop after) (events rest) := by
      simp only [World.replay, due]
    have size : (a.replay (.resume after)).length = (a.frames.drop after).length := by
      rw [packets, List.length_zipWith, aligned.length_eq, Nat.min_self]
    have labels : (a.replay (.resume after)).map Packet.shown = (events rest).map some := by
      rw [packets, (replayShown aligned).1]
    have start : Covers [] [sent.value.shown] := by
      rw [hidden (by simp)]
      exact Covers.nil.hide
    have division := grantSplit key.val tokens.items.length (a.replay (.resume after))
    by_cases enough : (a.replay (.resume after)).length ≤ tokens.items.length
    · simp only [enough, ↓reduceIte] at division
      obtain ⟨active, sole⟩ := on (by
        simpa [V2.Journal.Decision.install, V2.Journal.Decision.replay, Journal.complete, size] using enough)
      refine ⟨rest, sent :: grant key.val tokens.items.length (a.replay (.resume after)), ?_,
        .inl ⟨by rw [log, whole], added, active, last, sole⟩⟩
      rw [division]
      simpa [Function.comp_def, ← labels] using start.replay rest
    · simp only [enough, ↓reduceIte] at division
      obtain ⟨refused, division⟩ := division
      obtain ⟨some_, left, parts, taken, _⟩ := split rest tokens.items.length (by
        rw [← aligned.length_eq.symm, ← size]
        exact Nat.le_of_not_le enough)
      refine ⟨some_, sent :: ((a.replay (.resume after)).take tokens.items.length).map (⟨key.val, ·, true⟩), ?_,
        .inr ⟨left, ⟨key.val, refused, false⟩, [], by rw [log, whole, parts, List.append_assoc], by
          rw [added, division]; simp, rfl⟩⟩
      have cover := start.replay some_
      rw [taken, List.map_take, ← labels, ← List.map_take] at cover
      simpa [Function.comp_def] using cover

def taken (key : Nat) (ds : List (Delta Packet)) : List Packet :=
  ((attempts key ds).filter Delta.accepted).map Delta.value

def Labeled (items : List Item) (ps : List Packet) : Prop :=
  ∃ labels : List (Item × Option Packet),
    labels.map Prod.fst = items ∧ labels.flatMap (·.2.toList) = ps ∧
    ∀ x ∈ labels, ∀ p, x.2 = some p → x.1 = ⟨p.bytes, false⟩

theorem Labeled.append {xs ys ps qs} (a : Labeled xs ps) (b : Labeled ys qs) :
    Labeled (xs ++ ys) (ps ++ qs) := by
  obtain ⟨l, rfl, rfl, one⟩ := a
  obtain ⟨m, rfl, rfl, two⟩ := b
  exact ⟨l ++ m, List.map_append, List.flatMap_append, fun x h =>
    (List.mem_append.mp h).elim (one x) (two x)⟩

theorem Labeled.others (xs : List Item) : Labeled xs [] := by
  refine ⟨xs.map (·, none), by simp [Function.comp_def], by simp [List.flatMap_map], ?_⟩
  intro x h p eq
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  contradiction

theorem Labeled.mine (p : Packet) : Labeled [⟨p.bytes, false⟩] [p] :=
  ⟨[(⟨p.bytes, false⟩, some p)], rfl, rfl, by simp⟩

theorem fifoLabels {key : Nat} {ds : List (Delta Packet)} {q : Queue}
    (traffic : Traffic key limit Packet.bytes .initial ds q) :
    Labeled q.accepted (taken key ds) := by
  induction traffic with
  | empty => exact .others []
  | @sendHere ds q prior value rx allowed ih =>
    have more : taken key (ds ++ [⟨key, value, (send limit q.queued q.closing rx value.bytes).accepted⟩]) =
        taken key ds ++ (if (send limit q.queued q.closing rx value.bytes).accepted then [value] else []) := by
      cases (send limit q.queued q.closing rx value.bytes).accepted <;> simp [taken, attempts]
    rw [more]
    refine ih.append ?_
    cases q.closing <;> cases rx <;> simp only [send] <;>
      first | exact .mine value | exact .others []
  | elsewhere _ delta other ih => simpa [taken, attempts, other] using ih
  | producer _ frame rx _ ih | last _ frame rx _ ih =>
    exact List.append_nil (taken key _) ▸ ih.append (.others _)
  | closeRx _ _ ih | finishRx _ _ _ ih | write _ _ _ _ ih => exact ih

def Read (key : Nat) (wire : List (Delta Packet)) (items : List Item) (ps : List Packet) : Prop :=
  ps <+: taken key wire ∧ Labeled items ps

theorem reading {key : Nat} {ds : List (Delta Packet)} {q : Queue} {items : List Item}
    (traffic : Traffic key limit Packet.bytes .initial ds q) (received : items <+: q.written) :
    ∃ ps, Read key ds items ps := by
  obtain ⟨labels, names, values, same⟩ := fifoLabels traffic
  obtain ⟨more, whole⟩ := received.trans (traffic.run .start).prefix
  refine ⟨(labels.take items.length).flatMap (·.2.toList), ?_, labels.take items.length, ?_, rfl,
    fun x h => same x (List.mem_of_mem_take h)⟩
  · rw [← values]
    refine ⟨(labels.drop items.length).flatMap (·.2.toList), ?_⟩
    rw [← List.flatMap_append, List.take_append_drop]
  · rw [List.map_take, names, ← whole, List.take_left]

private theorem stops {ds : List (Delta Packet)}
    (order : ds.Pairwise fun a b => a.accepted = false → b.accepted = false) :
    ds.filter Delta.accepted = ds.takeWhile Delta.accepted := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    cases h : d.accepted with
    | true => simp [h, ih rest]
    | false =>
      simp only [List.filter_cons, h, List.takeWhile_cons, Bool.false_eq_true, ↓reduceIte]
      exact List.filter_eq_nil_iff.mpr fun x m => by simp [first x m h]

theorem leading {key : Nat} {ds : List (Delta Packet)} {q : Queue}
    (traffic : Traffic key limit Packet.bytes .initial ds q) :
    taken key ds = ((attempts key ds).takeWhile Delta.accepted).map Delta.value := by
  unfold taken
  rw [stops]
  refine (List.pairwise_filter.mpr (traffic.noReopen.1.imp ?_))
  intro a b h here there refused
  exact h ⟨by simpa using here, refused⟩ (by simpa using there)

private theorem following {ds xs : List (Delta Packet)} :
    ((ds ++ xs).takeWhile Delta.accepted).drop (ds.takeWhile Delta.accepted).length <+: xs := by
  induction ds with
  | nil => simpa using List.takeWhile_prefix _
  | cons d ds ih => cases h : d.accepted <;> simp [h, ih]

private theorem beforeRefusal {xs more : List (Delta Packet)} {d : Delta Packet}
    (refused : d.accepted = false) :
    (xs ++ d :: more).takeWhile Delta.accepted = xs.takeWhile Delta.accepted := by
  induction xs with
  | nil => simp [refused]
  | cons x xs ih => cases h : x.accepted <;> simp [h, ih]

def after (key : Nat) (a : World) (ps : List Packet) : List Entry :=
  shown (ps.drop ((attempts key a.wire).takeWhile Delta.accepted).length)

theorem Stream.applied {k pre} {a c : World} {q : Queue} {ps : List Packet}
    (stream : Stream k (attempts k.val a.wire) pre c)
    (traffic : Traffic k.val limit Packet.bytes .initial c.wire q)
    (read : ps <+: taken k.val c.wire) :
    ∃ mid rest, c.log = pre ++ mid ++ rest ∧ (after k.val a ps).Sublist mid ∧
      events (after k.val a ps) = events mid := by
  obtain ⟨post, tail, covers, state⟩ := stream
  obtain ⟨rest, log, same⟩ : ∃ rest, c.log = pre ++ post ++ rest ∧
      (attempts k.val c.wire).takeWhile Delta.accepted =
        (attempts k.val a.wire ++ tail).takeWhile Delta.accepted := by
    rcases state with ⟨log, wire, _⟩ | ⟨rest, d, more, log, wire, refused⟩
    · exact ⟨[], by simpa using log, by rw [wire]⟩
    · exact ⟨rest, log, by rw [wire, beforeRefusal refused]⟩
  rw [leading traffic, same] at read
  have short : (ps.drop ((attempts k.val a.wire).takeWhile Delta.accepted).length) <+: tail.map Delta.value := by
    refine (read.drop _).trans ?_
    rw [← List.map_drop]
    exact following.map _
  have cut := short.map Packet.shown
  rw [List.map_map] at cut
  obtain ⟨mid, left, parts, sub, exactEvents⟩ := covers.before cut
  exact ⟨mid, left ++ rest, by simp [log, parts], sub, exactEvents⟩

def base (a : World) : V2.Journal.Decision → Nat
  | .resume n => n
  | _ => a.frames.length

theorem Applied.connect {key choice n seen} {a b c : World} {q : Queue} {ps : List Packet}
    (good : Good r encode a) (applied : Applied a.log n seen)
    (opens : Opens r limit encode key choice a b)
    (cursor : ∀ m, choice = .resume m → m = n) (steps : Steps r limit encode b c)
    (traffic : Traffic key.val limit Packet.bytes .initial c.wire q)
    (read : ps <+: taken key.val c.wire) (accepted : choice ≠ .invalidRequest) :
    let fresh := after key.val a ps
    Applied c.log (base a choice + (events fresh).length) (seen ++ fresh) ∧
      (events fresh).filterMap (V2.Refresh.sequence ·.step) =
        List.range' (base a choice + 1) (events fresh).length := by
  intro fresh
  obtain ⟨pre, rest, whole, count, sub⟩ := applied
  have start : ∃ pre, Starts a.log pre choice ∧ (events pre).length = base a choice ∧ seen.Sublist pre := by
    cases choice with
    | invalidRequest => contradiction
    | page | gap =>
      exact ⟨a.log, rfl, good.sizes, sub.trans (by rw [whole]; exact List.sublist_append_left ..)⟩
    | resume m =>
      obtain rfl := cursor m rfl
      exact ⟨pre, ⟨rest, whole, count⟩, count, sub⟩
  obtain ⟨pre, starts, count, sub⟩ := start
  have next := good.step opens.isStep
  obtain ⟨mid, rest, log, kept, same⟩ :=
    ((Stream.opened good opens starts).steps next steps).applied traffic read
  refine ⟨⟨pre ++ mid, rest, log, by simp [count, fresh, same], sub.append kept⟩, ?_⟩
  have numbers := (next.steps steps).numbered
  rw [log, eventsAppend, eventsAppend, List.filterMap_append, List.filterMap_append] at numbers
  have total : ∀ {xs : List Entry}, ((events xs).filterMap (V2.Refresh.sequence ·.step)).length = (events xs).length := by
    intro xs
    rw [List.length_filterMap_eq_countP, List.countP_eq_length]
    intro x h
    simpa [Entry.isEvent] using (List.mem_filter.mp h).2
  have piece := congrArg (fun xs => (xs.drop (events pre).length).take (events mid).length) numbers
  simp only [List.append_assoc] at piece
  rw [← total (xs := pre), List.drop_left, ← total (xs := mid), List.take_left, total, total,
    List.drop_range'] at piece
  have room : (events mid).length ≤ c.frames.length - (events pre).length := by
    have size := (next.steps steps).sizes
    rw [log] at size
    simp at size
    omega
  obtain ⟨extra, size⟩ := Nat.exists_eq_add_of_le room
  rw [size, ← List.range'_append_1, List.take_left' (by simp)] at piece
  rw [show events fresh = events mid from same, piece, count]
  simp [Nat.add_comm]

inductive Reader (r : Registry) (limit : Nat) (encode : Publication.Encoder) :
    World → Nat → List Entry → Prop
  | start {w} (initial : Initial w) : Reader r limit encode w 0 []
  | idle {a b n seen} (prior : Reader r limit encode a n seen) (steps : Steps r limit encode a b) :
      Reader r limit encode b n seen
  | connect {a b c n seen key choice q items ps} (prior : Reader r limit encode a n seen)
      (opens : Opens r limit encode key choice a b) (valid : choice ≠ .invalidRequest)
      (cursor : ∀ m, choice = .resume m → m = n) (steps : Steps r limit encode b c)
      (traffic : Traffic key.val limit Packet.bytes .initial c.wire q)
      (received : items <+: q.written) (read : Read key.val c.wire items ps) :
      Reader r limit encode c (base a choice + (events (after key.val a ps)).length)
        (seen ++ after key.val a ps)

theorem Reader.applied {w n seen} (h : Reader r limit encode w n seen) :
    Good r encode w ∧ Applied w.log n seen := by
  induction h with
  | start initial => exact ⟨.initial initial, [], _, rfl, rfl, .slnil⟩
  | @idle a b n seen _ steps ih =>
    refine ⟨ih.1.steps steps, ?_⟩
    obtain ⟨more, grown⟩ : ∃ more, b.log = a.log ++ more := by
      clear ih
      induction steps with
      | refl => exact ⟨[], by simp⟩
      | tail _ step ih =>
        obtain ⟨xs, eq⟩ := ih
        obtain ⟨ys, _, last, _⟩ := extends_ step
        exact ⟨xs ++ ys, by simp [last, eq]⟩
    exact grown ▸ ih.2.grow more
  | connect _ opens valid cursor steps traffic _ read ih =>
    exact ⟨(ih.1.step opens.isStep).steps steps,
      (ih.2.connect ih.1 opens cursor steps traffic read.1 valid).1⟩

theorem Reader.follows {w n seen history id} (h : Reader r limit encode w n seen)
    (server : V2.Summary.Follows history 0 (observations id w.log)) :
    V2.Summary.Follows history 0 (observations id seen) :=
  h.applied.2.follows server

inductive Carries (r : Registry) (limit : Nat) (encode : Publication.Encoder) : Packet → Prop
  | event (cut : Cut) (n : entry.proto.message.Numbered) :
      Carries r limit encode (eventPacket (encode .Event 0#u32 n) (eventEntry cut n))
  | reply (cut : Cut) {c bytes} (packet : Budget.MatchesSelection limit c bytes) :
      Carries r limit encode (replyPacket r.incarnation limit cut c bytes)
  | list (cut : Cut) {id after page bytes frames}
      (packet : Budget.frame (Budget.selectedKind limit (listBody id page))
        (Budget.selectedJson limit id.val (listBody id page)) bytes) :
      Carries r limit encode (listPacket limit id page (listEntry r frames cut after page) bytes)

theorem carries {a b : World} (good : Good r encode a) (steps : Steps r limit encode a b)
    (prior : ∀ d ∈ a.wire, Carries r limit encode d.value) : ∀ d ∈ b.wire, Carries r limit encode d.value := by
  induction steps with
  | refl => exact prior
  | @tail b c before step ih =>
    have good := good.steps before
    cases step with
    | suppressed => exact ih
    | publish cut room call =>
      intro d h
      rcases List.mem_append.mp h with h | h
      · exact ih d h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact .event cut _
    | @subscribe key id p view page last flag next c bytes cut accepted tokens sequence room paged call first packet =>
      intro d h
      rcases List.mem_append.mp h with h | h
      · exact ih d h
      rcases List.mem_cons.mp h with rfl | h
      · exact .reply cut packet
      have mem : d.value ∈ (grant key.val tokens.items.length (b.replay _)).map Delta.value :=
        List.mem_map_of_mem h
      rw [grantValues] at mem
      have mem := List.mem_of_mem_take mem
      cases choice : Journal.decision r b.frames (b.peers key).active p <;>
        simp only [choice, World.replay, List.not_mem_nil] at mem
      rename_i n
      have aligned := List.forall₂_drop n good.encoded
      revert mem
      generalize (events b.log).drop n = es at aligned ⊢
      generalize b.frames.drop n = fs at aligned ⊢
      induction aligned with
      | nil => simp
      | @cons e f _ _ same _ ih =>
        intro mem
        rcases List.mem_cons.mp mem with eq | mem
        · obtain ⟨n, entry, rfl⟩ := same
          rw [eq, entry]
          exact .event _ n
        · exact ih mem
    | list cut accepted call packet =>
      intro d h
      rcases List.mem_append.mp h with h | h
      · exact ih d h
      · obtain rfl := List.mem_singleton.mp h
        exact .list cut packet

end SummaryQueue
