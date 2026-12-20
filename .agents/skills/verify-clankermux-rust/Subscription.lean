import Journal
import V2.Journal

open Aeneas Aeneas.Std Result entry entry.journal
open alloc.collections.vec_deque
namespace Journal

inductive Published (r : Registry) : List Frame → State → Prop where
  | start {s} (init : journal.init = ok s) : Published r [] s
  | append {xs s t b} (before : Published r xs s) (added : r.emit s b = ok t) :
      Published r (xs ++ [b]) t

theorem history (r : Registry) (xs : List Frame)
    (bound : xs.length < Std.U64.max)
    (slots : r.config.limits.events.val < Std.Usize.max)
    (cap : 2 * r.config.limits.max_frame.val ≤ Std.U64.max)
    (size : ∀ b ∈ xs, 2 * r.config.limits.max_frame.val + b.val.length ≤ Std.Usize.max) :
    ∃ s d, Published r xs s ∧ Valid r.config.limits xs d s := by
  induction xs using List.reverseRecOn with
  | nil =>
    obtain ⟨s, init, valid⟩ := initial r.config.limits
    exact ⟨s, 0, .start init, valid⟩
  | append_singleton xs b ih =>
    simp only [List.length_append, List.length_singleton] at bound
    obtain ⟨s, d, prior, valid⟩ := ih (by omega) (fun f hf => size f (by simp [hf]))
    obtain ⟨count, bytes⟩ := (valid.minimal.2 d).mpr le_rfl
    have room := size b (by simp)
    obtain ⟨t, e, run, next⟩ := emit valid b (by scalar_tac) cap (by omega) (by scalar_tac)
    exact ⟨t, e, .append prior run, next⟩

def publicationCut (l : entry.proto.limits.Limits) (xs : List Frame) :=
  V2.Journal.cut (fun b : Frame => b.val.length) l.events.val l.max_frame.val xs

theorem refinesCut {l xs d s} (h : Valid l xs d s) :
    publicationCut l xs = ⟨d + 1, xs.length⟩ ∧
    s.retained.items.map Prod.snd = xs.drop ((publicationCut l xs).oldest - 1) := by
  have law := V2.Journal.longest (fun b : Frame => b.val.length) l.events.val l.max_frame.val xs
  let k := V2.Journal.lost (fun b : Frame => b.val.length) l.events.val l.max_frame.val xs
  have lower : d ≤ k := (h.minimal.2 k).mp (by
    simpa [V2.Journal.fits, fits, total] using (law.2 k).mpr le_rfl)
  have upper : k ≤ d := (law.2 d).mp (by
    simpa [V2.Journal.fits, fits, total] using (h.minimal.2 d).mpr le_rfl)
  have eq := Nat.le_antisymm upper lower
  unfold k at eq
  simp [publicationCut, V2.Journal.cut, eq, h.frames]

theorem copyFrame (b : Frame) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 b = ok b := by
  have h := Slice.clone_spec (s := b.slice) (clone := core.clone.CloneU8.clone) (by intros; rfl)
  unfold alloc.vec.CloneVec.clone
  cases e : Slice.clone core.clone.CloneU8.clone b.slice <;> simp_all
  rw [← h]

def attempts (w : Writer) (xs : List Frame) : Writer :=
  { w with
    trace := { w.trace with
      items := w.trace.items ++ (xs.take (w.remaining.items.length + 1)).map Call.Send }
    remaining := { w.remaining with items := w.remaining.items.drop xs.length } }

def complete (w : Writer) (xs : List Frame) := decide (xs.length ≤ w.remaining.items.length)

open core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
open replay_events.closure.Insts

private theorem replayLoop (q : List Item) (after : Std.U64) (w : Writer) :
    let xs := (q.filter (fun v => decide (after.val < v.1.val))).map Prod.snd
    replay_events_loop (q, after) w = ok (complete w xs, attempts w xs) := by
  induction q generalizing w with
  | nil =>
    unfold replay_events_loop
    rw [loop.eq_1]
    simp only [replay_events_loop.body]
    rw [next.eq_1]
    simp [iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next, complete, attempts]
  | cons x xs ih =>
    obtain ⟨seq, b⟩ := x
    dsimp only
    by_cases newer : after.val < seq.val
    · unfold replay_events_loop
      rw [loop.eq_1]
      simp only [replay_events_loop.body]
      rw [next.eq_1]
      simp only [iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
        CoreOpsFunctionFnMutTupleShared2Shared0PairU64VecU8Bool.call_mut,
        List.head?_cons, List.tail_cons, bind_ok, copyFrame]
      cases permitted : w.remaining.items with
      | nil => simp [Writer.send, Writer.record, permitted, newer, complete, attempts]
      | cons u left =>
        have more := ih {Writer.record w (.Send b) with remaining := {w.remaining with items := left}}
        simpa [Writer.send, permitted, newer, replay_events_loop, replay_events_loop.body,
          complete, attempts, Writer.record, copyFrame] using more
    · specialize ih w
      unfold replay_events_loop at ih ⊢
      rw [loop.eq_1] at ih ⊢
      simp only [replay_events_loop.body] at ih ⊢
      rw [next.eq_1]
      simpa [iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
        CoreOpsFunctionFnMutTupleShared2Shared0PairU64VecU8Bool.call_mut, newer] using ih

theorem replayCalls {l xs d s} (h : Valid l xs d s) (after : Std.U64) (w : Writer) :
    let due := xs.drop (max d after.val)
    replay_events s after w = ok (complete w due, attempts w due) := by
  simp only [replay_events, VecDeque.iter, core.iter.traits.iterator.Iterator.filter.default,
    bind_ok, replayLoop, (retainedSuffix h after.val).1]

open V2.Journal (Decision)
open proto.message

def decision (r : Registry) (xs : List Frame) (active : Bool) (p : SubscribeParams) :=
  V2.Journal.subscribe (publicationCut r.config.limits xs) r.incarnation active
    (p.after.map (·.val)) p.incarnation

def replyFor (oldest latest : Std.U64) (page : Page) : Decision → Subscribed
  | .page => ⟨some page.sessions, page.next, oldest, latest, none⟩
  | .gap => ⟨none, none, oldest, latest, some true⟩
  | _ => ⟨none, none, oldest, latest, some false⟩

def reason (p : SubscribeParams) (active : Bool) (latest : Std.U64) :=
  match p.after, p.incarnation with
  | some a, some _ => if active then "already subscribed"
    else s!"after {a.val} is above the latest event, {latest.val}"
  | _, _ => "after and incarnation go together"

def selected (p : SubscribeParams) (first : Bool) (oldest latest : Std.U64) (page : Page)
    (out : Result (core.result.Result Subscribed (ErrorCode × String) × Option Std.U64 × Bool))
    (d : Nat) (choice : Decision) : Prop :=
  match choice with
  | .invalidRequest => out = ok (.Err (.InvalidRequest, reason p (!first) latest), none, first)
  | .resume n => ∃ a : Std.U64, a.val = n ∧ d ≤ n ∧
      out = ok (.Ok (replyFor oldest latest page choice), some a, first)
  | _ => out = ok (.Ok (replyFor oldest latest page choice), none, first)

theorem selection {r : Registry} {xs d s} (h : Valid r.config.limits xs d s)
    (bound : xs.length < Std.U64.max) (active : Bool) (p : SubscribeParams) (page : Page) :
    ∃ oldest latest : Std.U64,
      oldest.val = (publicationCut r.config.limits xs).oldest ∧ latest.val = xs.length ∧
      selected p (!active) oldest latest page (r.select s (!active) p page) d (decision r xs active p) := by
  obtain ⟨oldest, latest, cur, ov, lv⟩ := cursor h bound
  refine ⟨oldest, latest, by rw [(refinesCut h).1]; exact ov, lv, ?_⟩
  obtain ⟨_ | after, _ | prev⟩ := p
  all_goals simp only [decision, (refinesCut h).1, Option.map, V2.Journal.subscribe,
    Nat.add_sub_cancel]
  · simp [selected, Registry.select, cur, replyFor]
  · simp [selected, Registry.select, cur, diagnostic, reason]
  · simp [selected, Registry.select, cur, diagnostic, reason]
  have paired := subscribe h bound (!active) after prev page
  dsimp only at paired
  split at paired
  · rcases ‹(!active) = false ∨ _› with duplicate | ⟨same, future⟩
    · cases active <;> simp_all [selected, reason]
    · cases active <;> simpa [selected, same, future, reason, lv] using paired
  · obtain ⟨o, l, ho, hl, body⟩ := paired
    rw [UScalar.eq_of_val_eq (ho.trans ov.symm), UScalar.eq_of_val_eq (hl.trans lv.symm)] at body
    simp only [h.minimal.2] at body
    rename_i valid
    have fresh : active = false := by cases active <;> simp_all
    by_cases same : prev = r.incarnation
    · have past : ¬ xs.length < after.val := fun future => valid (.inr ⟨same, future⟩)
      by_cases fits : d ≤ after.val
      · simp [fresh, same, past, Nat.not_lt.mpr fits, selected, replyFor]
        exact ⟨after, rfl, fits, by simpa [fresh, same, fits] using body⟩
      · simpa [fresh, same, past, Nat.lt_of_not_ge fits, selected, replyFor, fits] using body
    · simpa [fresh, same, selected, replyFor] using body

def firstCall (id : Std.I64) (p : SubscribeParams) (active : Bool) (oldest latest : Std.U64)
    (page : Page) (choice : Decision) : Call :=
  match choice with
  | .invalidRequest => .Reject id .InvalidRequest (reason p active latest)
  | _ => .Reply id (replyFor oldest latest page choice)

abbrev Subscribers := alloc.vec.Vec Writer

def serves (r : Registry) (s : State) (xs : List Frame) (w : Writer) (id : Std.I64)
    (p : SubscribeParams) (active : Bool) (page : Page) (prior : Subscribers)
    (oldest latest : Std.U64) (choice : Decision) : Prop :=
  let due := choice.replay xs
  let install := choice.install active (complete w due)
  let trace := w.trace.items ++ [firstCall id p active oldest latest page choice]
  let last := attempts {w with trace := {w.trace with items := trace}} due
  ∃ next, journal.request r w id p active s page prior = ok (last, active || install, next) ∧
    next.val = prior.val ++ (if install then [last] else [])

private theorem pushWriter (prior : Subscribers) (w : Writer)
    (room : prior.val.length < Std.Usize.max) :
    ∃ next, prior.push w = ok next ∧ next.val = prior.val ++ [w] := by
  have h := prior.push_spec w room
  cases e : prior.push w <;> simp_all

theorem dispatch {r : Registry} {xs d s} (h : Valid r.config.limits xs d s)
    (bound : xs.length < Std.U64.max) (w : Writer) (id : Std.I64) (p : SubscribeParams)
    (active : Bool) (page : Page) (prior : Subscribers) (room : prior.val.length < Std.Usize.max) :
    ∃ oldest latest : Std.U64,
      oldest.val = (publicationCut r.config.limits xs).oldest ∧ latest.val = xs.length ∧
      serves r s xs w id p active page prior oldest latest (decision r xs active p) := by
  obtain ⟨o, l, ho, hl, result⟩ := selection h bound active p page
  refine ⟨o, l, ho, hl, ?_⟩
  generalize eq : decision r xs active p = choice at result ⊢
  cases choice with
  | invalidRequest =>
    simp only [selected, Bool.not_not] at result
    simp [serves, firstCall, journal.request, Registry.subscribe, result, Writer.reject, Writer.record,
      Decision.install, Decision.replay, attempts]
  | resume n =>
    obtain ⟨a, rfl, retained, response⟩ := result
    have fresh : active = false := by
      cases active
      · rfl
      · have once := (V2.Journal.once (publicationCut r.config.limits xs) r.incarnation
          (p.after.map (·.val)) p.incarnation).1
        unfold decision at eq
        rw [eq] at once
        split at once <;> contradiction
    subst active
    let reply := w.record (.Reply id (replyFor o l page (.resume a.val)))
    have calls := replayCalls h a reply
    rw [max_eq_right retained] at calls
    have done : complete reply (xs.drop a.val) = complete w (xs.drop a.val) := rfl
    dsimp only at calls
    rw [done] at calls
    obtain ⟨next, push, more⟩ := pushWriter prior (attempts reply (xs.drop a.val)) room
    simp at response
    unfold reply Writer.record at calls push more
    cases success : complete w (xs.drop a.val) <;>
      simp [serves, firstCall, journal.request, Registry.subscribe, response,
        Writer.reply, Writer.record, Writer.Insts.CoreCloneClone.clone, Decision.install, Decision.replay,
        calls, success, push, more]
  | page | gap =>
    cases active <;> simp [selected] at result <;> simp [serves, firstCall, journal.request, Registry.subscribe, result,
      Writer.reply, Writer.record, Writer.Insts.CoreCloneClone.clone, Decision.install, Decision.replay,
      attempts, complete, alloc.vec.Vec.push, Nat.succ_le_of_lt room]

namespace Example

private def viewer (n : Nat) : Writer :=
  ⟨1#u64, ⟨[], 0⟩, ⟨List.replicate n (), 0⟩⟩

private def empty : Subscribers := .from [] (by simp)

theorem replayOrStop (page : Page) (id : Std.I64) :
    let p : SubscribeParams := ⟨some 2#u64, some "live"⟩
    let frames := [pair, pair, four, three]
    ∃ (s : State) (o l : Std.U64) (success : Writer) (installed : Subscribers) (stopped : Writer),
      Published registry frames s ∧ o.val = 3 ∧ l.val = 4 ∧
      journal.request registry (viewer 2) id p false s page empty = ok (success, true, installed) ∧
      success.trace.items = [.Reply id ⟨none, none, o, l, some false⟩, .Send four, .Send three] ∧
      installed.val = [success] ∧
      journal.request registry (viewer 0) id p false s page empty = ok (stopped, false, empty) ∧
      stopped.trace.items = [.Reply id ⟨none, none, o, l, some false⟩, .Send four] := by
  intro p frames
  have bound : frames.length < Std.U64.max := by simp [frames]; scalar_tac
  obtain ⟨s, d, built, valid⟩ := history registry frames bound (by simp [registry]; scalar_tac)
    (by simp [registry]; scalar_tac) (by
      simp [frames, registry, pair, four, three]
      scalar_tac)
  have serve := fun n => dispatch valid bound (viewer n) id p false page empty (by simp [empty]; scalar_tac)
  have chosen : decision registry frames false p = .resume 2 := by rfl
  have cut : (publicationCut registry.config.limits frames).oldest = 3 := by rfl
  simp only [chosen, cut, serves, Decision.replay, Decision.install, firstCall, replyFor] at serve
  obtain ⟨o, l, ho, hl, installed, okRun, added⟩ := serve 2
  obtain ⟨i, j, hi, hj, unchanged, failedRun, saved⟩ := serve 0
  rw [UScalar.eq_of_val_eq (hi.trans ho.symm), UScalar.eq_of_val_eq (hj.trans hl.symm)] at failedRun saved
  have eq : unchanged = empty := by
    apply alloc.vec.Vec.ext
    simpa [frames, complete, viewer] using saved
  subst unchanged
  refine ⟨s, o, l, _, installed, _, built, ho, hl, okRun, ?_, added, failedRun, ?_⟩ <;>
    simp [attempts, frames, viewer]

end Example

end Journal
