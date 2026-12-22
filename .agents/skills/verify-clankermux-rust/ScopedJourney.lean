import ScopedLoss
import V2.StreamSource

open Aeneas Aeneas.Std Result
open OpenProof ScopedEntry ScopedFixture ScopedStart ScopedLoss
open V2.Client.Scoped V2.Client.WebMount

namespace ScopedJourney

def one (v : Std.U8) := Slice.from [v] (by simp; scalar_tac)

def endCode := entry.proto.message.Exit.Code 17#i32
def last : Recorded := ⟨1, 2, .Exited endCode⟩
def saved : entry.proto.message.StreamCursor := ⟨1#u64, 0#u64⟩

structure Online (s a : entry.stream.Stream) (site : Site)
    (applied : V2.Client.Replay) (kept : entry.pages.Session) : Prop where
  initial : entry.stream.Stream.new ring slots = ok s
  openInput : ∃ target next task current first events finish after,
    target.actual = image s none ∧ Endpoint site target 0 ∧
    Installed site opening target 0 (V2.Client.Scoped.fresh (input opening) target.view) next task none current "now" 21#u64 ∧
    Transferred s site current task first ∧ Enqueued next site opening (one 113#u8) liveInput current "input" ∧
    s.append (one 65#u8) = ok a ∧
    ScopedBatch.Served a (StreamProof.history [65#u8] []) first first.cursor none budget events finish after ∧
    applied = run (cursor first.cursor) events ∧
    ∃ row, current.attached.val = [row] ∧ row.id = site.id ∧
      Lost next site (advanced (stamped current row "input") a) after kept
  page : kept = image a none
  good : applied.failure = none
  streaming : applied.ended = false
  position : applied.cursor = cursor saved
  delivered : applied.fired.flatMap V2.StreamEvent.payload = [65]

theorem online :
    ∃ s a site applied kept, Online s a site applied kept ∧ Reachable ring slots [65#u8] [] a := by
  obtain ⟨s, init⟩ := constructSuccess ring slots
  have initial := Reachable.start init
  have okPage := valid initial (by simp [UScalar.inBounds]) none
  obtain ⟨site, endpoint, _⟩ := connection okPage (.start RegistryIds.initialized)
  obtain ⟨next, task, current, installed, enqueued⟩ :=
    send endpoint.ready "now" 21#u64 rfl (one 113#u8) (by simp [one])
      (fun _ => liveInput) "input" (fun _ _ => true)
      (by intro l p live _ present; cases live; cases present; intro u; rfl)
      (free := some 1048576) rfl rfl rfl
  obtain ⟨first, initialized⟩ := transfer initial rfl endpoint installed
  obtain ⟨a, add⟩ := appendSuccess initial (one 65#u8) (by simp [UScalar.inBounds, one]) (by scalar_tac)
  have live : Reachable ring slots [65#u8] [] a := initial.append add
  have pos : first.cursor.offset.val = 0 := congrArg V2.Cursor.offset initialized.cutAt
  have seq : first.cursor.marker.val = 0 := congrArg V2.Cursor.marker initialized.cutAt
  obtain ⟨events, finish, after, served⟩ := ScopedBatch.pull live (by simp [UScalar.inBounds]) first first.cursor none budget
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [pos, seq, expired, earlier, ring, slots])
    (by rw [initialized.limit]; decide) (by rw [initialized.limit]; scalar_tac) (by simp [pos, UScalar.inBounds, budget])
    (by simp [pos, seq, budget]; scalar_tac)
  have delivery := served.delivery
  have cut : StreamProof.cursor first.cursor = ⟨0,0⟩ := initialized.cutAt
  rw [cut] at delivery
  obtain ⟨success, loc, streaming, bytes⟩ := applied (bytes := [65]) delivery (by decide)
  obtain ⟨row, retained, rows, selected, lost, page⟩ := disconnect live rfl installed initialized served "input"
  exact ⟨_, _, _, run ⟨0,0⟩ events, _, ⟨init, ⟨_, next, task, current, first, events, finish, after, rfl,
    endpoint, installed, initialized, enqueued, add, served, by rw [initialized.cutAt], row, rows, selected, lost⟩,
    page, success, streaming, loc, bytes⟩, live⟩

def savedState (r : V2.Client.Replay) : V2.Client.Handshake.State :=
  if r.ended then .ended else .live

def output (r : V2.Client.Replay) := r.fired.flatMap V2.StreamEvent.payload

structure Retained (target : Target) (live : entry.pages.Live)
    (saved : entry.proto.message.StreamCursor) (stamp : String)
    (before : V2.History) (tail : List UInt8) (exit : V2.Exit)
    (c k : Std.Usize) (xs : List Std.U8) (ms : List Recorded) : Prop where
  body : target.actual.body = .Live live
  alone : target.actual.attached.val = []
  time : target.actual.exited_at = some stamp
  code : (Pages.full target.actual).exit = some exit
  stream : Reachable c k xs ms live.stream
  written : StreamProof.history xs ms = (before.write tail).mark (.exited exit)
  previous : V2.StreamSource.Valid ⟨before, none⟩
  savedAt : cursor saved = before.cursor
  kept : (cursor saved).covers ((StreamProof.history xs ms).minimumTail c.val k.val)
  room : UScalar.inBounds .U64 (xs.length + 65536)

structure Resumed (site : Site) (p : entry.proto.message.Open) (target : Target)
    (n : Nat) (clock : String) (sender : Std.U64) (saved : entry.proto.message.StreamCursor)
    (s : entry.stream.Stream) (h : V2.History) (stamp : String) (exit : V2.Exit)
    (events : List V2.StreamEvent) (stop : V2.Cursor) (after : entry.activation.Task) : Prop where
  calls : ∃ next task current packet info,
    Installed site (request site p saved) target n (returned p saved) next task (some saved) current clock sender ∧
    current.attached.val.map (·.id) = [task.id] ∧ current.exited_at = some stamp ∧
    task.max_frame = 1048576#usize ∧
    (entry.opening.Task.mk task.channel task.cursor none).start current (some saved) = ok (true, packet) ∧
    packet.cursor = saved ∧ packet.channel = site.ch ∧ info.id = p.session ∧
    packet.packet = some (.Attached, site.ch, ⟨saved.offset, saved.marker, info.cols, info.rows, info, none⟩) ∧
    Pages.project info = (Pages.full current).view false ∧
    (Pages.project info).status = .exited ∧ (Pages.project info).exit = some exit ∧
    ScopedBatch.Served s h task packet.cursor current.exited_at budget events stop after

theorem retained {site p target n} (ready : ScopedEntry.Ready site p target n)
    (limits : Rendezvous.limits site.conn.registry.config.limits = V2.Limits.defaults)
    (clock : String) (sender : Std.U64)
    {live saved stamp before tail exit c k xs ms}
    (cut : Retained target live saved stamp before tail exit c k xs ms) :
    let h := StreamProof.history xs ms
    ∃ events stop after,
      Resumed site p target n clock sender saved live.stream h stamp exit events stop after ∧
      h.Serves 1048576 65536 before.cursor events stop ∧
      Outcome before tail exit 65536 events stop ∧
      (after.complete = true ↔ tail.length ≤ 65536) ∧
      (65536 < tail.length → ∃ rest finish next,
        ScopedBatch.Served live.stream h after after.cursor (some stamp) budget rest finish next ∧
        Outcome before tail exit 131072 (events ++ rest) finish) := by
  intro h
  have room := cut.room
  have fits : UScalar.inBounds .U64 xs.length := by scalar_tac
  have genuine : h.Genuine (cursor saved) := by
    rw [cut.savedAt, show h = _ from cut.written]
    apply V2.History.Genuine.mark
    apply V2.History.Genuine.write
    refine ⟨le_rfl, le_rfl, ?_, by simp [V2.History.cursor]⟩
    simp only [V2.History.cursor, List.take_length]
    exact cut.previous.bounded
  have aligned := BatchWire.ready (c := c) (k := k) (atCursor := saved) genuine cut.kept
  have prior : saved.marker.val ≤ target.view.latest := by
    rw [Target.view, cut.body, Pages.history cut.stream]; exact aligned.valid
  have closed : target.view.running = false := by
    simp [Target.view, Target.running, Pages.full, cut.body, cut.time, V2.Status.ofObservation]
  obtain ⟨next, task, current, installed⟩ := again ready clock sender closed saved prior
  obtain ⟨_, _, _, started, _, keyEq, _⟩ := installed.calls
  obtain ⟨row, rows, selected, _⟩ := installed.row
  have readers : current.attached.val.map (·.id) = [task.id] := by
    rw [rows, cut.alone, started.viewer]; simp [selected]
  have body : current.body = .Live live := by rw [installed.updated]; exact cut.body
  have time : current.exited_at = some stamp := by rw [installed.updated]; exact cut.time
  have width := OpenProof.Example.negotiated _ limits started.frame
  let t : entry.opening.Task := ⟨task.channel, task.cursor, none⟩
  have chosen := later body installed.valid cut.stream fits t (some saved)
    (by intro v h; cases Option.some.inj h; exact aligned.valid)
  have choice : h.bootstrap (h.minimumTail c.val k.val) (some (cursor saved)) = .resume (cursor saved) := by
    simp [V2.History.bootstrap, show (cursor saved).covers (h.minimumTail c.val k.val) from cut.kept,
      genuine.1, genuine.2.1]
  dsimp only [h] at choice
  simp only [Option.map_some, choice] at chosen
  obtain ⟨pos, info, eq, _, view, sent⟩ := chosen
  cases Option.some.inj eq
  have infoId : info.id = p.session := (congrArg V2.Session.id view).trans keyEq
  have channel : t.channel = site.ch := started.channel
  have status : (Pages.project info).status = .exited := by
    rw [view]
    change V2.Status.ofObservation _ current.exited_at = _
    rw [time]; rfl
  have code : (Pages.project info).exit = some exit := by
    rw [view, installed.updated]
    exact cut.code
  have bytes := aligned.hi
  have count : ms.length = saved.marker.val + 1 := by
    have num := congrArg (fun q => q.markers.length) cut.written
    have priorCount := congrArg V2.Cursor.marker cut.savedAt
    simp only [StreamProof.history, V2.History.mark, V2.History.write, List.length_map,
      List.length_append, List.length_singleton] at num
    rw [num, show saved.marker.val = before.markers.length from priorCount]
  have space : 1 + 65536 < Std.Usize.max := by clear * -; scalar_tac
  have frame : 8 < task.max_frame.val := by rw [width]; decide
  have upper : task.max_frame.val ≤ 1048576 := by rw [width]; exact le_rfl
  obtain ⟨events, stop, after, served⟩ := ScopedBatch.pull cut.stream fits task saved current.exited_at
    budget aligned frame upper (by unfold budget; scalar_tac)
    (by change ms.length - saved.marker.val + min _ 65536 < _; omega)
  have delivery : h.Serves 1048576 65536 before.cursor events stop := by
    have result := served.delivery
    rw [width, show StreamProof.cursor saved = before.cursor from cut.savedAt] at result
    exact result
  have full := delivery
  rw [show h = _ from cut.written] at full
  have observed := outcome full
  refine ⟨events, stop, after, ⟨⟨next, task, current, _, info, installed, readers, time,
    width, sent, rfl, channel, infoId, by rw [← channel], view, status, code, served⟩⟩, delivery, observed, ?_, ?_⟩
  · rw [served.state.2.2.2.2, time, cut.written]
    unfold Outcome at observed
    dsimp only at observed
    split at observed <;> rename_i enough <;> simp [enough, observed.1, V2.Activation.done, ActivationProof.status, V2.Status.ofObservation,
      V2.History.cursor, V2.History.mark, V2.History.write]
  · intro short
    have prefixInfo := observed
    simp only [Outcome, Nat.not_le_of_lt short, ↓reduceIte] at prefixInfo
    have limit := delivery.aligned.1
    simp only [h, StreamProof.history, List.length_map] at limit
    have marker : stop.marker = saved.marker.val :=
      (congrArg V2.Cursor.marker prefixInfo.1).trans (congrArg V2.Cursor.marker cut.savedAt.symm)
    obtain ⟨rest, finish, next, second, both⟩ := ScopedBatch.continueAt cut.stream fits served cut.kept
      frame upper (by scalar_tac) (by omega)
    rw [time] at second
    rw [cut.written, show StreamProof.cursor saved = before.cursor from cut.savedAt] at both
    exact ⟨rest, finish, next, second, outcome both⟩

structure Offline (a z : entry.stream.Stream) (kept : entry.pages.Session) (old site : Site)
    (prior : V2.Client.Replay) (events : List V2.StreamEvent) : Prop where
  finished : ∃ b, a.append (one 66#u8) = ok b ∧ b.add_marker (.Exited endCode) = ok z ∧
    Life.finish b endCode "later" = ok (z, "later", endCode)
  same : site.inc = old.inc
  newId : old.id ≠ site.id
  reconnect : ∃ target finish after,
    target.actual = offline kept z endCode ∧ Endpoint site target 1 ∧
    (input (request site opening saved)).resume =
      V2.Client.Handshake.offer (savedState prior) ⟨old.inc, prior.cursor⟩ ∧
    Resumed site opening target 1 "later" 23#u64 saved z (StreamProof.history [65#u8, 66#u8] [last])
      "later" (.code 17) events finish after

theorem reconnect {s a old prior kept} (first : Online s a old prior kept)
    (live : Reachable ring slots [65#u8] [] a) :
    ∃ z site events, Offline a z kept old site prior events ∧
      (StreamProof.history [65#u8, 66#u8] [last]).Serves 1048576 budget.val prior.cursor events
        (V2.Cursor.mk 2 1) := by
  obtain ⟨b, add⟩ := appendSuccess live (one 66#u8) (by simp [UScalar.inBounds, one])
    (by change UScalar.inBounds .Usize 2; scalar_tac)
  have second : Reachable ring slots [65#u8, 66#u8] [] b := live.append add
  obtain ⟨z, ended⟩ := markerSuccess second (.Exited endCode)
    (by simp [UScalar.inBounds]) (by simp [UScalar.inBounds])
    (by scalar_tac)
  have full : Reachable ring slots [65#u8, 66#u8] [last] z := second.add ended
  have fits : UScalar.inBounds .U64 [65#u8, 66#u8].length := by simp [UScalar.inBounds]
  have endedPage : offline kept z endCode = image z (some endCode) := by
    rw [first.page]; rfl
  have okPage := valid full fits (some endCode)
  obtain ⟨_, _, _, _, _, _, _, _, _, original, _⟩ := first.openInput
  have oldId := original.ready.counter
  obtain ⟨site, endpoint, _⟩ := connection okPage (RegistryIds.step oldId).2.2
  have different := RegistryIds.noReuse oldId endpoint.ready.counter (by decide) (by decide)
  have same := endpoint.incarnation.trans original.incarnation.symm
  have closed : Life.finish b endCode "later" = ok (z, "later", endCode) := by
    rw [Life.ended, ended, bind_ok]
  have inputCut : Retained ⟨image z (some endCode), okPage⟩ (page z) saved "later"
      ⟨[65], []⟩ [66] (.code 17) ring slots [65#u8, 66#u8] [last] := by
    refine ⟨rfl, rfl, rfl, rfl, full, rfl, ?_, rfl, by decide, ?_⟩
    · exact V2.StreamSource.preserve V2.StreamSource.initial
        (a := .output [65]) rfl
    · change UScalar.inBounds .U64 (2 + 65536); scalar_tac
  obtain ⟨events, finish, after, resumed, delivery, result, _⟩ :=
    retained endpoint.ready endpoint.limits "later" 23#u64 inputCut
  refine ⟨_, _, _, ⟨⟨_, add, ended, closed⟩, same, different, ⟨_, finish, after, endedPage.symm,
    endpoint, ?_, resumed⟩⟩, ?_⟩
  · rw [first.position, savedState, first.streaming, ← same]; rfl
  · have atEnd : finish = ⟨2,1⟩ := result.1
    rw [first.position]
    rw [atEnd] at delivery
    exact delivery

abbrev Screen := List UInt8

theorem journey (later : List (Notice Screen)) :
    ∃ s a z kept old site, ∃ prior : V2.Client.Replay, ∃ events notice,
      let finalReplay := run prior.cursor events
      Online s a old prior kept ∧ Offline a z kept old site prior events ∧
      finalReplay.failure = none ∧ finalReplay.cursor = ⟨2,1⟩ ∧ finalReplay.ended = true ∧
      finalReplay.fired = events ∧ output finalReplay = [66] ∧
      observed (output prior ++ ·) finalReplay = some notice ∧
      follow .watching (.disconnected :: .online :: notice :: later) =
        (if later.any releases then .detached else .final [65,66] (.code 17), true) ∧
      follow .watching (notice :: later) =
        (if later.any releases then .detached else .final [65,66] (.code 17), false) := by
  obtain ⟨s, a, old, prior, retained, first, live⟩ := online
  obtain ⟨z, site, events, second, served⟩ := reconnect first live
  rw [first.position] at served
  obtain ⟨_, good, pos, terminal, fired, bytes, notice, seen, kept⟩ :=
    observe (before := ⟨[65], []⟩) (tail := [66]) (exit := .code 17)
      served (by decide) (output prior ++ ·) later
  have exactBytes : output prior = [65] := first.delivered
  rw [exactBytes] at kept
  refine ⟨s, a, z, retained, old, site, prior, events, notice, first, second, ?_⟩
  rw [first.position]
  refine ⟨good, pos, terminal, fired, bytes, seen, ?_, kept⟩
  change ((follow .watching (notice :: later)).1, false || (true || (follow .watching (notice :: later)).2)) = _
  rw [kept]; rfl

end ScopedJourney
