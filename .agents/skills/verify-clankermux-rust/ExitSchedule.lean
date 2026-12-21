import OutputLog
import ExitBatch
import AttachmentEnd

open Aeneas Aeneas.Std Result entry entry.journal.publication
open Publication Publication.Trace ExitBatch V2.ExitOrder

namespace ExitSchedule

abbrev Key := Option Std.U64

inductive Stage where
  | running
  | publishing (key : Key) (trace : Edges) (todo : List ExitBatch.Event)
  | finished (key : Key) (automatic : Bool)
  | loaded

def Stage.phase : Stage → Phase
  | .running => .running
  | .publishing .. => .publishing
  | .finished .. => .finished
  | .loaded => .loaded

def Stage.key : Stage → Key
  | .running | .loaded => none
  | .publishing k .. | .finished k _ => k

def Accept (id : String) (g : Key) (ticket : closing.When) : Prop :=
  ticket = .Now id g ∨ ∃ k, ticket = .AfterGrace id k ∧
    closing.timer false id k = ok (some (.Now id g))

theorem explicit {s sweep id ticket out next key}
    (call : closing.remove s sweep id = ok (.Ok (ticket, out), next))
    (ready : Accept (decodeStr id) key ticket) :
    AttachmentEnd.statusOf s.session ≠ .running ∧
    next.exit_publication = s.exit_publication ∧ key = s.exit_publication := by
  obtain ⟨stopped, kept, when⟩ := AttachmentEnd.explicitTicket call
  refine ⟨stopped, kept, ?_⟩
  rcases ready with h | ⟨k, h, expiry⟩
  · grind
  · rw [AttachmentEnd.expiryTicket] at expiry
    simp at expiry
    grind

def Exclusion (stage : Stage) (actions : Edges) :=
  match stage with
  | .publishing _ trace _ =>
      let held := trace.items.takeWhile (fun e : Edge => match e with | .Publish => false | _ => true)
      ∀ k, Edge.Acquire k ∈ held → Edge.Release k ∉ held →
        Edge.Wait k ∉ actions.items
  | _ => True

structure Prefix (id : String) (expected : Option ExitBatch.Snapshot) (stage : Stage) (tickets : List Key) : Prop where
  publishing : ∀ k edges todo, stage = .publishing k edges todo →
    ∃ b : Batch, Observed id b ∧ expected = some b.last ∧ k = some b.key ∧
      edges = sectionEdges b.key (automatic b) ∧
      ∃ rest, todo = rest ++ [.SessionExited b.last] ∧
        ∀ e ∈ rest, Ordinary id (project e)
  stopped : tickets ≠ [] → stage.phase ≠ .running
  shared : ∀ k tr todo, stage = .publishing k tr todo → ∀ g ∈ tickets, g = k

theorem exclusion {id expected stage tickets gate edges events winner lock busy}
    (prefixValid : Prefix id expected stage tickets) (admitted : gate ∈ tickets)
    (retire : empty.withdraw id gate winner lock busy = ok (edges, events))
    (mutex : Exclusion stage edges) : stage.phase ≠ .publishing := by
  cases stage with
  | publishing k tr todo =>
    obtain ⟨b, _, _, rfl, rfl, _⟩ := prefixValid.publishing _ _ _ rfl
    have gateEq := prefixValid.shared _ _ _ rfl _ admitted
    subst gate
    rw [withdraw] at retire
    cases ok_injective retire
    exact fun _ => mutex b.key (by simp [sectionEdges]) (by simp [sectionEdges])
      (by simp [retirementEdges])
  | _ => simp [Stage.phase]

abbrev Map := Slots runner.Entry

inductive Schedule (id : String) (launched : Bool) (expected : Option ExitBatch.Snapshot) :
    Stage → List Key → Place → List Publication.Trace.Offer → Prop
  | start (here : launched = true) : Schedule id launched expected .running [] .listed []
  | loaded (prior : launched = false) : Schedule id launched expected .loaded [] .listed []
  | create {s : ExitBatch.Snapshot} (here : launched = true) (same : s.id = id) (m : Map) :
      Schedule id launched expected .running [] .listed [(m, .SessionCreated s)]
  | install {tickets place xs} (prev : Schedule id launched expected .running tickets place xs)
      {b : Batch} (observed : Observed id b) (actual : expected = some b.last)
      {name' auto key tr todo}
      (call : empty.critical b.key b.drain b.last = ok ((name', auto, key, tr), todo)) :
      Schedule id launched expected (.publishing key tr todo.items) tickets place xs
  | drain {tickets place xs key tr e todo}
      (prev : Schedule id launched expected (.publishing key tr (e :: todo)) tickets place xs)
      (more : todo ≠ []) (m : Map) (seen : visible m id = decide (place = .listed)) :
      Schedule id launched expected (.publishing key tr todo) tickets place (xs ++ [(m, e)])
  | finish {tickets place xs key tr s}
      (prev : Schedule id launched expected (.publishing key tr [.SessionExited s]) tickets place xs)
      (m : Map) :
      Schedule id launched expected (.finished key (V2.Publication.removeOnExit (Pages.project s))) tickets place
        (xs ++ [(m, .SessionExited s)])
  | request {stage tickets place xs} (prev : Schedule id launched expected stage tickets place xs)
      {s sweep sid ticket out next key} (same : decodeStr sid = id)
      (call : closing.remove s sweep sid = ok (.Ok (ticket, out), next))
      (status : stage.phase = .running → AttachmentEnd.statusOf s.session = .running)
      (seen : s.exit_publication = stage.key) (ready : Accept (decodeStr sid) key ticket) :
      Schedule id launched expected stage (key :: tickets) place xs
  | automatic {tickets place xs key} (prev : Schedule id launched expected (.finished key true) tickets place xs)
      (expiry : closing.timer false id none = ok (some (.Now id none))) :
      Schedule id launched expected (.finished key true) (none :: tickets) place xs
  | take {stage tickets xs} (prev : Schedule id launched expected stage tickets .listed xs)
      {gate} (admitted : gate ∈ tickets) {live : lifecycle.State} {handle lock busy edges events}
      (found : terminal (slots live id) = some handle)
      (retire : empty.withdraw id gate (terminal (slots live id)) lock busy = ok (edges, events))
      (mutex : Exclusion stage edges) :
      Schedule id launched expected stage tickets .taken xs
  | removed {stage tickets xs} (prev : Schedule id launched expected stage tickets .taken xs) (m : Map) :
      Schedule id launched expected stage tickets .removed (xs ++ [(m, .SessionRemoved id)])
  | offer {stage tickets place xs} (prev : Schedule id launched expected stage tickets place xs)
      {e m} (other : Ordinary id (project e)) (seen : visible m id = decide (place = .listed)) :
      Schedule id launched expected stage tickets place (xs ++ [(m, e)])

def cut (s : Stage) (tickets : List Key) (place : Place) : Cut :=
  ⟨s.phase, !tickets.isEmpty, place⟩

theorem refine {id launched expected stage tickets place xs}
    (schedule : Schedule id launched expected stage tickets place xs) :
    Prefix id expected stage tickets ∧ Run id launched (cut stage tickets place) (xs.map observe) := by
  induction schedule with
  | start here =>
    subst launched
    exact ⟨by constructor <;> simp, .initial⟩
  | loaded prior =>
    subst launched
    exact ⟨by constructor <;> simp, .initial⟩
  | create here same m => exact ⟨by constructor <;> simp, .created here (visible m) _ same⟩
  | @install tickets place xs prev b observed actual _ _ _ _ _ call ih =>
    obtain ⟨pending, run⟩ := ih
    have no : tickets = [] := by by_contra h; exact pending.stopped h rfl
    subst tickets
    rw [critical] at call
    cases ok_injective call
    refine ⟨⟨?_, by simp, by simp⟩, run.beginEnd rfl⟩
    intro k edges todo h
    cases h
    exact ⟨b, observed, actual, rfl, rfl, b.drain.val, rfl, observed.ordinary⟩
  | @drain tickets place xs key tr e todo prev more m seen ih =>
    obtain ⟨pending, run⟩ := ih
    obtain ⟨b, obs, actual, rfl, rfl, rest, eq, all⟩ := pending.publishing _ _ _ rfl
    cases rest with
    | nil => exact (more (List.cons.inj eq).2).elim
    | cons first rest =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      rw [List.map_append]
      refine ⟨⟨?_, pending.stopped, ?_⟩, run.offer (all _ (by simp)) seen⟩
      · intro k edges todo h
        cases h
        exact ⟨b, obs, actual, rfl, rfl, rest, rfl, fun _ h => all _ (List.mem_cons_of_mem _ h)⟩
      · intro _ _ _ h
        cases h
        exact pending.shared _ _ _ rfl
  | @finish tickets place xs key tr s prev m ih =>
    obtain ⟨pending, run⟩ := ih
    obtain ⟨b, obs, _, _, _, rest, eq, _⟩ := pending.publishing _ _ _ rfl
    have last := List.append_inj_right' (show [] ++ [proto.message.Event.SessionExited s] =
      rest ++ [.SessionExited b.last] from eq) rfl
    simp at last
    subst s
    have order := V2.Publication.exitThenRemoval [] (Pages.project b.last)
      (by simp [Pages.project, obs.status, Pages.status]) (by simpa [Pages.project] using obs.result)
    rw [List.map_append]
    exact ⟨by constructor <;> simp [Stage.phase], run.finish rfl (visible m) _ obs.same order.2⟩
  | request prev same call status seen ready ih =>
    obtain ⟨pending, run⟩ := ih
    obtain ⟨stopped, _, cloned⟩ := explicit call ready
    have notRunning := fun h => stopped (status h)
    refine ⟨⟨pending.publishing, fun _ => notRunning, ?_⟩, run.permit notRunning⟩
    intro k tr todo h g member
    rcases List.mem_cons.mp member with rfl | old
    · rw [cloned, seen, h]; rfl
    · exact pending.shared _ _ _ h g old
  | automatic prev expiry ih =>
    exact ⟨by constructor <;> simp [Stage.phase], ih.2.permit (by simp [cut, Stage.phase])⟩
  | take prev admitted found retire mutex ih =>
    have due : _ := List.ne_nil_of_mem admitted
    exact ⟨ih.1, ih.2.take (by simp [cut, due]) (exclusion ih.1 admitted retire mutex) rfl⟩
  | removed prev m ih =>
    rw [List.map_append]
    exact ⟨ih.1, ih.2.remove rfl (visible m)⟩
  | offer prev other seen ih =>
    rw [List.map_append]
    exact ⟨ih.1, ih.2.offer other seen⟩

private theorem offered {id launched expected stage tickets place xs}
    (schedule : Schedule id launched expected stage tickets place xs) :
    ∀ p ∈ xs, ∀ s, project p.2 = .sessionExited s → s.id = id → expected.map Pages.project = some s := by
  induction schedule with
  | start | loaded => simp
  | create => simp [project]
  | install _ _ _ _ ih | request _ _ _ _ _ _ ih | automatic _ _ ih | take _ _ _ _ _ ih => exact ih
  | removed _ _ ih =>
    intro p hp s h same
    rcases List.mem_append.mp hp with old | new
    · exact ih p old s h same
    · obtain rfl := List.mem_singleton.mp new
      simp [project] at h
  | offer prev other seen ih =>
    intro p hp s h same
    rcases List.mem_append.mp hp with old | new
    · exact ih p old s h same
    · obtain rfl := List.mem_singleton.mp new
      rw [h] at other
      exact (other same).elim
  | @drain tickets place xs key tr e todo prev more m seen ih =>
    intro p hp s h same
    rcases List.mem_append.mp hp with old | new
    · exact ih p old s h same
    · obtain rfl := List.mem_singleton.mp new
      obtain ⟨b, _, _, _, _, rest, eq, all⟩ := (refine prev).1.publishing _ _ _ rfl
      cases rest with
      | nil => exact (more (List.cons.inj eq).2).elim
      | cons first rest =>
        have other := all first (by simp)
        rw [← (List.cons.inj eq).1] at other
        change project e = _ at h
        rw [h] at other
        exact (other same).elim
  | @finish tickets place xs key tr t prev m ih =>
    intro p hp s h same
    rcases List.mem_append.mp hp with old | new
    · exact ih p old s h same
    · obtain rfl := List.mem_singleton.mp new
      obtain ⟨b, _, actual, _, _, rest, eq, _⟩ := (refine prev).1.publishing _ _ _ rfl
      have last := List.append_inj_right' (show [] ++ [proto.message.Event.SessionExited t] =
        rest ++ [.SessionExited b.last] from eq) rfl
      simp at last
      simp [project, last] at h
      rw [actual, ← h]; rfl

theorem payload {id launched expected stage tickets place xs}
    (schedule : Schedule id launched expected stage tickets place xs) (start : Nat)
    {view} (sent : V2.Publication.Event.sessionExited view ∈
      (V2.Publication.publications start (xs.map observe)).map V2.Publication.Numbered.event)
    (same : view.id = id) : expected.map Pages.project = some view := by
  rw [(V2.Publication.ordered start _).1] at sent
  obtain ⟨q, member, eq⟩ := List.mem_map.mp sent
  obtain ⟨p, prior, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  exact offered schedule p prior view eq same

end ExitSchedule

open ExitSchedule

namespace ExitBatch

open V2.OutputLog

def ends (history : drain.env.History) :=
  (history.calls.map OutputLog.call).filterMap fun
    | .ended handle result => some (handle, result)
    | _ => none

theorem created (state : lifecycle.State) (id : String) (fits : id.toByteArray.size ≤ Std.U32.max)
    (screen : Std.U64) (dir : Option marker.env.Path) (ps : List Poll) (flushed : Bool)
    (child : drain.env.Child) (e : V2.OutputLog.End) (room : e.raw.length ≤ Std.U64.max)
    (run : scan (some screen.val) false flushed (start dir.isSome) ps = some e) :
    let key := toStr id fits
    ∃ registered t history, lifecycle.register state ⟨id⟩ screen = ok registered ∧
      Life.lookup registered key (.ok screen.val) ∧
      drain.created ⟨(), screen, ()⟩ ⟨ps, flushed, false, []⟩ OutputLog.empty child
        (OutputLog.present dir.isSome) ⟨dir, []⟩ key =
        ok (t, OutputLog.joined OutputLog.empty (some screen), history) ∧
      ends history = [(screen.val, Follow.status (OutputLog.reaped child false))] := by
  intro key
  obtain ⟨registered, reg, _, _, found⟩ := Life.registerScreen state id screen fits
  obtain ⟨c, t, h, _, _, _, completed, calls⟩ :=
    OutputLog.created dir key screen ps flushed child e room run
  refine ⟨registered, t, h, reg, found, completed, ?_⟩
  unfold ends
  rw [calls]
  cases dir <;> cases flag : e.incomplete <;> simp [V2.OutputLog.created, flag]

theorem managed (state : lifecycle.State) (id : String) (fits : id.toByteArray.size ≤ Std.U32.max)
    (screen : Option Std.U64) (stop : lifecycle.CancellationToken) (watch : Std.U64)
    (dir : marker.env.Path) (ps : List Poll) (flushed : Bool)
    (child : drain.env.Child) (e : V2.OutputLog.End) (room : e.raw.length ≤ Std.U64.max)
    (run : scan (screen.map UScalar.val) true flushed (start true) ps = some e) :
    let key := toStr id fits
    ∃ registered t history, lifecycle.register_command state id screen stop ⟨none, watch⟩ = ok registered ∧
      Life.lookup registered key (match screen with
        | none => .error .noSuchSession | some handle => .ok handle.val) ∧
      drain.managed (OutputLog.screen screen) ⟨ps, flushed, false, []⟩ OutputLog.empty child
        () () ⟨some dir, []⟩ key =
        ok (t, OutputLog.joined (OutputLog.initial screen) screen, history) ∧
      ends history = screen.toList.map (fun handle => (handle.val, Follow.status child.supervised)) := by
  intro key
  obtain ⟨registered, reg, _, _, found⟩ := Life.registerCommand state id screen stop watch fits
  obtain ⟨c, t, h, _, _, _, completed, calls⟩ :=
    OutputLog.managed dir key ps screen flushed child e room run
  refine ⟨registered, t, h, reg, ?_, completed, ?_⟩
  · cases screen <;> exact found
  unfold ends
  rw [calls]
  cases screen <;> simp [V2.OutputLog.managed]


theorem source (s : lifecycle.Session) (v : lifecycle.Live) (e : lifecycle.proto.message.Exit)
    (stamp : String) (screen batch : Std.U64) (stopping : Bool)
    (history : drain.env.History) (handoff : ends history = [(screen.val, Life.exit e)])
    (live : s.body = .Live v)
    (fits : (v.term.effects.notices.val ++ v.term.effects.held.val).length ≤ Std.Usize.max)
    (revision : UScalar.inBounds .U64 (s.revision.val + 1))
    {c l xs ms} (reach : Reachable c l xs ms v.stream)
    (total : UScalar.inBounds .U64 xs.length)
    (seq : UScalar.inBounds .U64 (ms.length + 1))
    (room : UScalar.inBounds .Usize (ms.length - expired (xs.length - c.val) l.val ms + 1))
    (base : pages.Session) (term : pages.Screen)
    (titleLen : term.caption.utf8ByteSize ≤ Std.U32.max)
    (pathLen : term.path.utf8ByteSize ≤ Std.U32.max)
    (key : Std.U64) (events : alloc.vec.Vec Event)
    (effects : ∀ effect ∈ events.val, V2.ExitOrder.Ordinary s.id (project effect)) :
    ∃ snap next actions t, s.end e stamp = ok (snap, next) ∧
      lifecycle.ended s screen e stamp batch stopping [] = ok (next, actions) ∧
      actions.map Life.action =
        (V2.Lifecycle.endPlan screen.val batch.val s.id (Life.terminal s).onExit stopping (Life.exit e)).map some ∧
      (ExitSnapshot.page snap v.pid base term).to_proto false = ok t ∧
      ExitSnapshot.Payload s e stamp xs.length (ms.length + 1) t ∧
      let b : Batch := ⟨key, events, t⟩
      (sectionEdges key (automatic b)).items.filterMap
        (fun | .Install k => some k | _ => none) = (ends history).map (fun _ => key) ∧
      Observed s.id b ∧
      empty.critical key events t =
        ok ((s.id, automatic b, some key, sectionEdges key (automatic b)), append empty (items b)) ∧
      (∀ tickets place offers,
        Schedule s.id true (some t) .running tickets place offers →
        Schedule s.id true (some t)
          (.publishing (some key) (sectionEdges key (automatic b)) (items b)) tickets place offers) ∧
      ∀ stage tickets place offers,
        Schedule s.id true (some t) stage tickets place offers →
        ∀ start n view, (⟨n, .sessionExited view⟩ : V2.Publication.Numbered) ∈
          V2.Publication.publications start (offers.map observe) →
          view.id = s.id → view = Pages.project t ∧ view.status = .exited ∧
            view.exit = some (Life.exit e) ∧
            view.exit.toList.map (fun e => (screen.val, e)) = ends history ∧
            view.exitedAt = some stamp ∧
            view.cursor = ⟨xs.length, ms.length + 1⟩ := by
  obtain ⟨snap, next, actions, call, plan, eq⟩ :=
    Life.dispatch s screen e stamp batch stopping live fits revision reach total seq room
  obtain ⟨t, read, payload⟩ := ExitSnapshot.capture s v e stamp live fits revision reach total seq room
    call base term titleLen pathLen
  let b : Batch := ⟨key, events, t⟩
  have obs : Observed s.id b :=
    ⟨payload.id, payload.status, by change t.exit.isSome; rw [payload.exit]; rfl, effects⟩
  have started := critical empty key events t
  rw [payload.id] at started
  refine ⟨snap, next, actions, t, call, plan, eq, read, payload, ?_, obs, started,
    fun _ _ _ prev => prev.install obs rfl started, ?_⟩
  · rw [handoff]
    cases auto : automatic b <;> rfl
  intro stage tickets place offers schedule start n view sent same
  have matchView := ExitSchedule.payload schedule start
    (List.mem_map_of_mem (f := V2.Publication.Numbered.event) sent) same
  have actual := Option.some.inj matchView
  rw [← actual]
  exact ⟨rfl, by change Pages.status t.status = _; rw [payload.status]; rfl,
    payload.value, by simp [Pages.project, payload.value, handoff],
    payload.stamp, by simp [Pages.project, payload.offset, payload.marker]⟩

end ExitBatch
