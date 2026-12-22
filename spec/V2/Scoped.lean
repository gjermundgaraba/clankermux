import V2.WebMount
import V2.Replay
import V2.Welcome
import V2.SnapshotCapture

namespace V2.Client.Scoped

open Opening

def fresh (r : Request) (s : Opening.Session) : Opening.Admission :=
  ⟨r.session, false, none, effect r s.running⟩

theorem writable {ctx : Context} {r : Request} {s : Opening.Session}
    (scope : ctx.authority = .interact (some r.session))
    (engine : ctx.engine = some ctx.expected) (space : s.count < ctx.limit)
    (usable : r.viewport.any (fun v => decide (¬ Size.valid v.dimensions)) = false)
    (write : r.readOnly = false) (initial : r.resume = none) :
    process ctx .free false (some r) (some s) = .ok (fresh r s) := by
  cases r
  subst_vars
  simp at usable
  simp [fresh, process, preflight, decode, authorize, Access.openDecision, scope,
    Authority.scope, validate, engine, Opening.accept, bind, Except.bind, pure, Except.pure,
    Nat.not_le.mpr space, candidate, usable]

theorem offered {ctx : Context} {r : Request} {s : Opening.Session} (c : Cursor)
    (scope : ctx.authority = .interact (some r.session))
    (engine : ctx.engine = some ctx.expected) (space : s.count < ctx.limit)
    (usable : r.viewport.any (fun v => decide (¬ Size.valid v.dimensions)) = false)
    (write : r.readOnly = false) (ended : s.running = false)
    (prior : c.marker ≤ s.latest) :
    let next := {r with resume := Handshake.offer .live ⟨ctx.incarnation, c⟩}
    process ctx .free false (some next) (some s) =
      .ok ⟨r.session, false, some c, .none⟩ := by
  simp at usable
  have valid := Handshake.eligible ⟨ctx.incarnation, c⟩ s.latest prior
  simp [Handshake.reopen] at valid
  simp [process, preflight, decode, authorize, Access.openDecision, scope,
    Authority.scope, validate, engine, Opening.accept, bind, Except.bind, pure, Except.pure,
    Nat.not_le.mpr space, usable, effect, ended, valid, write]

def run (c : Cursor) (events : List StreamEvent) : Replay :=
  play ⟨c, false, [], [], none⟩ (attempts events)

private theorem monotone {limit start finish events} (ok : track limit start events = some finish) :
    start.offset ≤ finish.offset ∧ start.marker ≤ finish.marker ∧ (start = finish → events = []) := by
  induction events generalizing start with
  | nil => simp [track] at ok; subst_vars; simp
  | cons e rest ih =>
    cases e <;> simp only [track] at ok <;> split at ok <;> try contradiction
    all_goals
      obtain ⟨bytes, markers, _⟩ := ih ok
      simp only at bytes markers
      refine ⟨by omega, by omega, ?_⟩
      intro eq
      subst finish
      omega

theorem unchanged {limit start events} (tracked : track limit start events = some start) :
    events = [] := (monotone tracked).2.2 rfl

private theorem terminal {limit finish events} (s : Replay) (live : s.ended = false)
    (clean : s.failure = none) (tracked : track limit s.cursor events = some finish)
    {m : Marker} (last : m.offset = finish.offset ∧ m.seq = finish.marker)
    (records : events.flatMap StreamEvent.records = [m]) (exit : Exit) (code : m.kind = .exited exit) :
    Playable false (attempts events) events ∧ (play s (attempts events)).ended = true := by
  induction events generalizing s with
  | nil => contradiction
  | cons e rest ih =>
    change track limit s.cursor ([e] ++ rest) = some finish at tracked
    rw [track_append] at tracked
    obtain ⟨mid, first, tail⟩ := Option.bind_eq_some_iff.mp tracked
    obtain ⟨pos, ok⟩ := follows limit s.cursor mid e first
    let next := s.next ⟨some e, true⟩
    have step : next.failure = none ∧ next.ended = exits e ∧ next.cursor = mid := by
      simp [next, Replay.next, clean, live, ok, pos]
    change Playable false (attempts (e :: rest)) (e :: rest) ∧ (play next (attempts rest)).ended = true
    cases e with
    | output =>
      obtain ⟨read, done⟩ := ih next step.2.1 step.1 (step.2.2.symm ▸ tail) records
      exact ⟨.read read, done⟩
    | marker r =>
      cases (List.cons.inj records).1
      simp [track] at first
      have same : mid = finish := by
        rw [← first.2, ← first.1.1, last.1, last.2]
      cases (monotone tail).2.2 same
      refine ⟨.read .empty, ?_⟩
      change next.ended = true
      rw [step.2.1]
      cases m; simp_all [exits]

structure Applied (start stop : Cursor) (events : List StreamEvent)
    (bytes : List UInt8) (markers : List Marker) (ended : Bool) : Prop where
  playable : Playable false (attempts events) events
  clean : (run start events).failure = none
  cursor : (run start events).cursor = stop
  fired : (run start events).fired = events
  data : events.flatMap StreamEvent.payload = bytes
  records : events.flatMap StreamEvent.records = markers
  terminal : (run start events).ended = ended

private theorem complete {before : History} {tail : List UInt8} {exit : Exit} {limit budget events finish}
    (served : ((before.write tail).mark (.exited exit)).Serves limit budget before.cursor events finish)
    (enough : tail.length ≤ budget) :
    finish = ((before.write tail).mark (.exited exit)).cursor ∧
    Applied before.cursor finish events tail
      [⟨before.cursor.marker + 1, (before.write tail).cursor.offset, .exited exit⟩] true := by
  have bounded := served.origin.2.2.1
  simp [History.mark, History.write, History.cursor] at bounded
  obtain ⟨endAt, bytes, records⟩ := served.all (by
    simp only [History.mark, History.write, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨fun m h => Nat.le_trans (bounded m h) (by simp), Nat.le_refl _⟩)
    (by simpa [History.mark, History.write, History.cursor] using enough)
  subst finish
  simp [History.mark, History.write, History.cursor] at bytes records
  obtain ⟨ready, ended⟩ := terminal ⟨before.cursor, false, [], [], none⟩ rfl rfl served.tracked
    (by simp [History.mark, History.write, History.cursor]) records exit rfl
  have success := progress ⟨before.cursor, false, [], [], none⟩ (attempts events) events
    limit _ ready rfl served.tracked
  exact ⟨rfl, ready, success.1, success.2.1, success.2.2, bytes,
    by simpa [History.cursor, History.write] using records, ended⟩

def observed {Frame : Type} (render : List UInt8 → Frame) (result : Replay) :
    Option (WebMount.Notice Frame) :=
  match (result.fired.flatMap StreamEvent.records).getLast? with
  | some ⟨_, _, .exited exit⟩ => some (.observed (render (result.fired.flatMap StreamEvent.payload)) exit)
  | _ => none

open WebMount (follow releases)

theorem observe {before : History} {tail : List UInt8} {exit : Exit} {limit budget events finish}
    (served : ((before.write tail).mark (.exited exit)).Serves limit budget before.cursor events finish)
    (enough : tail.length ≤ budget) {Frame : Type} (render : List UInt8 → Frame)
    (later : List (WebMount.Notice Frame)) :
    let output := run before.cursor events
    let stop := ((before.write tail).mark (.exited exit)).cursor
    finish = stop ∧ output.failure = none ∧ output.cursor = stop ∧ output.ended = true ∧
      output.fired = events ∧ output.fired.flatMap StreamEvent.payload = tail ∧
      ∃ notice, observed render output = some notice ∧
        follow .watching (notice :: later) =
          (if later.any releases then .detached else .final (render tail) exit, false) := by
  dsimp only
  obtain ⟨endAt, replay⟩ := complete served enough
  subst finish
  refine ⟨rfl, replay.clean, replay.cursor, replay.terminal, replay.fired,
    by rw [replay.fired, replay.data], .observed (render tail) exit, ?_, WebMount.keeps _ _ _⟩
  simp [observed, replay.fired, replay.records, replay.data]

def snapshot (screen : Nat) (view : V2.Session) : Option (WebMount.Notice Nat) :=
  if view.status = .exited then view.exit.map (.observed screen ·) else none

theorem replaced {encodes screen view cut} (captured : SnapshotCapture.Coherent encodes screen view cut)
    {id : String} {h : History} {e : Exit} (target : view.id = id)
    (position : view.cursor = (h.mark (.exited e)).cursor)
    (status : view.status = .exited) (code : view.exit = some e)
    (later : List (WebMount.Notice Nat)) :
    cut.session.id = id ∧ cut.cursor = (h.mark (.exited e)).cursor ∧
    ∃ notice, snapshot screen cut.session = some notice ∧
      follow .watching (notice :: later) =
        (if later.any releases then .detached else .final screen e, false) := by
  rw [captured.metadata]
  exact ⟨target, captured.position.trans position, .observed screen e,
    by simp [snapshot, Session.view, status, code], WebMount.keeps _ _ _⟩

theorem decision (before : History) (tail : List UInt8) (exit : Exit) (ring markers : Nat) :
    let h := (before.write tail).mark (.exited exit)
    h.bootstrap (h.minimumTail ring markers) (some before.cursor) =
      if before.cursor.covers (h.minimumTail ring markers) then
        .resume before.cursor else .snapshot h.cursor := by
  intro h
  have fits : before.cursor.offset ≤ h.bytes.length := by
    simp [History.cursor, h, History.write, History.mark]
  have seq : before.cursor.marker ≤ h.markers.length := by
    simp [History.cursor, h, History.write, History.mark]
  simp [History.bootstrap, fits, seq]

private theorem writes {events : List StreamEvent} (plain : events.flatMap StreamEvent.records = []) :
    Playable false (attempts events) events := by
  induction events with
  | nil => exact .empty
  | cons event rest ih =>
    cases event with
    | marker => contradiction
    | output => exact .read (ih plain)

private theorem still (events : List StreamEvent) (plain : events.flatMap StreamEvent.records = [])
    (c ops fired failure) : (play ⟨c, false, ops, fired, failure⟩ (attempts events)).ended = false := by
  induction events generalizing c ops fired failure with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | marker => contradiction
    | output off chunk =>
      change (play ((Replay.mk c false ops fired failure).next ⟨some (.output off chunk), true⟩) (attempts rest)).ended = false
      cases failure <;> simp [Replay.next, exits] <;> exact ih plain _ _ _ _

theorem applied {bytes : List UInt8} {limit budget events finish}
    (delivered : History.Serves ⟨bytes, []⟩ limit budget ⟨0,0⟩ events finish)
    (enough : bytes.length ≤ budget) :
    let output := run ⟨0,0⟩ events
    output.failure = none ∧ output.cursor = ⟨bytes.length, 0⟩ ∧ output.ended = false ∧
    output.fired.flatMap StreamEvent.payload = bytes := by
  intro output
  obtain ⟨endAt, exactBytes, records⟩ := delivered.all (by simp) (by simpa)
  have good := progress ⟨⟨0,0⟩, false, [], [], none⟩ (attempts events) events limit finish
    (writes records) rfl delivered.tracked
  exact ⟨good.1, good.2.1.trans endAt, still _ records _ _ _ _, by
    have fired : output.fired = events := good.2.2
    rw [fired]; exact exactBytes⟩

theorem join {h : History} {limit a b c mid stop first rest}
    (left : h.Serves limit a c first mid) (right : h.Serves limit b mid rest stop) :
    h.Serves limit (a + b) c (first ++ rest) stop := by
  refine ⟨left.toDelivers.append right.toDelivers, ?_, right.ties⟩
  rw [right.progress, left.progress]
  omega

def Outcome (before : History) (tail : List UInt8) (exit : Exit) (budget : Nat)
    (events : List StreamEvent) (stop : Cursor) : Prop :=
  let full := before.write tail
  if tail.length ≤ budget then
    stop = (full.mark (.exited exit)).cursor ∧
    Applied before.cursor stop events tail
      [⟨before.cursor.marker + 1, full.cursor.offset, .exited exit⟩] true
  else
    stop = ⟨before.cursor.offset + budget, before.cursor.marker⟩ ∧
    Applied before.cursor stop events (tail.take budget) [] false

theorem outcome {before : History} {tail : List UInt8} {exit limit budget events stop}
    (served : ((before.write tail).mark (.exited exit)).Serves limit budget before.cursor events stop) :
    Outcome before tail exit budget events stop := by
  unfold Outcome
  dsimp only
  split
  · exact complete served (by assumption)
  · rename_i short
    have off : stop.offset = before.bytes.length + budget := by
      simpa [History.mark, History.write, History.cursor, Nat.min_eq_right (Nat.le_of_not_ge short)]
        using served.progress
    have seen := served.aligned.2.2.1
    have hi := served.aligned.2.1
    have records := served.markers
    simp only [History.mark, History.write, History.cursor, List.length_append, List.length_singleton,
      List.drop_left] at seen hi records
    have count : stop.marker = before.markers.length := by
      by_cases done : before.markers.length < stop.marker
      · have bound := seen ⟨before.markers.length + 1, before.bytes.length + tail.length, .exited exit⟩
          (by rw [List.take_of_length_le (by simp; omega)]; simp)
        dsimp only at bound
        omega
      · have := congrArg List.length records
        simp only [List.length_append, List.length_drop, List.length_singleton] at this
        omega
    rw [count, List.drop_left] at records
    have empty := List.append_cancel_right (show events.flatMap StreamEvent.records ++ _ = [] ++ _ from records.symm)
    have valid := writes empty
    obtain ⟨clean, pos, fired⟩ := progress ⟨before.cursor, false, [], [], none⟩
      _ _ _ _ valid rfl served.tracked
    have bytes := served.bytes
    simp only [History.mark, History.write, History.cursor, off, ← List.drop_drop, List.drop_left] at bytes
    refine ⟨by cases stop; exact V2.Cursor.mk.injEq .. |>.mpr ⟨off, count⟩, valid, clean, pos, fired, ?_, empty, ?_⟩
    · exact List.append_cancel_right (bytes.symm.trans (List.take_append_drop budget tail).symm)
    · exact still events empty _ _ _ _

end V2.Client.Scoped
