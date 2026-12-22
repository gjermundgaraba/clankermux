import V2.Receive

namespace V2.Client

def exits : StreamEvent → Bool
  | .marker ⟨_,_,.exited _⟩ => true
  | _ => false

inductive Stop where
  | outside
  | malformed
  | turn (status : TurnStatus)
  deriving DecidableEq

structure Replay where
  cursor : Cursor
  ended : Bool
  work : List Work
  fired : List StreamEvent
  failure : Option Stop
  deriving DecidableEq

structure Attempt where
  body : Option StreamEvent
  resized : Bool
  deriving DecidableEq

def Replay.next (s : Replay) (q : Attempt) : Replay :=
  if s.failure.isSome then s
  else if s.ended then {s with failure := some .outside}
  else match q.body with
  | none => {s with failure := some .malformed}
  | some e =>
    let plan := accept s.cursor e true q.resized
    let done := plan.status = .applied
    ⟨plan.cursor, decide done && exits e, s.work ++ plan.operation.toList,
      if done then s.fired ++ [e] else s.fired, if done then none else some (.turn plan.status)⟩

def play (s : Replay) (xs : List Attempt) := xs.foldl Replay.next s

theorem stopped (s : Replay) (xs : List Attempt) (halt : s.failure.isSome) : play s xs = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have fixed : s.next x = s := by simp [Replay.next,halt]
    simpa only [play,List.foldl_cons,fixed] using ih

theorem terminalTail (s : Replay) (x : Attempt) (xs : List Attempt) (halt : s.failure = none)
    (ended : s.ended) :
    play s (x::xs) = {s with failure := some .outside} := by
  have fixed : s.next x = {s with failure := some .outside} := by simp [Replay.next,halt,ended]
  change play (s.next x) xs = _
  rw [fixed]; exact stopped _ _ rfl

theorem spent (s : Replay) (q : Attempt) :
    (s.next q).cursor.marker ≤ s.cursor.marker + 1 := by
  unfold Replay.next
  split
  · simp
  split
  · simp
  cases q.body with
  | none => simp
  | some e =>
    rcases e with ⟨off,bytes⟩ | ⟨seq,off,kind⟩
    · simp [accept];split <;> simp
    · simp [accept];split
      · simp
      · next ok =>
        simp at ok
        cases kind <;> simp [ok.2]

private theorem initial (s : Replay) (xs : List Attempt) (ok : (play s xs).failure = none) :
    s.failure = none := by
  cases h : s.failure with
  | none => rfl
  | some e =>
    rw [stopped s xs (by simp [h])] at ok
    exact h.symm.trans ok

private theorem valid (s : Replay) (q : Attempt) (ok : (s.next q).failure = none) :
    ∃ e, q.body = some e ∧ (s.next q).fired = s.fired ++ [e] ∧
      (s.next q).cursor = (accept s.cursor e true true).cursor := by
  have clean := initial s [q] ok
  cases mode : s.ended <;> cases body : q.body <;>
    simp [Replay.next,clean,mode,body] at ok ⊢
  rename_i event
  rcases event with ⟨_,_⟩ | ⟨_,_,(_|_)⟩ <;>
    simp [accept] at ok ⊢ <;> split at ok <;> simp_all

theorem tracks (s : Replay) (xs : List Attempt) (limit : Nat) (final : Cursor)
    (ok : (play s xs).failure = none)
    (aligned : track limit s.cursor (xs.filterMap (·.body)) = some final) :
    (play s xs).cursor = final ∧
    (play s xs).fired = s.fired ++ xs.filterMap (·.body) := by
  induction xs generalizing s with
  | nil => simpa [play,track] using aligned
  | cons q xs ih =>
    have first := initial (s.next q) xs ok
    obtain ⟨e,value,calls,next⟩ := valid s q first
    rw [List.filterMap_cons,value] at aligned
    change track limit s.cursor ([e] ++ xs.filterMap (·.body)) = some final at aligned
    rw [track_append] at aligned
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp aligned
    have cursor := next.trans (follows limit s.cursor mid e one).1
    rw [← cursor] at rest
    obtain ⟨last,sent⟩ := ih (s.next q) ok rest
    refine ⟨last,?_⟩
    change (play (s.next q) xs).fired = _
    rw [sent,calls]
    simp [value]

inductive Playable : Bool → List Attempt → List StreamEvent → Prop
  | empty {ended} : Playable ended [] []
  | read {e xs events} (tail : Playable (exits e) xs events) :
      Playable false (⟨some e,true⟩ :: xs) (e :: events)

def attempts (events : List StreamEvent) : List Attempt :=
  events.map (fun e => ⟨some e, true⟩)

theorem playable (ended : Bool) (events : List StreamEvent) :
    Playable ended (attempts events) events ↔
      (run (if ended then .exited else .streaming) (events.map StreamEvent.tag)).isSome := by
  unfold attempts
  induction events generalizing ended with
  | nil => exact ⟨fun _ => rfl, fun _ => .empty⟩
  | cons e rest ih =>
    cases ended with
    | true =>
      constructor
      · intro impossible; cases impossible
      · simp [run,step]
    | false =>
      have tail := ih (exits e)
      simp only [List.map_cons]
      rw [show run (if false then .exited else .streaming) (e.tag :: rest.map StreamEvent.tag) =
            run (if exits e then .exited else .streaming) (rest.map StreamEvent.tag) from by
          rcases e with ⟨_,_⟩ | ⟨_,_,(_|_)⟩ <;> rfl, ← tail]
      constructor
      · intro legal; cases legal; assumption
      · exact Playable.read

theorem progress (s : Replay) (xs : List Attempt) (events : List StreamEvent)
    (limit : Nat) (final : Cursor) (ready : Playable s.ended xs events)
    (clean : s.failure = none) (aligned : track limit s.cursor events = some final) :
    (play s xs).failure = none ∧ (play s xs).cursor = final ∧
    (play s xs).fired = s.fired ++ events := by
  generalize state : s.ended = ended at ready
  induction ready generalizing s with
  | empty => simpa [play,clean,track] using aligned
  | @read e qs es tail ih =>
    change track limit s.cursor ([e] ++ es) = some final at aligned
    rw [track_append] at aligned
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp aligned
    obtain ⟨cursor,success⟩ := follows limit s.cursor mid e one
    let next := s.next ⟨some e,true⟩
    have step : next.failure = none ∧ next.ended = exits e ∧
        next.cursor = mid ∧ next.fired = s.fired ++ [e] := by
      simp [next,Replay.next,clean,state,success,cursor]
    rw [← step.2.2.1] at rest
    have seq := ih next step.1 rest step.2.1
    rw [step.2.2.2,List.append_assoc] at seq
    exact seq

end V2.Client
