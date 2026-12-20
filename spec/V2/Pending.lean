import V2.Access

namespace V2.Pending

structure State where
  serial : Nat
  active : Int → Option Nat

def empty : State := ⟨0, fun _ => none⟩

structure Claim where
  id : Int
  generation : Nat
  deriving DecidableEq, Repr

def register (s : State) (id : Int) : Claim × State :=
  let generation := s.serial + 1
  (⟨id, generation⟩, ⟨generation, fun i => if i = id then some generation else s.active i⟩)

def remove (s : State) (id : Int) : State :=
  {s with active := fun i => if i = id then none else s.active i}

inductive Terminal where
  | answer (id : Int)
  | reject (id : Int) (code : ErrorCode)
  | cancelled (caller : Int) (found : Bool)
  deriving DecidableEq, Repr

def finish (s : State) (c : Claim) (error : Option ErrorCode) : List Terminal × State :=
  if s.active c.id = some c.generation then
    ([match error with
       | none => .answer c.id
       | some code => .reject c.id code], remove s c.id)
  else ([], s)

def cancel (s : State) (caller target : Int) : List Terminal × State :=
  if (s.active target).isSome then
    ([.reject target .cancelled, .cancelled caller true], remove s target)
  else ([.cancelled caller false], s)

def disconnect (s : State) : State := {s with active := fun _ => none}

def cancellable (method : Method) (armed : Bool) : Bool :=
  match method with
  | .wait | .follow => true
  | .send => armed
  | _ => false

def ticket (s : State) (id : Int) (method : Method) (armed : Bool) : Option (Claim × State) :=
  if cancellable method armed then some (register s id) else none

def retired (s : State) (c : Claim) : Prop :=
  c.generation ≤ s.serial ∧ s.active c.id ≠ some c.generation

theorem winner (s : State) (target caller : Int) (gen : Nat) (live : s.active target = some gen) :
    cancel s caller target = ([.reject target .cancelled, .cancelled caller true], remove s target) := by
  simp [cancel, live]

theorem inactive (s : State) (c : Claim) (out : Option ErrorCode) (old : retired s c) :
    finish s c out = ([], s) := by
  simp [finish, old.2]

theorem completed (s : State) (c : Claim) (out : Option ErrorCode) (caller : Int) :
    let next := (finish s c out).2
    s.active c.id = some c.generation → cancel next caller c.id = ([.cancelled caller false], next) := by
  intro next h
  simp [next, cancel, finish, remove, h]

inductive Action where
  | start (id : Int)
  | finish (claim : Claim) (error : Option ErrorCode)
  | cancel (id target : Int)
  | disconnect

def step (s : State) : Action → State
  | .start id => (register s id).2
  | .finish c e => (finish s c e).2
  | .cancel caller target => (cancel s caller target).2
  | .disconnect => disconnect s

private theorem removeOld (s : State) (c : Claim) (old : retired s c) (target : Int) :
    retired (remove s target) c := by
  refine ⟨old.1, ?_⟩
  simp [remove, old.2]

theorem persists (s : State) (c : Claim) (old : retired s c) (action : Action) :
    retired (step s action) c := by
  cases action with
  | start id =>
    have h : s.serial + 1 ≠ c.generation := Nat.ne_of_gt (Nat.lt_succ_of_le old.1)
    refine ⟨Nat.le_succ_of_le old.1, ?_⟩
    simp only [step, register]
    split <;> simp [h, old.2]
  | finish _ _ => simp only [step, finish]; split <;> first | exact old | exact removeOld s c old _
  | cancel _ _ => simp only [step, cancel]; split <;> first | exact old | exact removeOld s c old _
  | disconnect => exact ⟨old.1, by simp [step, disconnect]⟩

theorem noLateReply (s : State) (c : Claim) (caller : Int)
    (issued : c.generation ≤ s.serial) (actions : List Action) (out : Option ErrorCode) :
    let next := actions.foldl step (cancel s caller c.id).2
    finish next c out = ([], next) := by
  apply inactive
  have first : retired (cancel s caller c.id).2 c := by
    unfold cancel
    split
    · exact ⟨issued, by simp [remove]⟩
    · rename_i absent
      simp at absent
      exact ⟨issued, by simp [absent]⟩
  generalize (cancel s caller c.id).2 = initial at *
  clear issued
  induction actions generalizing initial with
  | nil => exact first
  | cons a rest ih => exact ih _ (persists _ c first a)

theorem reuse (s : State) (id caller : Int) (out : Option ErrorCode) :
    let (old, registered) := register s id
    let (replies, cancelled) := cancel registered caller id
    let (fresh, current) := register cancelled id
    replies = [.reject id .cancelled, .cancelled caller true] ∧ old ≠ fresh ∧
      finish current old out = ([], current) ∧ (finish current fresh none).1 = [.answer id] := by
  simp [register, cancel, remove, finish]



structure Send (W T C : Type) where
  id : Int
  cursor : C
  wait : Option (Claim × W × T)

def queued {W T C : Type} (s : State) (id : Int) (cursor : C) (armed : Option (W × T)) :
    Send W T C × State :=
  match armed with
  | none => (⟨id, cursor, none⟩, s)
  | some wt =>
    let (c, next) := register s id
    (⟨id, cursor, some (c, wt)⟩, next)

inductive Progress (W T C : Type) where
  | finish (claim : Claim) (error : ErrorCode)
  | reject (id : Int) (error : ErrorCode)
  | reply (id : Int) (cursor : C)
  | spawn (claim : Claim) (waiter : W) (timeout : T) (cursor : C)

def acknowledge {W T C : Type} (send : Send W T C) (written : Bool) : Progress W T C :=
  match send.wait, written with
  | none, false => .reject send.id .internal
  | none, true => .reply send.id send.cursor
  | some (c, _, _), false => .finish c .internal
  | some (c, waiter, timeout), true => .spawn c waiter timeout send.cursor

theorem plain {W T C : Type} (s : State) (id caller : Int) (cursor : C)
    (free : s.active id = none) :
    let (sent, after) := queued (W := W) (T := T) s id cursor none
    after = s ∧ sent.wait = none ∧
      cancel after caller id = ([.cancelled caller false], s) ∧
      acknowledge sent false = .reject id .internal ∧ acknowledge sent true = .reply id cursor := by
  simp [queued, cancel, free, acknowledge]

theorem armed {W T C : Type} (s : State) (id caller : Int) (cursor : C) (w : W) (timeout : T) :
    let (sent, after) := queued s id cursor (some (w, timeout))
    let c := (register s id).1
    (cancel after caller id).1 = [.reject id .cancelled, .cancelled caller true] ∧
      acknowledge sent false = .finish c .internal ∧
      acknowledge sent true = .spawn c w timeout cursor := by
  simp [queued, register, cancel, acknowledge]

structure Chain (T : Type) where
  last : Option T

def schedule (s : Chain T) (task : T) : Option T × Chain T := (s.last, ⟨some task⟩)

def permitted (previous : Option T) (joined : T → Bool) : Bool :=
  previous.all joined

theorem sameSession (s : Chain T) (earlier later : T) (joined : T → Bool) :
    let next := (schedule s earlier).2
    permitted (schedule next later).1 joined = joined earlier := by
  simp [schedule, permitted]

def answerId : Terminal → Int
  | .answer id | .reject id _ | .cancelled id _ => id

def settle (owed : List Int) (out : Terminal) := owed.erase (answerId out)

theorem plainOutstanding (id inspect caller : Int)
    (diff : id ≠ inspect) (other : id ≠ caller) :
    let send := [id]
    let seen := settle (send ++ [inspect]) (.answer inspect)
    let asked := settle (seen ++ [caller]) (.cancelled caller false)
    seen = send ∧ asked = send ∧ settle asked (.reject id .internal) = [] := by
  simp [settle, answerId, diff, other]

end V2.Pending
