import V2.Publication
import V2.PagesText

namespace V2.Publication

inductive Notice (Report Prompt : Type) where
  | report (value : Report)
  | prompt (kind : Prompt) (changed : Bool)
  | started (changed : Bool)
  | ended (exit : Option Int) (changed : Bool)
  | bell (tick : Nat)
  | notification (title body : String)
  | progress (state : Progress) (amount : Option Nat)

inductive Action (Report Prompt : Type) where
  | report (value : Report) (time : String)
  | prompt (kind : Prompt) (offset : Nat)
  | markStart (offset : Nat)
  | markEnd (exit : Option Int) (offset : Nat)
  | emit (event : Event)
  | announce

structure Effects (Report Prompt : Type) where
  lastBell : Option Nat
  changed : Bool
  actions : List (Action Report Prompt)

variable {R P : Type}

def effect (id now : String) (textLimit : Nat) (s : Effects R P)
    (item : Nat × Notice R P) : Effects R P :=
  let offset := item.1
  let add (ops : List (Action R P)) (changed := false) : Effects R P :=
    { s with changed := s.changed || changed, actions := s.actions ++ ops }
  match item.2 with
  | .report r => add [.report r now] true
  | .prompt kind changed => add [.prompt kind offset] changed
  | .started changed => add [.markStart offset, .emit (.commandStarted id offset)] changed
  | .ended exit changed => add [.markEnd exit offset, .emit (.commandEnded id offset exit)] changed
  | .bell tick =>
    if bellDue s.lastBell tick then
      { s with lastBell := some tick, actions := s.actions ++ [.emit (.bell id)] }
    else s
  | .notification title body =>
    add [.emit (.notification id (truncate title textLimit) (truncate body textLimit))] false
  | .progress state n => add [.emit (.progress id state n)] false

def finish (s : Effects R P) :=
  if s.changed then s.actions ++ [.announce] else s.actions

def flush (id now : String) (textLimit : Nat) (s : Effects R P) (xs : List (Nat × Notice R P)) :=
  let after := xs.foldl (effect id now textLimit) s
  (after.lastBell, finish after)

theorem notification (s : Effects R P) (id now : String) (limit offset : Nat) (title body : String) :
    let t := effect id now limit s (offset, .notification title body)
    ∃ x y, t.actions = s.actions ++ [.emit (.notification id x y)] ∧
      x.utf8ByteSize ≤ limit ∧ y.utf8ByteSize ≤ limit := by
  exact ⟨_, _, rfl, truncate_le .., truncate_le ..⟩

theorem bellWindow (id now : String) (limit t : Nat) :
    flush id now limit (R := Unit) (P := Unit) ⟨none, false, []⟩
      [(1, .bell t), (2, .bell (t + 99999999)), (3, .bell (t + 100000000))] =
      (some (t + 100000000), [.emit (.bell id), .emit (.bell id)]) := by
  simp [flush, effect, finish, bellDue]

theorem reportBeforeAnnouncement (id now : String) (limit : Nat) (r : R) (exit : Option Int) :
    flush id now limit (P := Unit) ⟨none, false, []⟩
      [(1, .report r), (5, .ended exit false)] =
      (none, [.report r now, .markEnd exit 5, .emit (.commandEnded id 5 exit), .announce]) := by
  rfl

end V2.Publication
