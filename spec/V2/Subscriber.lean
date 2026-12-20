import V2.Refresh

namespace V2.Refresh

structure Cursor where
  epoch : String
  seq : Nat
  deriving DecidableEq, Repr

def cli (welcome : String) (after : Option Nat) (epoch : Option String) : Option Cursor :=
  after.map fun n => ⟨epoch.getD welcome, n⟩

inductive Fetch where
  | current
  | follow (sessions : List Session) (next : Option String)
  | list (after : Option String)
  deriving DecidableEq, Repr

def begin (reply : Subscription) : Fetch :=
  match reply.sessions with
  | some sessions => .follow sessions reply.next
  | none => if reply.gap then .list none else .current

def next (soFar : List Session) (page : Listed) :=
  (soFar ++ page.sessions, page.next)

def resume (cursor : Option Cursor) (reply : Subscription) : Cursor :=
  match cursor with
  | some last => if reply.gap then ⟨reply.epoch, reply.latest⟩ else last
  | none => ⟨reply.epoch, reply.latest⟩

theorem restart (prior : Cursor) (epoch : String) (cut : Journal.Cut) (fresh : prior.epoch ≠ epoch) :
    Journal.subscribe cut epoch false (some prior.seq) (some prior.epoch) = .gap ∧
    resume (some prior) (subscription epoch cut (.inr true)) = ⟨epoch, cut.latest⟩ ∧
    begin (subscription epoch cut (.inr true)) = .list none :=
  ⟨Journal.restart cut fresh prior.seq, rfl, rfl⟩

theorem replay (prior : Cursor) (cut : Journal.Cut) :
    resume (some prior) (subscription prior.epoch cut (.inr false)) = prior ∧
    begin (subscription prior.epoch cut (.inr false)) = .current :=
  ⟨rfl, rfl⟩

def advance (cursor : Cursor) (change : Change) : Cursor := {cursor with seq := change.seq}

theorem applied (initial : Cursor) (xs : List Change) :
    xs.foldl advance initial =
      ⟨initial.epoch, (xs.getLast?.map Change.seq).getD initial.seq⟩ := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases xs <;> rfl

end V2.Refresh
