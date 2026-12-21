import V2.Opening

namespace V2.Client.Handshake

inductive State where
  | opening | history | live | ended
  deriving DecidableEq, Repr

def offer (state : State) (previous : Opening.Resume) :=
  if state = .live then some previous else none

def reopen (state : State) (previous : Opening.Resume) (server : String) (latest : Nat) :=
  Opening.candidate server latest (offer state previous)

theorem restart (saved : Opening.Resume) (server : String) (latest : Nat)
    (different : server ≠ saved.incarnation) :
    offer .live saved = some saved ∧ reopen .live saved server latest = .ok none := by
  simp [offer,reopen,Opening.candidate,Ne.symm different]

theorem eligible (saved : Opening.Resume) (latest : Nat) (notFuture : saved.cursor.marker ≤ latest) :
    reopen .live saved saved.incarnation latest = .ok (some saved.cursor) := by
  simp [reopen,offer,Opening.candidate,Nat.not_lt.mpr notFuture]

inductive Decision where
  | resume | missing | create | configure | bootstrap
  deriving DecidableEq

def decision (state : State) (length : Option Nat) (created configured : Bool) : Decision :=
  match length with
  | none => if state = .live then .resume else .missing
  | some _ => if !created then .create else if !configured then .configure else .bootstrap

theorem resume (state : State) (created configured : Bool) :
    decision state none created configured = (if state = .live then .resume else .missing) := rfl

theorem zero (state : State) :
    decision state (some 0) true true = .bootstrap ∧ decision state none true true ≠ .bootstrap := by
  cases state <;> decide

end V2.Client.Handshake
