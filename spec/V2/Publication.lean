import V2.EventKind
import V2.AttachmentEnd
import V2.Journal
import V2.PagesSession

namespace V2.Publication

inductive Progress where
  | remove | set | error | indeterminate | pause
  deriving DecidableEq, Repr

def Progress.name : Progress → String
  | .remove => "remove"
  | .set => "set"
  | .error => "error"
  | .indeterminate => "indeterminate"
  | .pause => "pause"

inductive Event where
  | sessionCreated (session : Session)
  | sessionChanged (session : Session)
  | sessionExited (session : Session)
  | sessionRemoved (id : String)
  | programStatusChanged (id : String) (record : StatusRecord) (reason : StatusReason)
  | programStatusRemoved (id : String) (recordIds : List String) (reason : StatusReason)
  | bell (id : String)
  | notification (id title body : String)
  | progress (id : String) (state : Progress) (progress : Option Nat)
  | commandStarted (id : String) (offset : Nat)
  | commandEnded (id : String) (offset : Nat) (exit : Option Int)
  | attachmentOpened (id : String) (handle : Nat) (client : Connection.Peer) (readOnly : Bool)
  | attachmentClosed (id : String) (handle : Nat) (reason : String)
  deriving DecidableEq, Repr

def Event.kind : Event → EventKind
  | .sessionCreated .. => .sessionCreated
  | .sessionChanged .. => .sessionChanged
  | .sessionExited .. => .sessionExited
  | .sessionRemoved .. => .sessionRemoved
  | .programStatusChanged .. => .programStatusChanged
  | .programStatusRemoved .. => .programStatusRemoved
  | .bell .. => .bell
  | .notification .. => .notification
  | .progress .. => .progress
  | .commandStarted .. => .commandStarted
  | .commandEnded .. => .commandEnded
  | .attachmentOpened .. => .attachmentOpened
  | .attachmentClosed .. => .attachmentClosed

theorem kindIndex (e : Event) : EventKind.all[e.ctorIdx]? = some e.kind := by
  cases e <;> rfl

theorem classified (e : Event) : e.kind ∈ EventKind.all :=
  List.mem_of_getElem? (kindIndex e)

theorem catalog (k : EventKind) : EventKind.all[k.ctorIdx]? = some k := by
  cases k <;> rfl

theorem uniqueNames : (EventKind.all.map EventKind.name).Nodup := by decide

def Event.status (id : String) : StatusChange → Event
  | .changed r why => .programStatusChanged id r why
  | .removed ids why => .programStatusRemoved id ids why

def Event.valid : Event → Prop
  | .sessionExited s => s.status = .exited ∧ s.exit.isSome
  | .programStatusChanged _ _ why => why = .ack ∨ why = .report
  | .programStatusRemoved _ ids why => ids ≠ [] ∧ why ≠ .ack ∧ why ≠ .report
  | .progress _ _ amount => ∀ n ∈ amount, n ≤ 100
  | _ => True

def creation (screen : Option Session) : List Event := screen.toList.map Event.sessionCreated

def ended (events : List Event) (s : Session) := events ++ [Event.sessionExited s]

def removeOnExit (s : Session) := decide (s.onExit = OnExit.remove)

def removed (events : List Event) (id : String) := events ++ [Event.sessionRemoved id]

theorem exitThenRemoval (events : List Event) (s : Session)
    (exited : s.status = .exited) (recorded : s.exit.isSome) :
    removed (ended events s) s.id = events ++ [.sessionExited s, .sessionRemoved s.id] ∧
    Event.valid (.sessionExited s) := by
  exact ⟨by simp [removed, ended], exited, recorded⟩

structure Numbered where
  seq : Nat
  event : Event
  deriving DecidableEq, Repr

def allow (visible : String → Bool) : Event → Bool
  | .sessionChanged s => visible s.id
  | _ => true

def offer (visible : String → Bool) (latest : Nat) (e : Event) : Option Numbered :=
  if allow visible e then some ⟨latest + 1, e⟩ else none

def publications (latest : Nat) : List ((String → Bool) × Event) → List Numbered
  | [] => []
  | (visible, event) :: rest =>
    match offer visible latest event with
    | some n => n :: publications (latest + 1) rest
    | none => publications latest rest

theorem ordered (latest : Nat) (xs : List ((String → Bool) × Event)) :
    let ys := publications latest xs
    ys.map Numbered.event = (xs.filter (fun p => allow p.1 p.2)).map Prod.snd ∧
    ys.map Numbered.seq = List.range' (latest + 1) ys.length := by
  induction xs generalizing latest with
  | nil => simp [publications]
  | cons x xs ih =>
    cases x with
    | mk view e =>
      cases h : allow view e <;>
        simp [publications, offer, h, ih, List.range']

theorem afterRemoval (latest : Nat) (id : String) (xs : List ((String → Bool) × Event))
    (retired : ∀ p ∈ xs, p.1 id = false) (s : Session) (same : s.id = id) :
    Event.sessionChanged s ∉ (publications latest xs).map Numbered.event := by
  rw [(ordered latest xs).1]
  intro h
  obtain ⟨⟨v, e⟩, h, rfl⟩ := List.mem_map.mp h
  obtain ⟨mem, gate⟩ := List.mem_filter.mp h
  simp [allow, same] at gate
  exact Bool.false_ne_true ((retired _ mem).symm.trans gate)

def survivors {α : Type} (accept : α → Bool) (xs : List α) := xs.filter accept

theorem registrationOrder {α : Type} (accept : α → Bool) (xs ys : List α) :
    survivors accept (xs ++ ys) = survivors accept xs ++ survivors accept ys ∧
    (survivors accept xs).Sublist xs := by
  exact ⟨List.filter_append xs ys, List.filter_sublist⟩

structure Announcement where
  title : String
  pwd : String
  attention : Option Attention
  command : Option Command
  deriving DecidableEq, Repr

def summary (s : Session) : Announcement := ⟨s.title, s.pwd, s.attention, s.command⟩

def announce (last : Announcement) (s : Session) :=
  if summary s = last then [] else [Event.sessionChanged s]

def changes (events : List Event) (s : Option Session) :=
  events ++ s.toList.map Event.sessionChanged

theorem attentionChanged (last : Announcement) (s : Session)
    (h : s.attention ≠ last.attention) : announce last s = [.sessionChanged s] := by
  exact ite_eq_right (fun e => h (congrArg Announcement.attention e))

inductive End where
  | closed (why : AttachmentEnd.Reason)
  | disconnected
  | error (code : ErrorCode)
  deriving DecidableEq, Repr

def End.reason : End → String
  | .closed why => why.name
  | .disconnected => "disconnected"
  | .error code => code.name

def close (s : Session) (handle : Nat) (cause : End) : List Event :=
  .attachmentClosed s.id handle cause.reason ::
    (if cause = .closed .removed then [] else [.sessionChanged s])

theorem lateClose (s : Session) (handle latest : Nat) (cause : End) :
    publications latest ((close s handle cause).map (fun e => (fun _ => false, e))) =
      [⟨latest + 1, .attachmentClosed s.id handle cause.reason⟩] := by
  rcases cause with (_ | _ | _ | _) | _ | _ <;> rfl

def bellDue (last : Option Nat) (now : Nat) : Bool :=
  match last with
  | none => true
  | some t => decide (t + 100000000 ≤ now)

theorem bells (t : Nat) :
    bellDue none t ∧ (∀ n, n < 100000000 → bellDue (some t) (t + n) = false) ∧
    bellDue (some t) (t + 100000000) := by simp [bellDue]

end V2.Publication
