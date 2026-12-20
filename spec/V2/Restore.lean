import V2.Attention
import V2.PagesText
import V2.Limits
import V2.Lifecycle
import V2.Recovery
import V2.Publication

namespace V2.Restore

structure Saved where
  session : Session
  commands : List Command
  snapshot : Recovery.FileName

def matchesSelection (s : Saved) (o : Recovery.Outcome) : Prop :=
  ∃ h, o = .loaded s.snapshot h ∧ h.session = s.session.id

structure Limits where
  text : Nat
  records : Nat
  commands : Nat

structure Post where
  records : List Reported
  dropped : List String
  commands : List Command

structure Loaders where
  records : List StatusRecord → List Reported × List String
  commands : List Command → List Command

def load (f : Loaders) (s : Saved) : Post :=
  let (records, dropped) := f.records (s.session.programStatus.getD [])
  ⟨records, dropped, f.commands s.commands⟩

structure Parked where
  cols : Nat
  rows : Nat
  title : String
  pwd : String
  cursor : Cursor
  snapshot : Recovery.FileName

structure Transient where
  attachments : Nat
  events : Nat
  bell : Bool
  input : Option Nat
  unparked : Bool
  parkedAt : Bool
  sendChain : Bool
  generation : Nat
  revision : Nat
  deriving DecidableEq

def clean : Transient := ⟨0, 0, false, none, false, false, false, 0, 0⟩

structure Image where
  id : String
  label : String
  argv : List String
  cwd : String
  createdAt : String
  terminal : Lifecycle.Terminal
  exit : Option Exit
  size : SizeInfo
  body : Parked
  records : List Reported
  commands : List Command
  limits : Limits
  transient : Transient
  managed : Bool
  announced : Publication.Announcement

def beforeAnnouncement (s : Saved) (l : Limits) (p : Post) : Image :=
  let i := s.session
  { id := i.id, label := i.label, argv := i.argv, cwd := i.cwd, createdAt := i.createdAt
    terminal := ⟨false, i.exitedAt, i.onExit, false⟩
    exit := i.exit
    size := ⟨i.size.policy, none⟩
    body := ⟨i.cols, i.rows, i.title, i.pwd, i.cursor, s.snapshot⟩
    records := p.records, commands := p.commands, limits := l, transient := clean
    managed := false, announced := ⟨"", "", none, none⟩ }

def install (s : Saved) (l : Limits) (p : Post) (summary : Session) : Image :=
  { beforeAnnouncement s l p with announced := Publication.summary summary }

inductive Action where
  | standalone (id : String) (stored : Image)
  | change (id : String) (event : StatusChange)

def actions (s : Saved) (l : Limits) (p : Post) (summary : Session) : List Action :=
  .standalone s.session.id (install s l p summary) ::
    (Program.removed p.dropped .restore).map (.change s.session.id ·)

theorem admitted (s : Saved) (l : Limits) (p : Post) (v : Session) :
    (actions s l p v).head? = some (.standalone s.session.id (install s l p v)) := rfl

theorem removed (s : Saved) (l : Limits) (p : Post) (v : Session) :
    (actions s l p v).tail = [] ↔ p.dropped = [] := by
  cases h : p.dropped <;> simp [actions, Program.removed, h]

theorem status (s : Saved) (l : Limits) (p : Post) (v : Session) :
    (install s l p v).terminal.status =
      if s.session.exitedAt.isSome then .exited else .restored := by
  simp [Lifecycle.Terminal.status, Status.ofObservation, install, beforeAnnouncement]

theorem noTimer (s : Saved) (l : Limits) (p : Post) (v : Session) :
    (install s l p v).terminal.running = false := by
  rw [Lifecycle.Terminal.running, status]
  split <;> rfl

theorem gone (s : Saved) (l : Limits) (p : Post) (v : Session) :
    (install s l p v).terminal.gone ↔ s.session.onExit = .remove ∧ s.session.exitedAt.isSome := by
  rw [Lifecycle.Terminal.gone, status]
  cases h : s.session.exitedAt <;> simp [install, beforeAnnouncement]

theorem resets (s : Saved) (l : Limits) (p : Post) (v : Session) :
    (install s l p v).size = ⟨s.session.size.policy, none⟩ ∧
    (install s l p v).transient = clean ∧
    (install s l p v).managed = false ∧
    (install s l p v).terminal.removed = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem selected (s : Saved) (l : Limits) (p : Post) (v : Session)
    (o : Recovery.Outcome) (sel : matchesSelection s o) :
    ∃ h, o = .loaded (install s l p v).body.snapshot h ∧
      h.session = (install s l p v).id := sel

theorem noRecords (s : Saved) (f : Loaders) (missing : s.session.programStatus = none) :
    load f s = ⟨(f.records []).1, (f.records []).2, f.commands s.commands⟩ := by
  simp [load, missing]

theorem ignoresStale (s : Saved) (l : Limits) (p : Post) (v : Session)
    (st : Status) (owner pid : Option Nat) (a : List AttachmentInfo)
    (cmd : Option Command) (attention : Option Attention) :
    actions {s with session :=
      {s.session with
        status := st, pid, attachments := a, command := cmd, attention
        size := {s.session.size with owner}}} l p v =
    actions s l p v := rfl

def retained : Loaders where
  records rs := ((Program.restored rs).rows, (rs.filter (Program.transient ·.state)).map (·.id))
  commands := id

theorem loadedChanges (s : Saved) (l : Limits) (v : Session) :
    (actions s l (load retained s) v).tail =
      (Program.load (s.session.programStatus.getD [])).1.map (.change s.session.id ·) := rfl

def visible (s : Saved) (l : Limits) (inspect : Bool) : Session :=
  let r := load retained s
  let i := s.session
  { i with
    status := if i.exitedAt.isSome then .exited else .restored
    pid := none
    title := truncate i.title l.text
    pwd := truncate i.pwd l.text
    attachments := []
    size := ⟨i.size.policy, none⟩
    command := Command.current s.commands
    programStatus := if inspect then some (Program.resolved r.records) else none
    attention := Program.attention r.records }

def Fits (l : V2.Limits) (s : Session) : Prop :=
  s.label.utf8ByteSize ≤ l.label ∧ s.cwd.utf8ByteSize ≤ l.text ∧
    (s.argv.map String.utf8ByteSize).sum ≤ l.controlBody

theorem bounded (s : Saved) (l : Limits) (inspect : Bool) (new : V2.Limits)
    (cap : l.text ≤ new.text) :
    let v := visible s l inspect
    v.title.utf8ByteSize ≤ new.text ∧ v.pwd.utf8ByteSize ≤ new.text ∧
      (Fits new v ↔ Fits new s.session) :=
  ⟨Nat.le_trans (truncate_le ..) cap, Nat.le_trans (truncate_le ..) cap, Iff.rfl⟩

theorem preserved (s : Saved) (l : Limits) (inspect : Bool) :
    let v := visible s l inspect
    v.id = s.session.id ∧ v.label = s.session.label ∧ v.cwd = s.session.cwd ∧
    v.argv = s.session.argv ∧ v.size = ⟨s.session.size.policy, none⟩ ∧
    v.pid = none ∧ v.cursor = s.session.cursor ∧ v.exit = s.session.exit ∧
    v.status = (if s.session.exitedAt.isSome then .exited else .restored) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem noProcess (s : Saved) (l : Limits) (inspect : Bool)
    (consistent : s.session.exitedAt.isSome = s.session.exit.isSome)
    (restored : (visible s l inspect).status = .restored) :
    (visible s l inspect).pid = none ∧ (visible s l inspect).exit = none := by
  simp [visible, consistent] at restored ⊢
  exact restored

end V2.Restore
