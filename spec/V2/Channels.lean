import V2.Opening
import V2.RegistryIds
import V2.Connection

namespace V2.Channels

open Opening

structure Epoch where
  server : Nat
  connection : Nat
  deriving DecidableEq, Repr

structure Instance where
  epoch : Epoch
  channel : BitVec 32
  issuance : Nat
  deriving DecidableEq, Repr

def Instance.publicId (i : Instance) := Registry.reservation i.issuance

def Instance.sameSlot (i j : Instance) := i.epoch = j.epoch ∧ i.channel = j.channel

theorem reopen (e : Epoch) (ch : BitVec 32) (earlier later : Nat) (ordered : earlier < later) :
    let i : Instance := ⟨e, ch, earlier⟩
    let j : Instance := ⟨e, ch, later⟩
    i.sameSlot j ∧ i ≠ j ∧ (later < earlier + Registry.period → i.publicId ≠ j.publicId) := by
  exact ⟨⟨rfl, rfl⟩, fun same => (Nat.ne_of_lt ordered) (congrArg Instance.issuance same),
    fun close => Registry.distinct earlier later ordered close⟩

theorem rollover (e : Epoch) (ch : BitVec 32) :
    let i : Instance := ⟨e, ch, 0⟩
    let j : Instance := ⟨e, ch, Registry.period⟩
    i.sameSlot j ∧ i ≠ j ∧ i.publicId = j.publicId := by
  refine ⟨⟨rfl, rfl⟩, ?_, Registry.wrap.1.trans Registry.wrap.2.2.2.symm⟩
  intro same
  exact (show 0 ≠ Registry.period by decide) (congrArg Instance.issuance same)

theorem replaced (i j : Instance) (fresh : i.epoch ≠ j.epoch) :
    ¬i.sameSlot j ∧ i ≠ j :=
  ⟨fun same => fresh same.1, fun same => fresh (congrArg Instance.epoch same)⟩

abbrev Rows := List (BitVec 32 × Nat × Access.OpenHandle)

def atKey (rows : Rows) (ch : BitVec 32) : Connection.Channel :=
  (rows.find? fun p => p.1 == ch).map Prod.snd

def dropKey (rows : Rows) (ch : BitVec 32) : Rows := rows.filter fun p => p.1 != ch

def retain (rows : Rows) : Rows := rows.filter fun p => !p.2.2.finished

def install (rows : Rows) (ch : BitVec 32) (id : Nat) (h : Access.OpenHandle) : Rows :=
  (ch, id, h) :: dropKey rows ch

def phase (rows : Rows) (ch : BitVec 32) := slot ((atKey rows ch).map Prod.snd)

inductive Result where
  | collision (how : Collision)
  | joining
  | vacant
  deriving DecidableEq, Repr

def beginStep (rows : Rows) (ch : BitVec 32) (accepted joined : Bool) : Result × Rows :=
  let rest := dropKey rows ch
  match atKey rows ch with
  | none => (.vacant, retain rest)
  | some (id, previous) =>
    if previous.finished || previous.ending then
      if joined then (.vacant, retain rest) else (.joining, rest)
    else (.collision (collision accepted), if accepted then install rest ch id previous else rest)

def finishStep (rows : Rows) (ch : BitVec 32) (newHandle : Connection.Channel) :=
  match newHandle with
  | none => rows
  | some (id, h) => install rows ch id h

theorem pendingJoin (rows : Rows) (ch : BitVec 32) (accepted : Bool)
    (wait : phase rows ch = .join) :
    beginStep rows ch accepted false = (.joining, dropKey rows ch) ∧
    beginStep rows ch accepted true = (.vacant, retain (dropKey rows ch)) := by
  unfold phase at wait
  cases h : atKey rows ch with
  | none => simp [h, slot] at wait
  | some p =>
    simp [h, slot] at wait
    simp [beginStep, h]; exact wait

theorem collisionHolds (rows : Rows) (ch : BitVec 32) (joined : Bool) (id : Nat) (h : Access.OpenHandle)
    (before : atKey rows ch = some (id, h)) (active : h.finished = false ∧ h.ending = false) :
    (beginStep rows ch true joined).1 = .collision .endPrevious ∧
    atKey (beginStep rows ch true joined).2 ch = some (id, h) ∧
    (beginStep rows ch false joined).1 = .collision .directError ∧
    atKey (beginStep rows ch false joined).2 ch = none := by
  simp [beginStep, before, active, collision, install]
  simp [atKey, dropKey, List.find?_filter, List.find?_eq_none]

end V2.Channels
