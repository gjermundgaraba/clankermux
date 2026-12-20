import V2.SaveTurn
import V2.SnapshotCapture

namespace V2.SaveCut

structure Coherent (encodes : SnapshotCapture.Encodes) (screen : Nat)
    (s : State) (view : Session) (cs : List Command)
    (engine stamp : String) (ms : Int) (p : Pair) : Prop where
  identity : p.key = s.key
  revision : p.revision = s.revision
  ordinal : p.ordinal = s.ordinal
  generation : p.generation = Parking.generation ms s.lastGeneration
  metadata : p.file = archive engine stamp view s.records cs
  id : p.file.session.id = s.key.id
  label : p.file.session.label = s.label
  cursor : p.file.session.cursor = view.cursor
  policy : p.file.session.onExit = s.terminal.onExit
  exitTime : p.file.session.exitedAt = s.terminal.exitedAt
  image : encodes screen ⟨p.file.session.cols, p.file.session.rows⟩ p.bytes

theorem sameCut {encodes : SnapshotCapture.Encodes} {screen : Nat}
    (s : State) (view : Session) (cs : List Command) (engine stamp : String) (ms : Int)
    (bytes : List UInt8) (id : view.id = s.key.id) (label : view.label = s.label)
    (policy : view.onExit = s.terminal.onExit) (exitTime : view.exitedAt = s.terminal.exitedAt)
    (image : encodes screen ⟨view.cols, view.rows⟩ bytes) :
    Coherent encodes screen s view cs engine stamp ms
      (capture s ms engine stamp view cs bytes) :=
  ⟨rfl, rfl, rfl, rfl, by simp [capture, ← id, ← label], rfl, rfl, rfl, policy, exitTime, image⟩

theorem attempted {encodes screen s view cs engine stamp ms p}
    (pair : Coherent encodes screen s view cs engine stamp ms p)
    (err : Option Unit) (gone : Bool) :
    let done := Parking.captured s.lastGeneration ms (.ready p.bytes p.file) err gone
    done.write = some (p.file, p.generation, p.bytes) ∧
    done.last = p.generation ∧ s.lastGeneration < done.last ∧
    (done.completion = .remove ↔ gone) := by
  have lt := ((Parking.leastGeneration ms s.lastGeneration _).mp
    (Nat.le_of_eq pair.generation.symm)).1
  cases gone <;> cases err <;> simp [Parking.captured, ← pair.generation, lt]

theorem beforeWrite {B F E : Type} (last : Nat) (ms : Int)
    (taken : Parking.Capture B F E) (err : Option E) (gone : Bool) :
    let result := Parking.captured last ms taken err gone
    (result.last = last ↔ result.write = none) ∧
    (result.completion = .skip ↔ taken = .skipped) := by
  have large : last < Parking.generation ms last :=
    ((Parking.leastGeneration ms last _).mp (Nat.le_refl _)).1
  cases taken <;> cases gone <;> cases err <;>
    simp [Parking.captured, Nat.ne_of_gt large]

end V2.SaveCut
