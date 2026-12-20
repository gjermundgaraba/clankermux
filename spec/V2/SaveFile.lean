import V2.SaveCut
import V2.PagesSession
import V2.Attention
import V2.Persist

namespace V2.SaveCut

structure File where
  version : Nat
  engine : String
  parkedAt : String
  session : Session
  commands : List Command

def archive (engine stamp : String) (view : Session) (records : Program.Table)
    (commands : List Command) : File :=
  let session := { view with
    pid := none
    attachments := []
    size := {view.size with owner := none}
    attention := none
    command := Command.current commands
    programStatus := some (Program.all records.rows) }
  ⟨Persist.formatVersion, engine, stamp, session, commands⟩

def revise (old : File) (label : String) (records : Program.Table) : File :=
  {old with session := {old.session with label, programStatus := some (Program.all records.rows)}}

theorem stable (engine stamp : String) (view : Session) (records : Program.Table) (cs : List Command) :
    let file := archive engine stamp view records cs
    file.session.id = view.id ∧ file.session.size = ⟨view.size.policy, none⟩ ∧
    file.session.status = view.status ∧ file.session.exit = view.exit ∧
    file.session.attachments = [] ∧ file.session.pid = none ∧ file.session.attention = none ∧
    file.session.label = view.label ∧ file.session.programStatus = some (Program.all records.rows) ∧
    file.commands = cs ∧ file.session.command = Command.current cs := by
  simp [archive]

theorem replace (old : File) (label newer : String) (first last : Program.Table) :
    revise (revise old label first) newer last = revise old newer last ∧
    (revise old label first).session.id = old.session.id ∧
    (revise old label first).parkedAt = old.parkedAt ∧
    (revise old label first).commands = old.commands := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem editCut (s : State) (label : String) (records : Program.Table) (tick : Nat)
    (keep : s.terminal.gone = false) :
    update s label records false tick = (s, false) ∧
    let (next, immediate) := update s label records true tick
    next.key = s.key ∧ next.slot = s.slot ∧ next.revision = s.revision ∧
    next.lastGeneration = s.lastGeneration ∧ next.ordinal = s.ordinal + 1 ∧
    next.label = label ∧ next.records = records ∧
    next.schedule = Parking.touch s.schedule tick ∧ immediate = !s.terminal.running := by
  simp [update, keep]

end V2.SaveCut
