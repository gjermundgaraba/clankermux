import Persist
import V2.SaveFile
import AttentionProof
import PagesObservation
import Commands

open Aeneas Aeneas.Std Result persist proto.message V2.SaveCut
namespace Persist

def stateOf : ProgramState → V2.ProgramState
  | .Idle => .idle
  | .Working => .working
  | .Done => .done
  | .Blocked => .blocked
  | .Error => .error

def record (r : StatusRecord) : V2.StatusRecord :=
  ⟨r.id, stateOf r.state, r.kind, r.app, r.title, r.msg, r.progress.map UScalar.val, r.updated_at, r.seen⟩

def command (c : Command) : V2.Command :=
  ⟨c.start.val, c.output.map UScalar.val, c.end.map UScalar.val, c.exit.map IScalar.val⟩

def sizePolicy : SizePolicy → V2.Size.Policy
  | .Latest => .latest
  | .Smallest => .smallest
  | .Fixed => .fixed

def session (s : proto.message.Session) : V2.Session where
  id := s.id
  label := s.label
  status := match s.status with
    | .Running => .running
    | .Exited => .exited
    | .Restored => .restored
  argv := s.argv.val
  cwd := s.cwd
  pid := s.pid.map UScalar.val
  cols := s.cols.val
  rows := s.rows.val
  title := s.title
  pwd := s.pwd
  onExit := match s.on_exit with | .Remove => .remove | .Keep => .keep
  createdAt := s.created_at
  exitedAt := s.exited_at
  exit := s.exit.map fun | .Code n => .code n.val | .Signal sig => .signal sig
  cursor := ⟨s.offset.val, s.marker.val⟩
  attachments := s.attachments.val.map fun a =>
    ⟨a.channel.val, ⟨a.client.name, a.client.version⟩, a.read_only,
      a.viewport.map fun v => ⟨v.cols.val, v.rows.val⟩, a.since, a.last_input⟩
  command := s.command.map command
  programStatus := s.program_status.map fun rs => rs.val.map record
  attention := s.attention.map fun a => ⟨stateOf a.state, a.kind, a.app, a.msg, a.record⟩
  size := ⟨sizePolicy s.size.policy, s.size.owner.map UScalar.val⟩

def file (f : ParkFile) : V2.SaveCut.File :=
  ⟨f.version.val, f.engine, f.parked_at, session f.session, f.commands.val.map command⟩

private theorem vectorVal {α β : Type} (f : α → β) (v : alloc.vec.Vec α) :
    (vector f v).val = v.val.map f := by simp [vector]

private theorem recordStored (r : statuscheck.proto.message.StatusRecord) :
    record (stored r) = ProgramProof.record r := by
  simp only [record, stored, ProgramProof.record]
  cases r.state <;> rfl

theorem ordered (rows : statuscheck.Records) (room : rows.by_id.length ≤ Std.Usize.max) :
    ∃ v, os.Records.all rows = ok v ∧
      v.val.map record = V2.Program.all (ProgramProof.table rows).rows := by
  obtain ⟨v, all, raw⟩ := AttentionProof.all rows room
  refine ⟨vector stored v, by simp [os.Records.all, all], ?_⟩
  simp [vectorVal, List.map_map, Function.comp_def, recordStored, raw]

theorem history (commands : Saved.history.Commands)
    (room : commands.list.items.length ≤ Std.Usize.max) :
    ∃ v, os.Commands.all commands = ok v ∧
      v.val.map command = commands.list.items.map History.view := by
  obtain ⟨v, all, same⟩ := History.allCommands commands room
  refine ⟨vector item v, by simp [os.Commands.all, all], ?_⟩
  rw [vectorVal, List.map_map, same]
  rfl

private theorem samePolicy (p : entry.proto.message.SizePolicy) :
    sizePolicy (policy p) = Sizing.policy p := by cases p <;> rfl

private def packet (p : entry.proto.message.Session) (size : entry.proto.message.SizePolicy)
    (v : Records) (c : alloc.vec.Vec Command) (engine stamp : String) : ParkFile :=
  ⟨VERSION, engine, stamp, { captured p with
    pid := none
    attachments := .new _
    program_status := some v
    attention := none
    size := ⟨policy size, none⟩ }, c⟩

private theorem projected (p : entry.proto.message.Session) (size : entry.proto.message.SizePolicy)
    (v : Records) (c : alloc.vec.Vec Command) (engine stamp : String) :
    file (packet p size v c engine stamp) =
      ⟨V2.Persist.formatVersion, engine, stamp, { Pages.project p with
        pid := none
        attachments := []
        programStatus := some (v.val.map record)
        attention := none
        size := ⟨Sizing.policy size, none⟩ }, c.val.map command⟩ := by
  simp only [file, packet, VERSION, session, captured, Pages.project, samePolicy, Option.map_map, Function.comp_def]
  cases p.status <;> cases p.on_exit <;> rcases p.exit with _ | (_ | _) <;> rfl

def selected (s : entry.pages.Session) (c : Option Saved.proto.message.Command) :=
  {s with commands := c.map fun x : Saved.proto.message.Command => (⟨x.start, x.output, x.end, x.exit⟩ : entry.proto.message.Command)}

noncomputable def exportFile (s : entry.pages.Session) (rows : statuscheck.Records) (commands : Saved.history.Commands)
    (stamp engine : String) : Result ParkFile := do
  let current ← commands.current
  let source : persist.Session := ⟨selected s current, rows, commands, policy s.size_policy⟩
  source.park_file stamp engine

theorem archive (s : entry.pages.Session) (h : Pages.Valid s) (rows : statuscheck.Records)
    (room : rows.by_id.length ≤ Std.Usize.max) (commands : Saved.history.Commands)
    (fit : commands.list.items.length ≤ Std.Usize.max) (engine stamp : String) :
    ∃ f, exportFile s rows commands stamp engine = ok f ∧
      file f = V2.SaveCut.archive engine stamp (Pages.full s) (ProgramProof.table rows)
        (commands.list.items.map History.view) := by
  obtain ⟨v, all, raw⟩ := ordered rows room
  obtain ⟨c, exportAll, cs⟩ := history commands fit
  have current := History.current commands
  let chosen := (commands.list.items.filter (fun c => c.output.isSome)).getLast?
  have synced : (Pages.full (selected s chosen)).command =
      V2.Command.current (commands.list.items.map History.view) := by
    have latest := History.currentV2 commands
    rw [current] at latest
    simp only [bind_ok] at latest
    simp only [Pages.full, selected, Option.map_map, Function.comp_def]
    exact ok_injective latest
  obtain ⟨p, view, projection⟩ := Pages.session (selected s chosen) ⟨h.titleLen, h.pathLen, h.ring, h.offset⟩ false
  refine ⟨packet p s.size_policy v c engine stamp, ?_, ?_⟩
  · change commands.current = ok chosen at current
    simp [exportFile, current, persist.Session.park_file, os.Public.to_proto, all, exportAll, view, packet]
  · rw [projected, raw, cs, projection]
    simp only [V2.Session.view, V2.SaveCut.archive, synced]
    rfl

end Persist
