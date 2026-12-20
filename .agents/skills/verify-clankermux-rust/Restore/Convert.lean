import Restore
import PagesObservation

open Aeneas Aeneas.Std
namespace Restore

def convert {X Y : Type} (f : X → Y) (xs : alloc.vec.Vec X) : alloc.vec.Vec Y :=
  .from (xs.val.map f) (by simp)

theorem convert_val {X Y : Type} (f : X → Y) (xs : alloc.vec.Vec X) :
    (convert f xs).val = xs.val.map f := by simp [convert]

def fromState : entry.proto.message.ProgramState → restoring.proto.message.ProgramState
  | .Idle => .Idle
  | .Done => .Done
  | .Working => .Working
  | .Blocked => .Blocked
  | .Error => .Error

def fromRecord (x : entry.proto.message.StatusRecord) : restoring.proto.message.StatusRecord :=
  ⟨x.id, fromState x.state, x.kind, x.app, x.title, x.msg, x.progress, x.updated_at, x.seen⟩

def fromAttention (x : entry.proto.message.Attention) : restoring.proto.message.Attention :=
  ⟨fromState x.state, x.kind, x.app, x.msg, x.record⟩

def fromCommand (x : entry.proto.message.Command) : restoring.proto.message.Command :=
  ⟨x.start, x.output, x.end, x.exit⟩

def fromViewer (x : entry.proto.message.AttachmentInfo) : restoring.proto.message.AttachmentInfo :=
  ⟨x.channel, ⟨x.client.name, x.client.version⟩, x.read_only, x.viewport.map fun v => ⟨v.cols, v.rows⟩,
    x.since, x.last_input⟩

def fromExit : entry.proto.message.Exit → restoring.proto.message.Exit
  | .Code n => .Code n
  | .Signal s => .Signal s

def fromPage (s : entry.proto.message.Session) : restoring.proto.message.Session where
  id := s.id
  label := s.label
  status := match s.status with
    | .Running => .Running
    | .Exited => .Exited
    | .Restored => .Restored
  argv := s.argv
  cwd := s.cwd
  pid := s.pid
  cols := s.cols
  rows := s.rows
  title := s.title
  pwd := s.pwd
  on_exit := match s.on_exit with
    | .Remove => .Remove
    | .Keep => .Keep
  created_at := s.created_at
  exited_at := s.exited_at
  exit := s.exit.map fromExit
  offset := s.offset
  marker := s.marker
  attachments := convert fromViewer s.attachments
  command := s.command.map fromCommand
  program_status := s.program_status.map (convert fromRecord)
  attention := s.attention.map fromAttention
  size := {
    policy := match s.size.policy with
      | .Fixed => .Fixed
      | .Latest => .Latest
      | .Smallest => .Smallest
    owner := s.size.owner }

theorem pageProjection (s : entry.proto.message.Session) :
    session (fromPage s) = Pages.project s := by
  have st (x : entry.proto.message.ProgramState) : state (fromState x) = Pages.program x := by
    cases x <;> rfl
  have ex (x : entry.proto.message.Exit) : exit (fromExit x) = StreamProof.exit x := by
    cases x <;> rfl
  have vw (x : entry.proto.message.AttachmentInfo) : attachment (fromViewer x) = Pages.attachment x := by
    cases h : x.viewport <;> simp [attachment, fromViewer, Pages.attachment, Pages.peer, Sizing.cells, h]
  have rs (x : entry.proto.message.StatusRecord) : record (fromRecord x) = Pages.record x := by
    simp [record, fromRecord, st, Pages.record]
  have atn (x : entry.proto.message.Attention) : attention (fromAttention x) = Pages.attention x := by
    simp [attention, fromAttention, st, Pages.attention]
  have cmd (x : entry.proto.message.Command) : command (fromCommand x) = Pages.command x := rfl
  simp only [session, fromPage, Pages.project, Option.map_map, convert_val, List.map_map,
    Function.comp_def, ex, vw, rs, atn, cmd]
  cases s.status <;> cases s.on_exit <;> cases s.size.policy <;> rfl

end Restore
