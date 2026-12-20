import Restore.Funs
import V2.Restore

open Aeneas Aeneas.Std Result restoring V2.Restore
namespace Restore
noncomputable section

def state : restoring.proto.message.ProgramState → V2.ProgramState
  | .Idle => .idle
  | .Working => .working
  | .Done => .done
  | .Blocked => .blocked
  | .Error => .error

def attention (a : restoring.proto.message.Attention) : V2.Attention :=
  ⟨state a.state, a.kind, a.app, a.msg, a.record⟩

def record (a : restoring.proto.message.StatusRecord) : V2.StatusRecord :=
  ⟨a.id, state a.state, a.kind, a.app, a.title, a.msg, a.progress.map (·.val), a.updated_at, a.seen⟩

def command (c : restoring.proto.message.Command) : V2.Command :=
  ⟨c.start.val, c.output.map (·.val), c.end.map (·.val), c.exit.map (·.val)⟩

def policy : restoring.proto.message.SizePolicy → V2.Size.Policy
  | .Latest => .latest
  | .Smallest => .smallest
  | .Fixed => .fixed

def onExit : restoring.proto.message.OnExit → V2.OnExit
  | .Remove => .remove
  | .Keep => .keep

def status : restoring.proto.message.Status → V2.Status
  | .Running => .running
  | .Restored => .restored
  | .Exited => .exited

def exit : restoring.proto.message.Exit → V2.Exit
  | .Code c => .code c.val
  | .Signal s => .signal s

def attachment (a : restoring.proto.message.AttachmentInfo) : V2.AttachmentInfo :=
  ⟨a.channel.val, ⟨a.client.name, a.client.version⟩, a.read_only,
    a.viewport.map fun sz => ⟨sz.cols.val, sz.rows.val⟩, a.since, a.last_input⟩

def session (s : restoring.proto.message.Session) : V2.Session :=
  { id := s.id, label := s.label, status := status s.status, argv := s.argv.val, cwd := s.cwd
    pid := s.pid.map (·.val), cols := s.cols.val, rows := s.rows.val, title := s.title, pwd := s.pwd
    onExit := onExit s.on_exit, createdAt := s.created_at, exitedAt := s.exited_at
    exit := s.exit.map exit, cursor := ⟨s.offset.val, s.marker.val⟩
    attachments := s.attachments.val.map attachment, command := s.command.map command
    programStatus := s.program_status.map (fun rs => rs.val.map record)
    attention := s.attention.map attention, size := ⟨policy s.size.policy, s.size.owner.map (·.val)⟩ }

def saved (s : park.Loaded) : Saved :=
  ⟨session s.file.session, s.file.commands.val.map command, s.snapshot_path⟩

def limits (l : restoring.proto.limits.Limits) : Limits :=
  ⟨min l.text.val Std.Usize.max, min l.records.val Std.Usize.max, min l.commands.val Std.Usize.max⟩

def reported (rs : Records) : List V2.Reported :=
  rs.val.map fun r => ⟨record r.1, r.2.val⟩

def post (r : records.Loaded) (c : Commands) : Post :=
  ⟨reported r.records, r.dropped.val, c.val.map command⟩

def resident : installed.Body → Bool
  | .Live _ => true
  | .Parked _ => false

def terminal (s : installed.Session) : V2.Lifecycle.Terminal :=
  ⟨resident s.body, s.exited_at, onExit s.on_exit, s.removed⟩

def announcement (v : installed.Announced) : V2.Publication.Announcement :=
  ⟨v.title, v.pwd, v.attention.map attention, v.command.map command⟩

def image (s : installed.Session) : Option Image :=
  match s.body with
  | .Live _ => none
  | .Parked b =>
    some {
      id := s.id, label := s.label, argv := s.argv.val, cwd := s.cwd, createdAt := s.created_at
      terminal := terminal s, exit := s.exit.map exit, size := ⟨policy s.size_policy, s.size_owner.map (·.val)⟩
      body := ⟨b.cols.val, b.rows.val, b.title, b.pwd, ⟨b.offset.val, b.marker.val⟩, b.snapshot_path⟩
      records := reported s.records, commands := s.commands.val.map command
      limits := ⟨s.text_limit.val, s.records_limit.val, s.commands_limit.val⟩
      transient := ⟨s.attached.val.length, s.events.val.length, s.last_bell.isSome, s.input_offset.map (·.val),
        s.unparked.isSome, s.parked_at.isSome, s.send_chain.isSome, s.last_generation.val, s.revision.val⟩
      managed := s.managed, announced := announcement s.announced }

def action : restoring.Action → Option V2.Restore.Action
  | .Insert id (.Standalone s) => (image s).map (.standalone id ·)
  | .Emit (.ProgramStatusRemoved id ids .Restore) => some (.change id (.removed ids.val .restore))
  | _ => none

theorem lifecycle (s : installed.Session) :
    ((do let x ← s.status; ok (status x)) = ok (terminal s).status) ∧
    (s.gone = ok (terminal s).gone) ∧ (timer s = ok (terminal s).running) := by
  simp only [timer, installed.Session.status, installed.Session.gone, terminal]
  cases s.body <;> cases s.exited_at <;> cases s.on_exit <;> cases s.removed <;>
    simp [restoring.proto.message.Status.Insts.CoreCmpPartialEqStatus.eq, restoring.proto.message.Status.read_discriminant,
      restoring.proto.message.OnExit.Insts.CoreCmpPartialEqOnExit.eq, restoring.proto.message.OnExit.read_discriminant] <;>
      exact ⟨rfl, rfl, rfl⟩

private theorem cloneText (s : Option String) :
    core.option.Option.Insts.CoreCloneClone.clone alloc.string.String.Insts.CoreCloneClone s = ok s := by
  cases s <;> simp [core.option.Option.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone]

private theorem cloneAttention (a : Option restoring.proto.message.Attention) :
    core.option.Option.Insts.CoreCloneClone.clone restoring.proto.message.Attention.Insts.CoreCloneClone a = ok a := by
  cases a with
  | none => rfl
  | some x =>
    rw [core.option.Option.Insts.CoreCloneClone.clone]
    simp [
      restoring.proto.message.Attention.Insts.CoreCloneClone.clone, restoring.proto.message.ProgramState.Insts.CoreCloneClone.clone,
      alloc.string.String.Insts.CoreCloneClone.clone, cloneText]

theorem announced (s : restoring.proto.message.Session) :
    ∃ a, installed.announced s = ok a ∧ announcement a = V2.Publication.summary (session s) := by
  simp only [installed.announced, cloneAttention, alloc.string.String.Insts.CoreCloneClone.clone, bind_ok]
  exact ⟨_, rfl, rfl⟩
