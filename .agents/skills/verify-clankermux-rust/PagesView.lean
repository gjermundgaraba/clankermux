import Size
import StreamProof
import V2.PagesSession
import V2.Errors
open Aeneas Aeneas.Std entry proto.message

def Publication.error : ErrorCode → V2.ErrorCode
  | .ProtocolError => .protocolError
  | .VersionMismatch => .versionMismatch
  | .InvalidRequest => .invalidRequest
  | .LimitExceeded => .limitExceeded
  | .NoSuchSession => .noSuchSession
  | .NoSuchAttachment => .noSuchAttachment
  | .NotRunning => .notRunning
  | .Running => .running
  | .SignalFailed => .signalFailed
  | .EngineMismatch => .engineMismatch
  | .ChannelInUse => .channelInUse
  | .ReadOnly => .readOnly
  | .InputOverflow => .inputOverflow
  | .TooSlow => .tooSlow
  | .Cancelled => .cancelled
  | .ScopeUnavailable => .scopeUnavailable
  | .Internal => .internal

namespace Pages

def program : ProgramState → V2.ProgramState
  | .Idle => .idle
  | .Working => .working
  | .Done => .done
  | .Blocked => .blocked
  | .Error => .error

def record (r : StatusRecord) : V2.StatusRecord :=
  ⟨r.id, program r.state, r.kind, r.app, r.title, r.msg, r.progress.map UScalar.val, r.updated_at, r.seen⟩

def attention (a : Attention) : V2.Attention :=
  ⟨program a.state, a.kind, a.app, a.msg, a.record⟩

def command (c : Command) : V2.Command :=
  ⟨c.start.val, c.output.map UScalar.val, c.end.map UScalar.val, c.exit.map IScalar.val⟩

def status : Status → V2.Status
  | .Running => .running
  | .Exited => .exited
  | .Restored => .restored

def onExit : OnExit → V2.OnExit
  | .Keep => .keep
  | .Remove => .remove

def peer (p : Peer) : V2.Connection.Peer := ⟨p.name, p.version⟩

def attachment (a : AttachmentInfo) : V2.AttachmentInfo :=
  ⟨a.channel.val, peer a.client, a.read_only, a.viewport.map Sizing.cells, a.since, a.last_input⟩

def project (s : Session) : V2.Session where
  id := s.id
  label := s.label
  status := status s.status
  argv := s.argv.val
  cwd := s.cwd
  pid := s.pid.map UScalar.val
  cols := s.cols.val
  rows := s.rows.val
  title := s.title
  pwd := s.pwd
  onExit := onExit s.on_exit
  createdAt := s.created_at
  exitedAt := s.exited_at
  exit := s.exit.map StreamProof.exit
  cursor := ⟨s.offset.val, s.marker.val⟩
  attachments := s.attachments.val.map attachment
  command := s.command.map command
  programStatus := s.program_status.map (fun v => v.val.map record)
  attention := s.attention.map attention
  size := ⟨Sizing.policy s.size.policy, s.size.owner.map UScalar.val⟩

theorem projection (s : Session) :
    let state : ProgramState → V2.ProgramState
      | .Idle => .idle
      | .Working => .working
      | .Done => .done
      | .Blocked => .blocked
      | .Error => .error
    project s = {
      id := s.id, label := s.label, argv := s.argv.val, cwd := s.cwd, pid := s.pid.map (·.val)
      status := match s.status with
        | .Running => .running
        | .Exited => .exited
        | .Restored => .restored
      cols := s.cols.val, rows := s.rows.val, title := s.title, pwd := s.pwd
      onExit := match s.on_exit with
        | .Keep => .keep
        | .Remove => .remove
      createdAt := s.created_at, exitedAt := s.exited_at
      exit := s.exit.map fun
        | .Code c => .code c.val
        | .Signal n => .signal n
      cursor := { offset := s.offset.val, marker := s.marker.val }
      attachments := s.attachments.val.map fun a => {
        channel := a.channel.val, client := {«name» := a.client.name, version := a.client.version}
        readOnly := a.read_only, since := a.since, lastInput := a.last_input
        viewport := a.viewport.map fun d => {cols := d.cols.val, rows := d.rows.val} }
      command := s.command.map fun c => {
        start := c.start.val, output := c.output.map (·.val)
        «end» := c.end.map (·.val), exit := c.exit.map (·.val) }
      programStatus := s.program_status.map fun xs => xs.val.map fun r => {
        id := r.id, state := state r.state, kind := r.kind, app := r.app, title := r.title
        msg := r.msg, progress := r.progress.map (·.val), updatedAt := r.updated_at, seen := r.seen }
      attention := s.attention.map fun a => {
        state := state a.state, kind := a.kind, app := a.app, msg := a.msg, record := a.record }
      size := {
        owner := s.size.owner.map (·.val)
        policy := match s.size.policy with
          | .Latest => .latest
          | .Smallest => .smallest
          | .Fixed => .fixed } } := rfl

end Pages
