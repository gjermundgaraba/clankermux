import Last
import Rows
import Size

open Aeneas Aeneas.Std Result entry entry.read.last_replay

namespace Last

abbrev Output := core.result.Result Text (proto.message.ErrorCode × String)

theorem prepared {T : Type} (observer : Observer T) (bytes : Slice Std.U8)
    (size : proto.message.Size) (format : proto.message.ReadFormat) (limit budget : Std.Usize) :
    replay observer bytes size format limit budget = (do
      let created ← observer.new size.cols size.rows
      match created with
      | .Err e => ok (.Err (.Internal, e))
      | .Ok t =>
        let (result, t') ← observer.set_scrollback_max_bytes t limit
        match result with
        | .Err e => ok (.Err (.Internal, e))
        | .Ok () =>
          let final ← observer.vt_write t' bytes
          observer.format final .History format budget) := by
  rw [replay]
  congr 1
  funext created
  cases created with
  | Err =>
    simp [core.result.Result.map_err_err, internal, core.result.Result.Insts.CoreOpsTry.branch,
      P.Insts.CoreOpsFunctionFnOnceTupleStringPairErrorCodeString.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok t =>
    simp only [core.result.Result.map_err_ok, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    congr 1
    funext next
    rcases next with ⟨_ | e, t'⟩ <;>
      simp [core.result.Result.map_err_err, core.result.Result.map_err_ok, internal, from_terminal,
        P.Insts.CoreOpsFunctionFnOnceTupleStringPairErrorCodeString.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def formatReply (render : Except V2.ErrorCode V2.Read.Text → Output)
    (engine : V2.Last.Engine) (size : V2.Size.Dimensions) (limit : Nat) (bytes : List UInt8)
    (rows : read.Rows) (format : proto.message.ReadFormat) (budget : Std.Usize) : Output :=
  render (do
    let term ← V2.Read.observe (engine size limit bytes)
    V2.Read.fromTerminal term (Read.rows rows) (Read.format format) budget.val)

inductive Stage where
  | opened (size : V2.Size.Dimensions)
  | configured (size : V2.Size.Dimensions) (limit : Nat)
  | written (size : V2.Size.Dimensions) (limit : Nat) (bytes : List UInt8)

def playback (render : Except V2.ErrorCode V2.Read.Text → Output)
    (engine : V2.Last.Engine) : Observer Stage where
  new cols rows := ok (.Ok (.opened ⟨cols.val, rows.val⟩))
  set_scrollback_max_bytes
    | .opened size, limit => ok (.Ok (), .configured size limit.val)
    | _, _ => fail .panic
  vt_write
    | .configured size limit, bytes => ok (.written size limit (bytes.val.map StreamProof.byte))
    | _, _ => fail .panic
  format
    | .written size limit bytes, rows, format, budget =>
      ok (formatReply render engine size limit bytes rows format budget)
    | _, _, _, _ => fail .panic

theorem handoff (render : Except V2.ErrorCode V2.Read.Text → Output) (engine : V2.Last.Engine)
    (bytes : Slice Std.U8) (size : proto.message.Size)
    (format : proto.message.ReadFormat) (limit budget : Std.Usize) :
    replay (playback render engine) bytes size format limit budget =
      ok (render (V2.Last.render engine (Sizing.dimensions size) (Read.format format)
        limit.val budget.val (bytes.val.map StreamProof.byte))) := by
  rw [prepared]
  simp [playback, formatReply, V2.Last.render, Read.rows, Sizing.dimensions]

end Last
