import V2.ClientReply
import ClientStep.Funs
import InboxProof

open Aeneas Aeneas.Std Result client_step
namespace ClientReply
open V2.AttachmentEnd V2.Client

@[local simp] private theorem ordinaryLoan (T : Type) : @Loan.mutable T ordinary = false := rfl

theorem codes (c : gate.proto.message.ErrorCode) :
    (code c).ctorIdx = c.ctorIdx ∧ gateCode (code c) = c ∧
    keeps_attachment (code c) = ok (Admission.error c).keepsAttachment := by
  have round : gateCode (code c) = c := by cases c <;> rfl
  exact ⟨by cases c <;> rfl, round, by rw [keeps_attachment,round,Admission.keep]⟩

def why : delivery.proto.message.ClosedReason → Reason
  | .Closed => .closed
  | .Removed => .removed
  | .Stopping => .stopping
  | .Detached => .detached

theorem reasons (c : delivery.proto.message.ClosedReason) :
    (why c).ctorIdx = c.ctorIdx ∧ (reason c).ctorIdx = c.ctorIdx := by
  cases c <;> exact ⟨rfl,rfl⟩

variable {H : Type} (h : Handler H) (d : core.default.Default H)

def visible : State H → Option (Terminal H)
  | .Opening => none
  | .Ended t => t
  | .Streaming t => some t
  | .Bootstrapping dec _ _ => dec.terminal

def retain : State H → Option (Terminal H)
  | .Bootstrapping dec _ _ => match dec.into with | .Ok t => some t | .Err _ => none
  | other => visible other

def ending (s : Attachment H) := {s with state := .Ended (retain s.state)}

def display : State H → Display (Terminal H)
  | .Opening => .opening
  | .Bootstrapping dec _ _ => .snapshot dec.terminal (match dec.into with | .Ok t => some t | .Err _ => none)
  | .Streaming t => .streaming t
  | .Ended t => .ended t

theorem fields (s : State H) :
    display s = (match s with
      | .Opening => .opening
      | .Bootstrapping dec _ _ => .snapshot dec.terminal (match dec.into with | .Ok t => some t | .Err _ => none)
      | .Streaming t => .streaming t
      | .Ended t => .ended t) ∧
    (display s).current = visible s ∧ (display s).finish = .ended (retain s) := by
  cases s <;> exact ⟨rfl,rfl,rfl⟩

include h d

theorem deliver (s : Attachment H) (a : Action) (seen : Calls Action (Terminal H)) :
    s.deliver h d a seen = ok (s,seen ++ [(a, visible s.state, s.session)]) := by
  cases s with
  | mk _ _ st _ _ =>
    cases st <;> simp [Attachment.deliver, State.term, Decoder.impl.terminal,
      core.option.Option.as_ref, core.option.Option.as_mut, observe, visible]

theorem ended (s : Attachment H) : s.end h d = ok (ending s) := by
  cases q : s.state with
  | Bootstrapping dec _ _ =>
    cases eq : dec.into <;> simp [Attachment.end, core.mem.replace, Decoder.into_terminal, q, ending, retain,
      eq, core.result.Result.ok]
  | Ended t => cases t <;> simp [Attachment.end, core.mem.replace, q, ending, retain, visible]
  | _ => simp [Attachment.end, core.mem.replace, q, ending, retain, visible]

def bell (c : Console) : Console :=
  let beep := Effect.write [7#u8]
  let sent := c.done ++ [(beep,c.result c.done beep)]
  {c with done := sent ++ [(Effect.flush,c.result sent .flush)]}

omit h d in
theorem writes (c : Console) (bytes : Slice Std.U8) :
    let e := Effect.write bytes.val
    let first := c.done ++ [(e,c.result c.done e)]
    write_out c bytes = ok {c with done := first ++ [(Effect.flush,c.result first .flush)]} := by
  simp [write_out, Console.write_all, Console.flush, Console.attempt]

theorem closed (s : Attachment H) (f : Frame) (decode : Decode)
    (tag : f.header.frame_type = .Closed) (kind : delivery.proto.message.ClosedReason)
    (text : Option String) (parsed : decode.closed f.payload = .ok (kind,text)) :
    let c : proto.message.Closed := ⟨reason kind,text⟩
    s.handle h d f [] decode = ok (.Ok (), ending s,[(.Closed c,retain s.state,s.session)]) := by
  simp [Attachment.handle,tag,Frame.closed,parsed,client_step.core.result.Result.Insts.CoreOpsTry.branch,
    borrow, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
    ended,deliver]
  exact ⟨rfl,rfl⟩

theorem gap (s : Attachment H) (f : Frame) (decode : Decode)
    (tag : f.header.frame_type = .Gap) (first last : Std.U64)
    (parsed : decode.gap f.payload = .ok (first,last)) :
    s.handle h d f [] decode =
      ok (.Ok (), {s with state := .Opening},[(.Gap ⟨first,last⟩,none,s.session)]) := by
  simp [Attachment.handle, tag, Frame.gap, parsed, client_step.core.result.Result.Insts.CoreOpsTry.branch,
    borrow, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
    deliver,visible]

theorem discarded (s : Attachment H) (f : Frame) (decode : Decode)
    (tag : f.header.frame_type = .Gap) (first last : Std.U64)
    (parsed : decode.gap f.payload = .ok (first,last)) :
    let after := (display s.state).gap
    ∃ next, s.handle h d f [] decode =
        ok (.Ok (),next,[(.Gap ⟨first,last⟩,after.current,s.session)]) ∧
      display next.state = after :=
  ⟨_,gap h d s f decode tag first last parsed,rfl⟩

theorem refusal (s : Attachment H) (f : Frame) (decode : Decode)
    (tag : f.header.frame_type = .Error) (k : gate.proto.message.ErrorCode) (id : Option Std.I64)
    (text : String) (parsed : decode.error f.payload = .ok (id,k,text)) :
    let e : proto.message.ErrorMessage := ⟨id, code k, text⟩
    let keep := (Admission.error k).keepsAttachment
    let act := if keep then Action.Refused e else Action.Ended e
    let next := if keep then s else ending s
    s.handle h d f [] decode = ok (.Ok (), next,[(act,visible next.state,s.session)]) := by
  simp [Attachment.handle,tag,Frame.errormessage,parsed,client_step.core.result.Result.Insts.CoreOpsTry.branch,
    borrow, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
    (codes k).2.2,ended,deliver]
  cases (Admission.error k).keepsAttachment <;> rfl

def applyOne (shell : Shell) (result : core.result.Result Unit client_step.Error)
    (calls : Calls Action (Terminal H)) : Result (Path × Shell) := do
  let (outcome, later) ← match calls with
    | [(a,_,_)] => shell.apply a
    | [] => ok (none,shell)
    | _ => fail .panic
  following later result outcome

def step (s : Attachment H) (f : Frame) (decode : Decode) (shell : Shell) :
    Result (Attachment H × Calls Action (Terminal H) × Path × Shell) := do
  let (result, after, calls) ← s.handle h d f [] decode
  let (path, next) ← applyOne shell result calls
  ok (after,calls,path,next)

theorem stop (s : Attachment H) (f : Frame) (decode : Decode)
    (tag : f.header.frame_type = .Closed) (kind : delivery.proto.message.ClosedReason)
    (text : Option String) (parsed : decode.closed f.payload = .ok (kind,text)) (shell : Shell) :
    let c : proto.message.Closed := ⟨reason kind,text⟩
    react (.closed (why kind) text) = .closed ∧
    step h d s f decode shell = ok (ending s, [(.Closed c,retain s.state,s.session)],.Stop (.Closed c),shell) := by
  simp [react,step,closed h d s f decode tag kind text parsed,applyOne,Shell.apply,following]

def keepRunning (shell : Shell) : Path × Shell :=
  if shell.reopen then (.Fresh,{shell with reopen := false}) else (.Remain,shell)

theorem opening (s : Attachment H) (f : Frame) (decode : Decode)
    (tag : f.header.frame_type = .Gap) (first last : Std.U64)
    (parsed : decode.gap f.payload = .ok (first,last)) (shell : Shell) :
    step h d s f decode shell =
      ok ({s with state := .Opening},[(.Gap ⟨first,last⟩,none,s.session)],keepRunning shell) := by
  cases q : shell.reopen <;> simp [step, gap h d s f decode tag first last parsed, applyOne,
    Shell.apply,following,keepRunning,q]

theorem applied (s : Attachment H) (f : Frame) (decode : Decode)
    (tag : f.header.frame_type = .Error) (k : gate.proto.message.ErrorCode) (id : Option Std.I64)
    (text : String) (parsed : decode.error f.payload = .ok (id,k,text)) (shell : Shell) :
    let e : proto.message.ErrorMessage := ⟨id, code k, text⟩
    step h d s f decode shell = match react (.error (Admission.error k) text) with
      | .bell => ok (s,[(.Refused e,visible s.state,s.session)],keepRunning {shell with console := bell shell.console})
      | .retry => ok (ending s,[(.Ended e,retain s.state,s.session)],.Fresh,{shell with reopen := false})
      | .failed => ok (ending s,[(.Ended e,retain s.state,s.session)],.Stop (.Failed e),shell)
      | .closed => fail .panic := by
  have action := refusal h d s f decode tag k id text parsed
  rw [step, action]
  cases k <;> simp [applyOne, react, Admission.error, V2.ErrorCode.keepsAttachment, client_step.code,
    Shell.apply, proto.message.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq,
    proto.message.ErrorCode.read_discriminant, following, ending, visible, writes, lift]
  all_goals cases shell.reopen <;> simp [keepRunning, bell]

theorem malformed (s : Attachment H) (f : Frame) (decode : Decode)
    (shell : Shell) (msg : String)
    (parse : (f.header.frame_type = .Closed ∧ decode.closed f.payload = .error msg) ∨
             (f.header.frame_type = .Error ∧ decode.error f.payload = .error msg) ∨
             (f.header.frame_type = .Gap ∧ decode.gap f.payload = .error msg)) :
    step h d s f decode shell = ok (s, [],.Failed (.Protocol msg),shell) := by
  rcases parse with ⟨t,p⟩ | ⟨t,p⟩ | ⟨t,p⟩ <;>
    simp [step, Attachment.handle, t, p, Frame.closed, Frame.errormessage, Frame.gap, applyOne, following,
      client_step.core.result.Result.Insts.CoreOpsTry.branch,
    borrow, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem observed (s : Attachment H) (f : Frame) (decode : Decode)
    (n : Notice) (message :
      (∃ k t, f.header.frame_type = .Closed ∧ decode.closed f.payload = .ok (k,t) ∧ n = .closed (why k) t) ∨
      (∃ i k t, f.header.frame_type = .Error ∧ decode.error f.payload = .ok (i,k,t) ∧
        n = .error (Admission.error k) t)) :
    ∃ a next, s.handle h d f [] decode =
        ok (.Ok (),next,[(a, ((display s.state).after n).current, s.session)]) ∧
      display next.state = (display s.state).after n := by
  have finish := (fields s.state).2.2
  rcases message with ⟨k,t,tag,p,rfl⟩ | ⟨i,k,t,tag,p,rfl⟩
  · refine ⟨.Closed ⟨reason k,t⟩, ending s, ?_⟩
    simp [closed h d s f decode tag k t p,Display.after,Notice.ends,finish,Display.current]
    rfl
  · rw [refusal h d s f decode tag k i t p]
    cases keep : (Admission.error k).keepsAttachment <;>
      simp [Display.after,Notice.ends,keep,finish,(fields s.state).2.1]
    exact ⟨rfl,rfl⟩

end ClientReply
