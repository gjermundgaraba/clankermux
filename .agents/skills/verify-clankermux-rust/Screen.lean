import V2.Screen
import ClientReply
import SnapshotTransferProof

open Aeneas Aeneas.Std Result client_step
open V2.Client.Screen SnapshotTransferProof
open ClientReply (deliver visible)

namespace Screen

variable {H : Type} (h : Handler H) (d : core.default.Default H)
abbrev Log (H : Type) := Calls client_step.Action (Terminal H)

@[local simp] private theorem ordinaryLoan (T : Type) : @Loan.mutable T ordinary = false := rfl

attribute [local simp] client_step.core.result.Result.Insts.CoreOpsTry.branch borrow
  Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from
  core.convert.IntoFrom.into client_step.alloc.string.String.Insts.CoreConvertFromShared0Str.from
  Rendezvous.bytesRoundtrip core.result.Result.map_err
  P.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once engine

def pushed (r : Reader H) (f : Frame) : Reader H :=
  {r.called (.push f.payload.val) with data := r.data ++ f.payload.val}

def enough (r : Reader H) (f : Frame) :=
  r.data.length + f.payload.val.length + 4294967295 ≤ Std.Usize.max

theorem found (dec : Decoder H) (r : Reader H) (f : Frame) (cap : enough r f) :
    dec.ready_available (pushed r f) =
      ok ((V2.SnapshotTransfer.readyEnd (octets r.data ++ octets f.payload.val)).isSome,
        (pushed r f).called .scan) := by
  have small : (pushed r f).data.length + 4294967295 ≤ Std.Usize.max := by
    simpa [enough,pushed] using cap
  have fit : (pushed r f).data.length ≤ Std.Usize.max := by omega
  have ready : Room (Slice.from (pushed r f).data fit) 10#usize := by
    apply scannerRoom
    · simp; scalar_tac
    · simpa using small
  obtain ⟨last,scan,value⟩ := SnapshotTransferProof.ready ready
  simp only [Decoder.ready_available,dite_eq_left fit,scan,bind_ok]
  simp [pushed,octets] at value ⊢
  rw [← value]
  simp

def action (r : Reader H) (f : Frame) (dec : Decoder H) :=
  observed (octets r.data) dec.terminal.isSome (.snapshot (octets f.payload.val))

theorem fields (x : Returned H) :
    x.after.terminal = x.terminal ∧ x.after.into = x.into ∧
    x.after.finished = x.finished ∧ x.after.drain = x.drain := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def answer (out : Returned H) : core.result.Result Unit client_step.Error :=
  match out.result with
  | .Ok _ => .Ok ()
  | .Err _ => .Err (.Protocol "engine")

theorem hidden (s : Attachment H) (f : Frame) (seen : Log H) (r : Reader H)
    (dec : Decoder H) (held : alloc.vec.Vec Frame) (n : Std.Usize)
    (boot : s.state = .Bootstrapping dec held n)
    (tag : f.header.frame_type = .Snapshot) (empty : dec.terminal = none)
    (cap : enough r f) :
    let data := (pushed r f).called .scan
    let x := r.begin data.data
    s.history h d f seen r =
      if action r f dec = .decode then
        ok (answer x,{s with state := .Bootstrapping x.after held n},
          if display (action r f dec) (match x.result with | .Ok _ => true | .Err _ => false) then seen ++ [(.Screen,x.terminal,s.session)] else seen,
          data.called .ready)
      else ok (.Ok (),s,seen,data) := by
  have push : dec.push (alloc.vec.Vec.deref f.payload) r = ok (dec,pushed r f) := by
    simp [Decoder.push,pushed,alloc.vec.Vec.deref]
  have clear : {dec with terminal := none} = dec := by rw [← empty]
  rw [Attachment.history]
  simp [tag,boot,push,Decoder.impl.terminal,core.option.Option.as_mut,core.option.Option.is_none,empty,clear,
    found dec r f cap,action,observed]
  have call : (pushed r f).begin = r.begin := rfl
  cases cut : V2.SnapshotTransfer.readyEnd (octets r.data ++ octets f.payload.val) with
  | none => simp [← boot]
  | some stop =>
    cases check : (r.begin (pushed r f).data).result <;>
      simp [call,Decoder.ready,deliver,visible,Reader.called,check,display,answer,Returned.after]

theorem history (s : Attachment H) (f : Frame) (seen : Log H) (r : Reader H)
    (dec : Decoder H) (held : alloc.vec.Vec Frame) (n : Std.Usize)
    (boot : s.state = .Bootstrapping dec held n)
    (tag : f.header.frame_type = .Snapshot) (t : Terminal H) (shown : dec.terminal = some t) :
    let data := pushed r f
    let x := r.append t data.data
    action r f dec = .history ∧
    s.history h d f seen r =
      ok (answer x,{s with state := .Bootstrapping x.after held n},seen,data.called .drain) := by
  have push : dec.push (alloc.vec.Vec.deref f.payload) r = ok (dec,pushed r f) := by
    simp [Decoder.push,pushed,alloc.vec.Vec.deref]
  have call : (pushed r f).append = r.append := rfl
  rw [Attachment.history]
  cases check : (r.append t (pushed r f).data).result <;>
    simp [tag,boot,push,Decoder.impl.terminal,core.option.Option.as_mut,core.option.Option.is_none,
      shown,action,observed,Decoder.impl.drain,call,answer,check]

theorem signal (s : Attachment H) (f : Frame) (seen : Log H) (r : Reader H)
    (dec : Decoder H) (held : alloc.vec.Vec Frame) (n : Std.Usize)
    (boot : s.state = .Bootstrapping dec held n)
    (tag : f.header.frame_type = .SnapshotReady) :
    let step := observed (octets r.data) dec.terminal.isSome .signal
    s.history h d f seen r =
      ok ((if step = .pass then .Ok () else .Err (.Protocol "SNAPSHOT_READY before READY")),s,seen,r) := by
  rw [Attachment.history]
  cases shown : dec.terminal <;>
    simp [tag,boot,Decoder.impl.terminal,core.option.Option.as_mut,core.option.Option.is_none,shown,observed] <;> rw [← shown] <;> simp [← boot]

theorem outside (s : Attachment H) (f : Frame) (seen : Log H) (r : Reader H)
    (other : ∀ dec held n, s.state ≠ .Bootstrapping dec held n)
    (tag : f.header.frame_type = .Snapshot ∨ f.header.frame_type = .SnapshotReady) :
    s.history h d f seen r =
      ok (.Err (.Protocol (match f.header.frame_type with
        | .Snapshot => "SNAPSHOT outside a bootstrap"
        | _ => "SNAPSHOT_READY outside a bootstrap")),s,seen,r) := by
  rw [Attachment.history]
  cases state : s.state <;> rcases tag with t|t <;> simp [state,t] at other ⊢
  all_goals rename_i dec held n; exact (other dec held n rfl rfl rfl).elim

theorem requested (r : Reader H) (f : Frame) :
    let data := pushed r f
    data.data = r.data ++ f.payload.val ∧
    (data.called .drain).calls = r.calls ++ [.push f.payload.val,.drain] ∧
    (data.called .scan).calls = r.calls ++ [.push f.payload.val,.scan] ∧
    ((data.called .scan).called .ready).calls = r.calls ++ [.push f.payload.val,.scan,.ready] ∧
    data.begin = r.begin ∧ data.append = r.append := by
  simp [pushed,Reader.called]

theorem early (s : Attachment H) (f last : Frame) (seen : Log H) (r : Reader H)
    (dec : Decoder H) (held : alloc.vec.Vec Frame) (n : Std.Usize)
    (boot : s.state = .Bootstrapping dec held n)
    (tag : f.header.frame_type = .Snapshot) (empty : dec.terminal = none)
    (marker : last.header.frame_type = .SnapshotReady)
    (cap : enough r f) (end_ : Nat)
    (cut : V2.SnapshotTransfer.readyEnd (octets r.data ++ octets f.payload.val) = some end_)
    (success : (r.begin (r.data ++ f.payload.val)).result = .Ok ())
    (t : Terminal H) (returned : (r.begin (r.data ++ f.payload.val)).terminal = some t) :
    let complete := (r.begin (r.data ++ f.payload.val)).after
    let post := {s with state := .Bootstrapping complete held n}
    let log : Log H := seen ++ [(.Screen,some t,s.session)]
    let read := ((pushed r f).called .scan).called .ready
    display (V2.Client.Screen.requested false (.snapshot (octets f.payload.val))) true = false ∧
    s.history h d f seen r = ok (.Ok (),post,log,read) ∧
    post.history h d last log read = ok (.Ok (),post,log,read) := by
  have contrast := V2.Client.Screen.early _ _ _ cut
  refine ⟨contrast.2.1,?_,?_⟩
  · rw [hidden h d s f seen r dec held n boot tag empty cap]
    simp [action,empty,observed,cut,pushed,display,answer,Reader.called,success,returned]
  · rw [signal h d _ _ _ _ (r.begin (r.data ++ f.payload.val)).after held n rfl marker]
    simp [observed,Returned.after,returned]

end Screen
