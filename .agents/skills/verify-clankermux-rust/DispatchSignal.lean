import Dispatch
import Signals

open Aeneas Aeneas.Std Result gate
open V2.Dispatch

namespace Operation

abbrev SignalAnswer := core.result.Result Unit (signals.proto.message.ErrorCode × String)
abbrev SignalResponse := core.result.Result Unit Reason

def sameSignal (session unknown : String) : SignalAnswer → SignalResponse → Prop
  | .Ok _, .Ok _ => True
  | .Err (.InvalidRequest, _), .Err (.InvalidRequest, y) => y = unknown
  | .Err (.NoSuchSession, _), .Err (.NoSuchSession, y) => y = "no session " ++ session
  | .Err (.NotRunning, x), .Err (.NotRunning, y) => x = y
  | .Err (.SignalFailed, x), .Err (.SignalFailed, y) => x = y
  | _, _ => False

def publicCode : SignalResponse → Option V2.ErrorCode
  | .Ok _ => none
  | .Err (code, _) => some (Admission.error code)

private theorem observed {t result want} (valid : SignalProof.conforms t result want)
    (session message : String) :
    ∃ actual reply, result = ok (actual, SignalProof.record t want.effects) ∧
      sameSignal session message actual reply ∧ publicCode reply = want.error := by
  rcases want with ⟨error, effects⟩
  obtain ⟨actual, call, spec⟩ := valid
  dsimp only at spec ⊢
  refine ⟨actual, ?_⟩
  split at spec
  · exact ⟨.Ok (), call, trivial, rfl⟩
  · exact ⟨.Err (.NoSuchSession, "no session " ++ session), call, rfl, rfl⟩
  · exact ⟨.Err (.NotRunning, _), call, rfl, rfl⟩
  · exact ⟨.Err (.InvalidRequest, message), call, rfl, rfl⟩
  · exact ⟨.Err (.SignalFailed, _), call, rfl, rfl⟩
  · contradiction

def wanted (t : signals.os.Trace) (entry : Option SignalProof.LiveTarget) (nm : Option String) :=
  let req := SignalProof.request nm
  V2.Signals.control .linux req (SignalProof.lookup entry) (SignalProof.found t)
    (SignalProof.accept t) (SignalProof.observed entry (V2.Signals.requested .linux req) (SignalProof.accept t))

def forwarded (id : Std.I64) : SignalResponse → core.result.Result (gate.Progression Unit) Reason
  | .Ok _ => .Ok (.Reply id ())
  | .Err e => .Err e

theorem signal (t : signals.os.Trace) (r : signals.os.Registry)
    (p : gate.proto.message.SignalParams) (id : Std.I64) (prior : Bool)
    (a : gate.Answers Unit) (len : p.session.toByteArray.size ≤ Std.U32.max)
    (size : p.signal.toByteArray.size ≤ Std.U32.max)
    (room : SignalProof.fits (SignalProof.selected r (toStr p.session len))) :
    let want := wanted t (SignalProof.selected r (toStr p.session len)) (some p.signal)
    let diagnostic := "unknown signal " ++ p.signal
    ∃ n actual reply out,
      signals.signal_by_name signals.SIGNALS (toStr p.signal size) = ok n ∧
      n.map (·.val) = V2.Signals.number .linux (V2.Signals.bytes p.signal) ∧
      signals.dispatch signals.SIGNALS t r (.Signal p.session p.signal) =
        ok (actual, SignalProof.record t want.effects) ∧
      sameSignal p.session diagnostic actual reply ∧ publicCode reply = want.error ∧
      gate.invoke none prior id (.Signal p)
        {a with known_signal := n, typed := reply, signal_error := diagnostic} = ok out ∧
      out.1 = forwarded id reply ∧
      match n with
      | some sig => out = (forwarded id reply, some (none, .Signal p, .Named sig), prior)
      | none => out = (.Err (.InvalidRequest, diagnostic), none, prior) ∧
          want.error = some .invalidRequest ∧ want.effects = [] := by
  intro want diagnostic
  obtain ⟨n, run, number⟩ := SignalProof.named p.signal size
  have length : ∀ s ∈ some p.signal, s.toByteArray.size ≤ Std.U32.max := by simpa
  obtain ⟨actual, reply, issued, link, code⟩ :=
    observed (SignalProof.dispatchObserved t r p.session (some p.signal) len length room) p.session diagnostic
  cases n with
  | none =>
    have no : V2.Signals.requested .linux (SignalProof.request (some p.signal)) = none :=
      number.symm
    have rejected : want.error = some .invalidRequest ∧ want.effects = [] := by
      simp [want, wanted, V2.Signals.control, no]
    refine ⟨none, actual, reply, (.Err (.InvalidRequest, diagnostic), none, prior),
      run, number, issued, link, code, ?_, ?_, rfl, rejected⟩
    · simp [gate.invoke, core.option.Option.ok_or_else,
        gate.invoke.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · change publicCode reply = want.error at code
      have err := code.trans rejected.1
      unfold sameSignal at link
      split at link <;> first | contradiction | (rw [link]; rfl) | cases err
  | some n =>
    refine ⟨some n, actual, reply, (forwarded id reply, some (none, .Signal p, .Named n), prior),
      run, number, issued, link, code, ?_, rfl, rfl⟩
    cases reply <;>
      simp [gate.invoke, gate.«using», core.option.Option.ok_or_else, forwarded,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem hangup (t : signals.os.Trace) (r : signals.os.Registry)
    (p : gate.proto.message.SessionParams) (id : Std.I64) (prior : Bool)
    (a : gate.Answers Unit) (len : p.session.toByteArray.size ≤ Std.U32.max)
    (room : SignalProof.fits (SignalProof.selected r (toStr p.session len))) :
    let want := wanted t (SignalProof.selected r (toStr p.session len)) none
    ∃ actual reply,
      signals.dispatch signals.SIGNALS t r (.End p.session) = ok (actual, SignalProof.record t want.effects) ∧
      sameSignal p.session "" actual reply ∧ publicCode reply = want.error ∧
      gate.invoke none prior id (.End p) {a with typed := reply} =
        ok (forwarded id reply, some (none, .End p, .Hup), prior) := by
  intro want
  obtain ⟨actual, reply, issued, link, code⟩ :=
    observed (SignalProof.dispatchObserved t r p.session none len (by simp) room) p.session ""
  refine ⟨actual, reply, issued, link, code, ?_⟩
  cases reply <;> simp [gate.invoke, gate.«using», core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, forwarded]

end Operation
