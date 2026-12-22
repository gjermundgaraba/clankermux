import V2.Receive
import V2.Welcome

namespace V2.Client.Reopening

inductive Action where
  | close
  | disconnect
  | connect
  | openChannel (resume : Option Opening.Resume)
  deriving DecidableEq

def allowed (start : Cursor) (offset : Nat) (bytes : List UInt8) (path : List Action) : Prop :=
  (accept start (.output offset bytes) true true).status = .desync ∧
    (path = [.close,.openChannel none] ∨ path = [.disconnect,.connect,.openChannel none])

theorem wrongOffset (start : Cursor) (offset : Nat) (bytes : List UInt8) (path : List Action) :
    allowed start offset bytes path ↔ offset ≠ start.offset ∧
      (path = [.close,.openChannel none] ∨ path = [.disconnect,.connect,.openChannel none]) := by
  by_cases h : offset = start.offset <;> simp [allowed,accept,h]

open Opening

def automatic (ctx : Context) (request : Request) (target : Option Opening.Session) :
    Except ErrorCode Opening.Admission :=
  match Access.openDecision ctx.authority request.session request.readOnly with
  | .error code => .error code
  | .ok readOnly =>
    match target with
    | none => .error .noSuchSession
    | some s =>
      if ctx.engine = some ctx.expected then
        Opening.accept {request with readOnly} s ctx.limit ctx.incarnation
      else .error .engineMismatch

theorem decision (ctx : Context) (request : Request) (noSize : request.viewport = none)
    (target : Option Opening.Session) :
    process ctx .free false (some request) target = automatic ctx request target := by
  cases auth : Access.openDecision ctx.authority request.session request.readOnly <;>
    cases target <;> by_cases same : ctx.engine = some ctx.expected <;>
    simp [automatic,process,preflight,decode,authorize,validate,auth,noSize,same,Bind.bind,Except.bind] <;> rfl

end V2.Client.Reopening
