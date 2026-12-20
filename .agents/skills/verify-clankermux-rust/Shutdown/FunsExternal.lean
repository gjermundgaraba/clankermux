module
public import Life.Funs
public import Shutdown.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section

def core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add (x y : core.time.Duration) :
    Result core.time.Duration :=
  if x + y < (Std.U64.max + 1) * 1000000000 then ok (x + y) else fail .panic

namespace shutdown

def alloc.collections.linked_list.LinkedList.push_back {T A : Type}
    (xs : LinkedList T A) (x : T) := ok (xs ++ [x])

def Session.gone (s : Session) := s.session.gone

def Session.running (s : Session) : Result (core.result.Result Live Unit) := do
  let result ← s.session.running
  match result with
  | .Ok _ => ok (.Ok ⟨s.pgid, s.slave⟩)
  | .Err _ => ok (.Err ())

end shutdown
