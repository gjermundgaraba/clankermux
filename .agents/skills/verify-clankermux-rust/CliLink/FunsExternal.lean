module
public import CliLink.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace cli_link

def core.option.Option.map_or {T U F : Type} (f : core.ops.function.FnOnce F T U)
    (x : Option T) (y : U) (c : F) : Result U :=
  match x with
  | none => ok y
  | some z => f.call_once c z

def core.option.Option.and_then {T U F : Type} (f : core.ops.function.FnOnce F T (Option U))
    (x : Option T) (c : F) : Result (Option U) :=
  match x with
  | none => ok none
  | some z => f.call_once c z

def Shell.paint (s : Shell) := ok {s with painted := some s.outer}

def Connection.post (s : Connection) (a : Attempt) :=
  ok (s.send_result,{s with calls := s.calls ++ [a]})

def Connection.send (s : Connection) (k : proto.frame.FrameType) (ch : Std.U32) (data : Slice Std.U8) :=
  s.post (.Input k ch ⟨data⟩)

def Connection.send_json (s : Connection) (k : proto.frame.FrameType) (ch : Std.U32)
    (v : proto.message.Viewport) :=
  s.post (.Viewport k ch v)

def «open» (s : Connection) := ok s.opening

def core.time.Duration.Insts.CoreCmpOrd.cmp (a b : Nat) := ok (compare a b)

def core.time.Duration.Insts.CoreOpsArithMulU32Duration.mul (d : Nat) (n : Std.U32) :=
  if d * n.val < 2^64 * 1000000000 then ok (d * n.val) else fail .panic
