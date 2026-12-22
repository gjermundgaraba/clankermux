module
public import CliLink.Types
public import ClientStep.Funs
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

def core.option.Option.get_or_insert_with {T F : Type} (f : core.ops.function.FnOnce F Unit T)
    (x : Option T) (c : F) : Result (T × (T → Option T)) := do
  let v ← match x with
    | some v => ok v
    | none => f.call_once c ()
  ok (v,some)

def Shell.paint (s : Shell) := ok {s with painted := some s.outer}

def activity.Activity.default : Result activity.Activity := ok []

def activity.Activity.typed (past : activity.Activity) (bytes : Slice Std.U8) (observe : Observation) :=
  ok (observe past bytes.val,past ++ [bytes.val])

def active_size (c : Connection) := client_step.active_size ⟨c.welcome⟩

def succeeded : core.result.Result Unit Error → Bool
  | .Ok _ => true
  | .Err _ => false

def Connection.post (s : Connection) (a : Attempt) (r : core.result.Result Unit Error) :=
  ok (r,{s with calls := s.calls ++ [(a,succeeded r)]})

def Connection.send (s : Connection) (k : proto.frame.FrameType) (ch : Std.U32) (data : Slice Std.U8) :=
  s.post (.Input k ch ⟨data⟩) s.send_result

def Connection.send_json (s : Connection) (k : proto.frame.FrameType) (ch : Std.U32)
    (v : proto.message.Viewport) :=
  s.post (.Viewport k ch v) s.report_result

def «open» (automatic : Bool) (s : Shell) (c : Connection) :=
  ok (c.opening automatic s.opts.read_only s.outer)

def core.time.Duration.Insts.CoreCmpOrd.cmp (a b : Nat) := ok (compare a b)

def core.time.Duration.Insts.CoreOpsArithMulU32Duration.mul (d : Nat) (n : Std.U32) :=
  if d * n.val < 2^64 * 1000000000 then ok (d * n.val) else fail .panic
