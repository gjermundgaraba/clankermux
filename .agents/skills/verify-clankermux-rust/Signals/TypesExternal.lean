module
public import Sealed.Types
public import IdentityModel.Types
@[expose] public section
open Aeneas Aeneas.Std

namespace signals
abbrev std.process.ExitStatus := Option Std.I32 × Option Std.I32
abbrev rustix.pid.Pid := Std.I32
abbrev rustix.signal.Signal := Std.I32

structure os.Session where
  session : lifecycle.Session
  pgid : Std.U32
  slave : String

structure os.Registry where
  state : lifecycle.State
  locked : Nat → os.Session

abbrev os.Reap := core.result.Result std.process.ExitStatus Unit

inductive os.Action where
  | command (leader signal : Std.I32)
  | timeout (duration : core.time.Duration)
  | wait

structure os.Child where
  id : Option Std.U32
  during : core.result.Result os.Reap Unit
  after : os.Reap
  actions : List os.Action

structure os.Pending where
  group : Bool
  pid : Int
  signal : Int

structure os.Trace where
  holders : Str → alloc.vec.Vec Std.U32
  pids : alloc.vec.Vec Std.I32
  sid : Std.I32 → Std.I32
  pgid : Std.I32 → Option Std.I32
  accept : os.Pending → Bool
  calls : List os.Pending

abbrev os.Effect := os.Trace → Result (Bool × os.Trace)

namespace os

abbrev Path := Option Str
structure Entry where
  fileName : Path
  target : Path

abbrev Entries := List (Option Entry)
abbrev Proc := Str → Option Entries
abbrev Rows := List Entry
abbrev Numbers := List Std.I32
abbrev Fds := Entries
abbrev Files := Rows
abbrev Descriptors := List (Std.I32 × Std.U32)

structure View where
  files : Std.I32 → Option Fds
  capacity : Std.I32 → Std.I32
  rows : Std.I32 → Descriptors × Std.I32
  inspect : Std.I32 → Std.I32 → Std.I32 → Std.I32 × Str

end os

end signals
