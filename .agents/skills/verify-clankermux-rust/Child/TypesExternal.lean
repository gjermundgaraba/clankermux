module
public import Signals.Types
@[expose] public section
open Aeneas Aeneas.Std

namespace child

abbrev rustix.pid.Pid := signals.rustix.pid.Pid

structure jiff.timestamp.Timestamp where
  instant : Int
  display : Int → Result String

abbrev tokio.process.Child := Option Std.U32

end child
