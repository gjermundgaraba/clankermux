module
public import Library
public import Signals.FunsExternal
public import Child.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace child

abbrev rustix.pid.Pid.from_raw := signals.rustix.pid.Pid.from_raw

def tokio.process.Child.id (pid : tokio.process.Child) := ok pid

def jiff.timestamp.Timestamp.Insts.CoreFmtDisplay.fmt (_ : jiff.timestamp.Timestamp)
    (f : core.fmt.Formatter) : Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (.Ok (), f)

def alloc.string.ToString.Blanket.to_string (_ : core.fmt.Display jiff.timestamp.Timestamp)
    (t : jiff.timestamp.Timestamp) := t.display t.instant

end child
