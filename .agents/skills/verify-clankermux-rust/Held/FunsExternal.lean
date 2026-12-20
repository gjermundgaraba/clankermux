module
public import Held.Types
public import Model.Funs
public import FrameLayout.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

instance : ByteWidth client.Frame := ⟨client.width⟩

def client.proto.frame.FrameType.Insts.CoreFmtDebug.fmt (_ : client.proto.frame.FrameType) :=
  core.fmt.DebugUnit.fmt ()
