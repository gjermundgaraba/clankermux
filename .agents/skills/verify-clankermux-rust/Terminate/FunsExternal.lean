module
public import Terminate.Types
public import Inbox.Funs
public import Delivery.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace terminate


def Channels.drain_all {T : Type} (s : Channels T) : Result (Channels T × Channels T) :=
  ok (s,.from [] (by simp))

def Pending.clear (_ : Pending) : Result Pending := ok []

abbrev Port.«end» := @inbox.Sender.end Frame
abbrev loss_frame := delivery.loss_frame
