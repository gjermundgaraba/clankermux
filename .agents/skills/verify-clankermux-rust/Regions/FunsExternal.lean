module
public import Regions.Types
@[expose] public section
open Aeneas Aeneas.Std Result readtext

def core.num.Usize.saturating_mul (x y : Std.Usize) : Result Std.Usize :=
  UScalar.tryMk .Usize (min Std.Usize.max (x.val * y.val))

namespace readtext

def rowResult : Option Std.U32 → Result (core.result.Result ScrollbackRow ghostty_vt.Error)
  | some row => ok (.Ok row)
  | none => ok (.Err .LimitExceeded)

def Term.history_start (t : Term) (n : Std.Usize) := rowResult (t.start n.val)
def Term.screen_top (t : Term) := rowResult t.top
def Term.alternate_screen (t : Term) := ok t.alternate

def internal (_ : ghostty_vt.Error) : Result (proto.message.ErrorCode × String) :=
  ok (.Internal, "")

end readtext
