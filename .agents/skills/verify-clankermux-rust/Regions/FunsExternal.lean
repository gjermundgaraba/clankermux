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

def Term.row_continues (t : Term) (row : ScrollbackRow) : Result (core.result.Result Bool ghostty_vt.Error) :=
  ok (match t.wrap row.val with | some b => .Ok b | none => .Err .LimitExceeded)
def Term.screen_top (t : Term) := rowResult t.top
def Term.alternate_screen (t : Term) := ok t.alternate

def internal (_ : ghostty_vt.Error) : Result (proto.message.ErrorCode × String) :=
  ok (.Internal, "")

end readtext
