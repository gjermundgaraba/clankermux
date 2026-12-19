import Model.Funs
import V2.Read

open Aeneas Aeneas.Std Result entry entry.proto.message

namespace Read

def scope : ReadScope → V2.Read.Scope
  | .Screen => .screen
  | .History => .history
  | .Alternate => .alternate
  | .LastCommand => .lastCommand

def format : ReadFormat → V2.Read.Format
  | .Text => .text
  | .Vt => .vt
  | .Html => .html

def rows : read.Rows → V2.Read.Rows
  | .Screen n => .screen n.val
  | .History => .history
  | .Alternate => .alternate
  | .LastCommand => .lastCommand

theorem formatOf (p : ReadParams) :
    ∃ f, read.format_of p = ok f ∧ format f = V2.Read.format (p.format.map format) := by
  rcases p with ⟨_, _, f, _⟩
  cases f <;> exact ⟨_, rfl, rfl⟩

theorem select (p : ReadParams) :
    match V2.Read.select (p.scope.map scope) (p.scrollback.map UScalar.val) with
    | .ok expected => ∃ r, read.Rows.of p = ok (.Ok r) ∧ rows r = expected
    | .error e => e = .invalidRequest ∧ ∃ msg, read.Rows.of p = ok (.Err (.InvalidRequest, msg)) := by
  rcases p with ⟨_, n, _, s⟩
  cases s
  case' some s => cases s
  all_goals cases n
  all_goals simp [V2.Read.select, scope, read.Rows.of, lift, core.option.Option.unwrap_or_default,
    ReadScope.Insts.CoreDefaultDefault.default, rows,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, core.convert.IntoFrom.into]

end Read
