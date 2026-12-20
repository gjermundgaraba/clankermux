module
public import Model.Types
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
namespace logcheck

abbrev core.io.error.Error := String
abbrev std.fs.Metadata := Std.U64
structure std.fs.File where
  stat : core.result.Result std.fs.Metadata core.io.error.Error
  output : List Std.U8
  damaged : Option (Slice Std.U8)
abbrev std.path.Path := core.result.Result std.fs.File core.io.error.Error
abbrev std.path.PathBuf := std.path.Path

end logcheck
