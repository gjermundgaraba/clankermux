module
public import Persist.Types
public import V2.Recovery
@[expose] public section
open Aeneas Aeneas.Std V2.Recovery
namespace startup

inductive std.path.Path where
  | root (dirs : Option (List (Option Directory)))
  | session (d : Directory)
  | child (d : Directory) (n : FileName)
  | leaf (d : Directory) (n : FileName) (part : Str)
  | part (part : Str)

abbrev std.path.PathBuf := std.path.Path
abbrev std.fs.DirEntry := std.path.Path
abbrev std.fs.ReadDir := List (Option std.fs.DirEntry)
abbrev std.fs.Metadata := Bool
abbrev std.ffi.os_str.OsStr := Sum FileName (Option String)
abbrev std.ffi.os_str.OsString := FileName
abbrev core.io.error.Error := Stat
abbrev core.num.error.ParseIntError := Unit
abbrev core.array.iter.IntoIter (T : Type) (_ : Std.Usize) := List T

abbrev core.result.IntoIter (T : Type _) := Option T

structure core.iter.adapters.flatten.Flatten (I X Y U : Type _) where
  source : I
