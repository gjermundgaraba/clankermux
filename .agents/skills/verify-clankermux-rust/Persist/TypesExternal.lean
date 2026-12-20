module
public import Parking.Types
public import History.Types
public import V2.Persist
@[expose] public section
open Aeneas Aeneas.Std V2.Persist

abbrev os.Path := V2.Persist.Path
abbrev os.Env := String → Option String
abbrev os.OsString := String
abbrev os.File := Path
abbrev os.OpenOptions := Flags
structure os.DirBuilder where
  parents : Bool := false
  bits : Nat := 0o777
structure os.Entry where
  entryPath : Path
  number : Option Std.U64
abbrev os.ReadDir := List (Option os.Entry)
abbrev core.result.IntoIter (T : Type) := Option T

abbrev os.Public := entry.pages.Session
abbrev os.Records := statuscheck.Records
abbrev os.Commands := Saved.history.Commands

structure os.Device (T : Type) where
  world : World
  existsDir : Path → Bool
  busy : Bool
  read : Path → T
  encoded : T → alloc.vec.Vec Std.U8
  entries : os.ReadDir
