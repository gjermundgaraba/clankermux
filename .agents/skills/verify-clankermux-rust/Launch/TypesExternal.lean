module
public import Queue.Types
@[expose] public section
open Aeneas
namespace launch
abbrev log.Directory := marker.env.Path × String × Std.U64
abbrev tempfile.NamedTempFile := String × lifecycle.tempfile.NamedTempFile
abbrev File := lifecycle.File

abbrev core.io.error.Error := Unit
abbrev std.ffi.os_str.OsStr := String
abbrev std.path.PathBuf := String

namespace alloc.collections.btree.map
abbrev BTreeMap (K V _A : Type) := List (K × V)
abbrev entry.OccupiedEntry (_K V _A : Type) := V
abbrev entry.VacantEntry (_K _V _A : Type) := Unit
end alloc.collections.btree.map

abbrev std.io.pipe.PipeWriter := Nat
abbrev std.os.fd.owned.OwnedFd := Nat
inductive std.process.Stdio where
  | nullDevice
  | writer (handle : Nat)
  | slave (handle : Nat)
end launch
