module
public import Model.Types
public import Library
@[expose] public section
open Aeneas.Std

abbrev core.sync.atomic.private.Align1 (T : Type) := T
abbrev core.sync.atomic.Atomic (T _ : Type) := T
abbrev std.sync.poison.mutex.Mutex (T : Type) := T
abbrev std.sync.poison.mutex.MutexGuard (T : Type) := T
abbrev std.sync.poison.PoisonError (_ : Type) := Unit
abbrev alloc.sync.Weak (T _ : Type) := Option T
abbrev tokio.runtime.task.join.JoinHandle (_ : Type) := Bool
abbrev std.hash.random.RandomState := Unit
abbrev std.hash.random.DefaultHasher := Unit

structure std.collections.hash.map.HashMap (K V S A : Type) where
  entries : List (K × V)

structure std.collections.hash.map.Values (K V : Type) where
  remaining : List V

inductive serde_json.value.Value where
  | object (fields : Str → Option Value)
  | text (s : String)
  | integer (i : Int)
  | other
abbrev core.mem.maybe_uninit.MaybeUninit (T : Type) := Option T
abbrev gate.core.num.error.ParseIntError := Unit
abbrev core.sync.atomic.private.Align8 (T : Type) := T
abbrev gate.proto.message.Viewport := entry.proto.message.Viewport
