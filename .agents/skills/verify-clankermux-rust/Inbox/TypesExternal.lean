module
public import Delivery.Types
public import Queue.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace inbox

abbrev Frame := delivery.Frame
abbrev Posts (T : Type) := List (Std.Usize × T × Option Nat × Bool)

structure tokio.sync.mpsc.unbounded.UnboundedSender (T : Type) where
  key : Std.Usize
  closed : Bool
  accepts : T → Bool

abbrev tokio.sync.semaphore.Semaphore := Option Nat
abbrev tokio.sync.semaphore.OwnedSemaphorePermit := Nat
abbrev Visits (T : Type) := List T

abbrev tokio.sync.mpsc.unbounded.WeakUnboundedSender (T : Type) :=
  Option (tokio.sync.mpsc.unbounded.UnboundedSender T)
