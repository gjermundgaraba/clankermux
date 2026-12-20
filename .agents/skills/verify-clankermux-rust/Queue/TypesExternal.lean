module
public import AttachmentEndModel.Types
@[expose] public section
open Aeneas.Std

abbrev input.tokio.sync.mpsc.unbounded.UnboundedSender (T : Type) := T → Bool
abbrev input.tokio.sync.semaphore.Semaphore := Option Nat
abbrev input.tokio.sync.semaphore.OwnedSemaphorePermit := Nat
