module
public import Queue.Types
public import Gate.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

def input.alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from

def input.alloc.sync.Arc.Insts.CoreCloneClone.clone {T A : Type} (_ : input.core.alloc.AllocatorClone A)
    (s : alloc.sync.Arc T) := ok s

def input.tokio.sync.mpsc.unbounded.UnboundedSender.send {T : Type}
    (tx : input.tokio.sync.mpsc.unbounded.UnboundedSender T) (unit : T) :
    Result (core.result.Result Unit (input.tokio.sync.mpsc.error.SendError T)) :=
  ok (if tx unit then .Ok () else .Err unit)

def input.tokio.sync.semaphore.Semaphore.try_acquire_many_owned
    (s : alloc.sync.Arc input.tokio.sync.semaphore.Semaphore) (n : Std.U32) :
    Result (core.result.Result input.tokio.sync.semaphore.OwnedSemaphorePermit input.tokio.sync.batch_semaphore.TryAcquireError) :=
  ok (match s with
    | none => .Err .Closed
    | some free => if n.val ≤ free then .Ok n.val else .Err .NoPermits)
