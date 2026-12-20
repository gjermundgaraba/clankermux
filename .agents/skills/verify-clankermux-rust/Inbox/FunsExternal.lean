module
public import Inbox.Types
public import InboxWidth.Funs
public import Gate.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
namespace inbox

instance : ByteWidth (Queued Frame) := ⟨width⟩

def tokio.sync.mpsc.unbounded.UnboundedSender.is_closed {T : Type}
    (tx : tokio.sync.mpsc.unbounded.UnboundedSender T) := ok tx.closed

def tokio.sync.semaphore.Semaphore.try_acquire_many_owned
    (s : _root_.alloc.sync.Arc tokio.sync.semaphore.Semaphore) (n : Std.U32) :
    Result (core.result.Result tokio.sync.semaphore.OwnedSemaphorePermit tokio.sync.batch_semaphore.TryAcquireError) :=
  ok (match s with
    | none => .Err .Closed
    | some free => if n.val ≤ free then .Ok n.val else .Err .NoPermits)

def post {T : Type} (tx : tokio.sync.mpsc.unbounded.UnboundedSender (Queued T)) (p : Posts T) (q : Queued T) :
    Result (core.result.Result Unit (tokio.sync.mpsc.error.SendError (Queued T)) × Posts T) :=
  ok (if tx.accepts q then .Ok () else .Err q, p ++ [(tx.key, q.value, q._permit, tx.accepts q)])

abbrev alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from

def end_routes (key : Std.Usize) (log : Trace) (e : EgressError) :=
  ok { log with calls := log.calls ++ [Visit.End key e] }

def Connection.ended (s : Connection) (log : Trace) : Result (Option EgressError × Trace) :=
  ok ((if log.calls.isEmpty then s.first else s.later),
    { log with calls := log.calls ++ [Visit.Check s.routes] })

def tokio.sync.mpsc.unbounded.WeakUnboundedSender.upgrade {T : Type}
    (s : tokio.sync.mpsc.unbounded.WeakUnboundedSender T) := ok s

def core.option.Option.ok_or {T : Type}
    (tx : Option (tokio.sync.mpsc.unbounded.UnboundedSender (Queued T))) (e : SendError T) :=
  Aeneas.Std.core.option.Option.ok_or tx e
