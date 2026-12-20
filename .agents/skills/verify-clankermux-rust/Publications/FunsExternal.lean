
def alloc.string.String.Insts.CoreDefaultDefault.default : Result String := ok ""

def core.time.Duration.Insts.CoreCmpPartialEqDuration.eq (a b : Nat) := ok (a == b)

def core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp (a b : Nat) :=
  ok (some (compare a b))

def std.time.Instant.duration_since (now earlier : Nat) := ok (now - earlier)

namespace entry.journal.publication

def SlotsEntry.get (m : Slots runner.Entry) (id : String) := ok (m id)

def visit {T F : Type} (p : FnMut F T (Bool × T)) : List T → F → Result (List T × List T)
  | [], _ => ok ([], [])
  | x :: xs, f => do
    let ((keep, y), g) ← p.call_mut f x
    let (all, kept) ← visit p xs g
    ok (y :: all, if keep then y :: kept else kept)

def retain {T F : Type} (p : FnMut F T (Bool × T)) (v : alloc.vec.Vec T) (f : F) :
    Result (alloc.collections.vec_deque.VecDeque T alloc.alloc.Global × alloc.vec.Vec T) := do
  let (all, kept) ← visit p v.val f
  if h : kept.length ≤ Std.Usize.max then ok (⟨all, 0⟩, .from kept h) else fail .panic

def literal (s : Str) := ok (String.ofList ((show Slice Std.U8 from s).val.map fun b => Char.ofNat b.val))

def closed_text (reason : proto.message.ClosedReason) : Result String := ok (match reason with
  | .Closed => "closed"
  | .Removed => "removed"
  | .Stopping => "stopping"
  | .Detached => "detached")

def error_text (e : proto.message.ErrorCode) : Result String := ok (match e with
  | .ProtocolError => "protocol_error"
  | .VersionMismatch => "version_mismatch"
  | .InvalidRequest => "invalid_request"
  | .LimitExceeded => "limit_exceeded"
  | .NoSuchSession => "no_such_session"
  | .NoSuchAttachment => "no_such_attachment"
  | .NotRunning => "not_running"
  | .Running => "running"
  | .SignalFailed => "signal_failed"
  | .EngineMismatch => "engine_mismatch"
  | .ChannelInUse => "channel_in_use"
  | .ReadOnly => "read_only"
  | .InputOverflow => "input_overflow"
  | .TooSlow => "too_slow"
  | .Cancelled => "cancelled"
  | .ScopeUnavailable => "scope_unavailable"
  | .Internal => "internal")

end entry.journal.publication

def entry.core.slice.Slice.first {T : Type} (s : Slice T) := ok s.val.head?

set_option linter.dupNamespace false in
def core.iter.sources.once.once {T : Type} (x : T) := ok (some x)

def core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next {T : Type}
    (o : Option T) : Result (Option T × Option T) := ok (o, none)

open core.iter.traits.collect

def core.iter.traits.iterator.Iterator.chain.default {A B I T : Type}
    (_ : Iterator A T) (b : IntoIterator B T I) (first : A) (second : B) :
    Result (core.iter.adapters.chain.Chain A I) := do
  let i ← b.into_iter second
  ok (first, i)

def core.iter.drainItems {I T : Type} (it : Iterator I T) (input : I) : Result (List T) := do
  let (item, tail) ← it.next input
  match item with
  | none => ok []
  | some x =>
    let xs ← core.iter.drainItems it tail
    ok (x :: xs)
partial_fixpoint

def core.iter.traits.iterator.Iterator.count.default {I T : Type} (it : Iterator I T) (i : I) :
    Result Std.Usize := do
  let xs ← core.iter.drainItems it i
  UScalar.tryMk .Usize xs.length

def entry.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend {T : Type} (_ : Type) {I J : Type}
    (it : IntoIterator I T J) (v : alloc.vec.Vec T) (input : I) : Result (alloc.vec.Vec T) := do
  let i ← it.into_iter input
  let xs ← core.iter.drainItems it.iteratorInst i
  if h : (v.val ++ xs).length ≤ Std.Usize.max then ok (.from (v.val ++ xs) h) else fail .panic

def alloc.vec.Vec.split_off {T A : Type} (_ : core.clone.Clone A) (v : alloc.vec.Vec T)
    (i : Std.Usize) : Result (alloc.vec.Vec T × alloc.vec.Vec T) :=
  if i.val ≤ v.val.length then
    have bound : v.val.length ≤ Std.Usize.max := v.slice.property
    ok (.from (v.val.drop i.val) (by simp; omega), .from (v.val.take i.val) (by simp))
  else fail .panic
