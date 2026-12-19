module
public import Gate.FunsExternal
public import Log.FunsExternal
public import Model.Funs
public import Life.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section

namespace lifecycle

def Str.Insts.CoreCmpPartialOrdStr.partial_cmp (_ _ : Str) : Result (Option Ordering) := fail .panic
def Str.Insts.CoreCmpOrd.cmp (_ _ : Str) : Result Ordering := fail .panic
def alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp (_ _ : String) :
    Result (Option Ordering) := fail .panic
def alloc.string.String.Insts.CoreCmpOrd.cmp (_ _ : String) : Result Ordering := fail .panic
def alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from
def alloc.string.String.Insts.CoreBorrowBorrowStr.borrow := alloc.string.String.as_str

class Key (Q : Type) where
  key : Q → Result Str

instance : Key String := ⟨alloc.string.String.Insts.CoreBorrowBorrowStr.borrow⟩
instance : Key Str := ⟨ok⟩

namespace alloc.collections.btree.map.BTreeMap

def get {V A Q : Type} [Key Q] (_ : core.alloc.AllocatorClone A)
    (_ : core.borrow.Borrow String Q) (_ : core.cmp.Ord String) (_ : core.cmp.Ord Q)
    (m : Str → Option V) (q : Q) := do
  let id ← Key.key q
  ok (m id)

def replaceAt {V : Type} (m : Str → Option V) (id : Str) (value : Option V) : Str → Option V :=
  fun k => if k = id then value else m k

def get_mut {V A : Type} (_ : core.alloc.AllocatorClone A)
    (_ : core.borrow.Borrow String Str) (_ : core.cmp.Ord String) (_ : core.cmp.Ord Str)
    (m : Str → Option V) (id : Str) := ok (m id, replaceAt m id)

def remove {V A : Type} (_ : core.alloc.AllocatorClone A)
    (_ : core.borrow.Borrow String Str) (_ : core.cmp.Ord String) (_ : core.cmp.Ord Str)
    (m : Str → Option V) (id : Str) := ok (m id, replaceAt m id none)

def insert {V A : Type} (_ : core.alloc.AllocatorClone A) (_ : core.cmp.Ord String)
    (m : Str → Option V) (s : String) (v : V) := do
  let id ← Key.key s
  ok (m id, replaceAt m id (some v))

end alloc.collections.btree.map.BTreeMap

def CancellationToken.cancel (t : CancellationToken) := ok { t with cancelled := true }
def watch.Receiver.borrow {T : Type} (r : watch.Receiver T) := ok r.at
def watch.Receiver.clone {T : Type} (r : watch.Receiver T) := ok r

def core.option.Option.unwrap {T : Type} (o : Option T) : Result (T × (T → Option T)) :=
  match o with
  | some x => ok (x, some)
  | none => fail .panic

def core.option.Option.expect {T : Type} (o : Option T) (_ : Str) := core.option.Option.unwrap o

def core.mem.take {T : Type} (d : core.default.Default T) (x : T) := do
  let y ← d.default
  ok (x, y)

def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
    {T : Type} (_ : Type) {I : Type}
    (_ : core.iter.traits.collect.IntoIterator (alloc.vec.Vec T) T I)
    (xs ys : alloc.vec.Vec T) : Result (alloc.vec.Vec T) :=
  if h : (xs.val ++ ys.val).length ≤ Std.Usize.max then ok ⟨.from (xs.val ++ ys.val) h⟩
  else fail .panic

def copied : proto.message.Exit → entry.proto.message.Exit
  | .Code n => .Code n
  | .Signal sig => .Signal sig

def Stream.add_marker (s : Stream) (k : MarkerKind) :=
  entry.stream.Stream.add_marker s <| match k with
  | .Resized cols rows => .Resized cols rows
  | .Exited e => .Exited (copied e)

def Session.flush_effects (s : Session) : Result Session :=
  match s.body with
  | .Live v =>
    let cleared : Terminal := ⟨{v.term.effects with notices := ⟨.from [] (by simp)⟩}⟩
    ok { s with flushed := some (v.stream, v.term.effects, v.pty), body := .Live {v with term := cleared} }
  | .Parked _ => fail .panic

def Session.drop_transient_records (s : Session) (reason : proto.message.StatusReason) :=
  match s.body with
  | .Live v => ok (false, { s with dropped := some (v.stream, reason) })
  | .Parked _ => fail .panic

def Session.to_proto (s : Session) (withRecords : Bool) : Result Snapshot :=
  match s.body with
  | .Live v => ok ⟨s.id, s.on_exit, v.stream, s.dropped, s.exit, s.exited_at, withRecords⟩
  | .Parked _ => fail .panic

def announced (snap : Snapshot) := ok (some snap)
def Notify.notify_waiters (_ : Notify) : Result Notify := ok ⟨some true⟩
def Notify.notify_one (_ : Notify) : Result Notify := ok ⟨some false⟩

def core.option.Option.ok_or_else {T E F : Type} :=
  @logcheck.core.option.Option.ok_or_else T E F

def CancellationToken.clone (t : CancellationToken) := ok t

def tempfile.NamedTempFile.disable_cleanup (f : tempfile.NamedTempFile) (b : Bool) :=
  ok {f with disabled := b}

def tempfile.NamedTempFile.into_file (f : tempfile.NamedTempFile) : Result File := ok ⟨f.key, f.disabled⟩

def Trace.emit {T : Type} (xs : Trace T) (event : T) : Result (Trace T) := ok (xs ++ [event])

end lifecycle
