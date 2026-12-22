import V2.Welcome
import V2.CliLink
import ClientReply
import Reconnect

open Aeneas Aeneas.Std Result client_step
open V2.Client.Handshake (Decision decision offer reopen)
open client_step.proto.message (Attached Resume Welcome)

namespace Handshake

variable {H : Type} (h : Handler H) (d : core.default.Default H)

@[local simp] private theorem ordinaryLoan (T : Type) : @Loan.mutable T ordinary = false := rfl

attribute [local simp] client_step.core.result.Result.Insts.CoreOpsTry.branch borrow
  Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from
  core.convert.IntoFrom.into client_step.alloc.string.String.Insts.CoreConvertFromShared0Str.from
  Rendezvous.bytesRoundtrip core.result.Result.map_err
  P.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once engine

open V2.Client.CliLink (advertised)

def negotiated (w : Welcome) := advertised w.capabilities.val

private theorem checkId (c : active_size.closure) (x : String) :
    client_step.active_size.closure.Insts.CoreOpsFunctionFnMutTupleShared0StringBool.call_mut c x =
      ok (decide (x = "active-size"),c) := by
  cases c
  simp only [active_size.closure.Insts.CoreOpsFunctionFnMutTupleShared0StringBool.call_mut,
    client_step.alloc.string.String.Insts.CoreCmpPartialEqStr.eq,
    alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,proto.message.ACTIVE_SIZE]
  split
  · simp [RustString.toStr_inj]
  · have small : "active-size".toByteArray.size ≤ Std.U32.max := by rw [Std.U32.max_eq]; decide
    have ne : x ≠ "active-size" := by rintro rfl; contradiction
    simp [ne]

private theorem seekId (xs : List String) (start : Nat) :
    ∃ n, seekSlice (fun c x => ok (if x = "active-size" then some () else none, c)) xs start () =
      ok ((if "active-size" ∈ xs then some () else none),n,()) := by
  induction xs generalizing start with
  | nil => exact ⟨start,rfl⟩
  | cons x xs ih =>
    by_cases same : x = "active-size"
    · exact ⟨start + 1, by simp [seekSlice,same]⟩
    · simpa [seekSlice,same,Ne.symm same] using ih (start+1)

theorem advertisedSize (c : Connection) : active_size c = ok (negotiated c.welcome) := by
  obtain ⟨n,found⟩ := seekId c.welcome.capabilities.val 0
  simp [active_size,core.slice.Slice.iter,alloc.vec.Vec.deref,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,checkId,negotiated,advertised,found]
  split <;> simp_all

def state : State H → V2.Client.Handshake.State
  | .Opening => .opening
  | .Bootstrapping .. => .history
  | .Streaming _ => .live
  | .Ended _ => .ended

def saved (s : Resume) : V2.Opening.Resume :=
  ⟨s.incarnation,⟨s.offset.val,s.marker.val⟩⟩

def send (s : Resume) : entry.proto.message.Resume := ⟨s.incarnation,s.offset,s.marker⟩

def put (s : Attachment H) (w : Welcome) (n : Std.Usize) :=
  {s with incarnation := w.incarnation, continuation := n}

theorem projection (s : Resume) (a : Attachment H) (w : Welcome) (n : Std.Usize) :
    (saved s).incarnation = s.incarnation ∧ (saved s).cursor.offset = s.offset.val ∧
    (saved s).cursor.marker = s.marker.val ∧
    (send s).incarnation = s.incarnation ∧ (send s).offset = s.offset ∧ (send s).marker = s.marker ∧
    (put a w n).incarnation = w.incarnation ∧ (put a w n).continuation = n ∧
    (put a w n).cursor = a.cursor ∧ (put a w n).session = a.session ∧
    (put a w n).state = a.state := by
  simp [saved,send,put]

def live (s : Attachment H) :=
  match s.state with
  | .Streaming _ => some s.cursor
  | _ => none

theorem initial :
    ∃ s, Attachment.new h d = ok s ∧ s.state = .Opening ∧ s.session = none ∧
    s.incarnation = "" ∧ s.continuation = 0#usize ∧ s.cursor = ⟨"",0#u64,0#u64⟩ ∧
    s.resume h d = ok none ∧ s.ended h d = ok false := by
  simp [Attachment.new,alloc.string.String.new,Attachment.resume,Attachment.ended]

theorem offered (s : Attachment H) :
    s.resume h d = ok (live s) ∧ s.ended h d = ok (decide (state s.state = .ended)) ∧
    (live s).map saved = offer (state s.state) (saved s.cursor) := by
  cases m : s.state <;>
    simp [Attachment.resume,Attachment.ended,m,live,state,offer,
      client_step.proto.message.Resume.Insts.CoreCloneClone.clone,
      alloc.string.String.Insts.CoreCloneClone.clone]

theorem welcome (s : Attachment H) (w : Welcome) :
    ∃ n, s.open h d w = ok (live s,put s w n) ∧
      n.val = V2.cap w.limits.continuation.val Std.Usize.max ∧
      (live s).map saved = offer (state s.state) (saved s.cursor) := by
  obtain ⟨n,cap,eq⟩ := capV2 w.limits.continuation
  change client_step.proto.limits.cap w.limits.continuation = ok n at cap
  refine ⟨n,?_,eq,(offered h d s).2.2⟩
  have read := (offered h d (put s w n)).1
  simp [Attachment.open,client_step.alloc.string.String.Insts.CoreCloneClone.clone_from,
    cap,put,live] at read ⊢
  simp [read]

def recorded (s : Attachment H) (a : Attached) : Attachment H :=
  {s with cursor := ⟨s.incarnation,a.offset,a.marker⟩,session := some a.session}

theorem updated (s : Attachment H) (a : Attached) :
    (recorded s a).cursor = ⟨s.incarnation,a.offset,a.marker⟩ ∧
    (recorded s a).session = some a.session ∧ (recorded s a).state = s.state ∧
    (recorded s a).continuation = s.continuation ∧ (recorded s a).incarnation = s.incarnation := by
  simp [recorded]

theorem resume (s : Attachment H) (a : Attached) (f : Factory H)
    (no : a.snapshot_bytes = none) :
    s.attached h d a f = ok (
      if decision (state s.state) none false false = .resume then .Ok ()
      else .Err (.Protocol "resume without a terminal"),recorded s a,f) := by
  cases m : s.state <;>
    simp [Attachment.attached,no,m,recorded,state,decision,alloc.string.String.Insts.CoreCloneClone.clone]

def tried (f : Factory H) (v : H) (n : Std.Usize) (made : Bool) :=
  {f with calls := f.calls ++ [Setup.create v] ++ if made then [Setup.bound n] else []}

theorem failed (s : Attachment H) (a : Attached) (f : Factory H) (len : Std.U64)
    (bytes : a.snapshot_bytes = some len) (v : H) (defaulted : d.default = ok v)
    (failure : f.create v = none) :
    decision (state s.state) (some len.val) false false = .create ∧
    s.attached h d a f = ok (.Err (.Protocol "engine"),recorded s a,tried f v s.continuation false) := by
  simp [Attachment.attached,bytes,defaulted,decision,Factory.with_handler,failure,recorded,tried,
    alloc.string.String.Insts.CoreCloneClone.clone]

theorem snapshot (s : Attachment H) (a : Attached) (f : Factory H) (len : Std.U64)
    (bytes : a.snapshot_bytes = some len) (v : H) (defaulted : d.default = ok v)
    (seed : EngineState H) (created : f.create v = some seed) :
    let out := f.configure seed s.continuation
    let plan := decision (state s.state) (some len.val) true
      (match out.result with | .Ok _ => true | .Err _ => false)
    (plan = match out.result with | .Ok _ => .bootstrap | .Err _ => .configure) ∧
    s.attached h d a f = ok (
      if plan = .bootstrap then .Ok () else .Err (.Protocol "engine"),
      if plan = .bootstrap then {(recorded s a) with state := .Bootstrapping out.after (.new _) 0#usize}
      else recorded s a,tried f v s.continuation true) := by
  cases result : (f.configure seed s.continuation).result <;>
    simp [Attachment.attached,bytes,defaulted,decision,Factory.with_handler,created,recorded,tried,
      Decoder.set_max_continuation_bytes,result,alloc.string.String.Insts.CoreCloneClone.clone]

end Handshake
