module
public import Library
public import Model.Types
public import V2.PagesText
public import V2.Printable
@[expose] public section
open Aeneas Aeneas.Std Result entry
noncomputable section
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt := core.fmt.DebugUnit.fmt
namespace core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds
def start_bound {T : Type} (r : core.ops.range.RangeFrom T) :
    Result (entry.core.ops.range.Bound T) := ok (.Included r.start)
def end_bound {T : Type} (_ : core.ops.range.RangeFrom T) :
    Result (entry.core.ops.range.Bound T) := ok .Unbounded
end core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds
namespace entry.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds
def start_bound {T : Type} (_ : core.ops.range.RangeTo T) : Result (entry.core.ops.range.Bound T) := ok .Unbounded
def end_bound {T : Type} (r : core.ops.range.RangeTo T) : Result (entry.core.ops.range.Bound T) := ok (.Excluded r.end)
end entry.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds
namespace alloc.collections.vec_deque
def VecDequeTGlobal.new (T : Type) : Result (VecDeque T alloc.alloc.Global) := ok ⟨[], 0⟩
namespace VecDeque
variable {T A : Type}
def as_slices (q : VecDeque T A) : Result (Slice T × Slice T) :=
  if h : q.items.length ≤ Std.Usize.max then
    ok (Slice.from (q.items.take q.splitAt) (by simp; omega),
        Slice.from (q.items.drop q.splitAt) (by simp; omega))
  else fail .panic
def front (q : VecDeque T A) := ok q.items.head?
def pop_front (q : VecDeque T A) : Result (Option T × VecDeque T A) :=
  ok (q.items.head?, { q with items := q.items.tail })
def push_back (q : VecDeque T A) (x : T) : Result (VecDeque T A) := ok { q with items := q.items ++ [x] }
def len (q : VecDeque T A) := UScalar.tryMk .Usize q.items.length
def range (_ : entry.core.ops.range.RangeBounds (core.ops.range.RangeFrom Std.Usize) Std.Usize)
    (q : VecDeque T A) (r : core.ops.range.RangeFrom Std.Usize) : Result (iter.Iter T) :=
  if r.start.val ≤ q.items.length then ok (q.items.drop r.start.val) else fail .panic

def partitionSize (test : T → Result Bool) : List T → Result Nat
  | [] => ok 0
  | x :: xs => do
    let yes ← test x
    let n ← partitionSize test xs
    if yes then ok (n + 1) else if n = 0 then ok 0 else fail .panic

def partition_point {P : Type} (f : core.ops.function.FnMut P T Bool)
    (q : VecDeque T A) (p : P) : Result Std.Usize := do
  let n ← partitionSize (fun x => f.call_mut p x >>= fun result => ok result.1) q.items
  UScalar.tryMk .Usize n

def drain (_ : entry.core.ops.range.RangeBounds (core.ops.range.RangeTo Std.Usize) Std.Usize)
    (q : VecDeque T A) (r : core.ops.range.RangeTo Std.Usize) : Result (Unit × VecDeque T A) :=
  if r.end.val ≤ q.items.length then ok ((), { q with items := q.items.drop r.end.val }) else fail .panic
def Insts.CoreIterTraitsCollectExtendSharedAT.extend
    (_ : core.marker.Copy T)
    (_ : core.iter.traits.collect.IntoIterator (Slice T) T (core.slice.iter.Iter T))
    (q : VecDeque T A) (s : Slice T) : Result (VecDeque T A) := ok { q with items := q.items ++ s.val }
end VecDeque
end alloc.collections.vec_deque

def core.iter.traits.iterator.Iterator.peekable.default {I T : Type}
    (_ : core.iter.traits.iterator.Iterator I T) (xs : I) := ok xs
def core.iter.adapters.peekable.Peekable.peek {I T : Type}
    (it : core.iter.traits.iterator.Iterator I T) (xs : I) : Result (Option T × I) := do
  let (x, _) ← it.next xs
  ok (x, xs)
def core.iter.adapters.peekable.Peekable.next_if {I F T : Type}
    (it : core.iter.traits.iterator.Iterator I T) (p : core.ops.function.FnOnce F T Bool)
    (xs : I) (f : F) : Result (Option T × I) := do
  let (head, rest) ← it.next xs
  match head with
  | none => ok (none, xs)
  | some x =>
    let take ← p.call_once f x
    if take then ok (some x, rest) else ok (none, xs)
def core.option.Option.map_or {T U F : Type} (g : core.ops.function.FnOnce F T U)
    (x : Option T) (u : U) (f : F) : Result U :=
  match x with
  | some t => g.call_once f t
  | none => ok u

def core.option.OptionShared0T.copied {T : Type} (_ : core.marker.Copy T) (x : Option T) := ok x
def alloc.collections.vec_deque.VecDeque.get {T A : Type}
    (q : alloc.collections.vec_deque.VecDeque T A) (i : Std.Usize) := ok q.items[i.val]?
def alloc.slice.Slice.concat {T Item Out : Type}
    (impl : alloc.slice.Concat (Slice T) Item Out) := impl.concat

def core.slice.Slice.partition_point {T P : Type} (f : core.ops.function.FnMut P T Bool)
    (q : Slice T) (p : P) : Result Std.Usize := do
  let n ← alloc.collections.vec_deque.VecDeque.partitionSize
    (fun x => f.call_mut p x >>= fun result => ok result.1) q.val
  UScalar.tryMk .Usize n

def core.slice.Slice.first_chunk {T : Type} (n : Std.Usize) (s : Slice T) :
    Result (Option (Std.Array T n)) :=
  if h : n.val ≤ s.val.length then
    ok (some (Std.Array.from (s.val.take n.val) (List.length_take_of_le h)))
  else ok none

def foldSlice {T B F : Type} (f : core.ops.function.FnMut F (B × T) B) :
    List T → B → F → Result B
  | [], b, _ => ok b
  | x :: xs, b, c => do
    let (b', c') ← f.call_mut c (b, x)
    foldSlice f xs b' c'

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
    {T B F : Type} (f : core.ops.function.FnMut F (B × T) B)
    (it : core.slice.iter.Iter T) (init : B) (c : F) : Result B :=
  foldSlice f (it.slice.val.drop it.i) init c

def alloc.vec.Vec.reserve {T : Type} (_ : Type) (v : alloc.vec.Vec T) (n : Std.Usize) :
    Result (alloc.vec.Vec T) :=
  if v.val.length + n.val ≤ Std.Usize.max then ok v else fail .panic

def entry.alloc.vec.Vec.drain {T : Type} (A : Type) {R : Type}
    (bounds : core.ops.range.RangeBounds R Std.Usize) (v : alloc.vec.Vec T) (r : R) :
    Result (alloc.vec.drain.Drain T A × alloc.vec.Vec T) := do
  let first ← bounds.start_bound r
  let last ← bounds.end_bound r
  match first, last with
  | .Unbounded, .Excluded n =>
    if n.val ≤ v.val.length then ok (v.val.take n.val, ⟨Slice.from (v.val.drop n.val) (by scalar_tac)⟩)
    else fail .panic
  | _, _ => fail .panic

def alloc.vec.Vec.retain {T : Type} (_ : Type) {P : Type} (f : core.ops.function.FnMut P T Bool)
    (v : alloc.vec.Vec T) (p : P) : Result (alloc.vec.Vec T) := do
  let xs ← v.val.filterM (fun x => f.call_mut p x >>= fun result => ok result.1)
  if h : xs.length ≤ Std.Usize.max then ok (.from xs h) else fail .panic

def MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter {T : Type}
    (_ : Type) (v : alloc.vec.Vec T) :
    Result (core.slice.iter.IterMut T × (core.slice.iter.IterMut T → alloc.vec.Vec T)) :=
  ok (⟨v.slice, 0⟩, fun it => ⟨it.slice⟩)

def entry.alloc.vec.Vec.insert {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (x : T) : Result (alloc.vec.Vec T) :=
  if i.val ≤ v.length then
    if h : v.length < Std.Usize.max then
      ok (.from (v.val.insertIdx i x) (List.length_insertIdx_le_succ.trans (Nat.succ_le_of_lt h)))
    else fail .maximumSizeExceeded
  else fail .arrayOutOfBounds

def alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default
    (T : Type) := alloc.collections.vec_deque.VecDequeTGlobal.new T

def alloc.fmt.format (_ : core.fmt.Arguments) := ok ""

def alloc.string.String.Insts.CoreConvertFromShared0Str.from (_ : Str) := ok ""

def entry.journal.ahead (after latest : Std.U64) :=
  ok ("after " ++ toString after.val ++ " is above the latest event, " ++ toString latest.val)

def core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt := core.fmt.DebugUnit.fmt

def core.str.converts.from_utf8 (s : Slice Std.U8) : Result (core.result.Result Str core.str.error.Utf8Error) :=
  if s.val.all (fun x => x.val < 128) then ok (.Ok s) else fail .panic

def alloc.string.String.push_str (s : String) (t : Str) : Result String :=
  let bs := (show Slice Std.U8 from t).val
  if bs.all (fun x => x.val < 128) then
    ok (s ++ String.ofList (bs.map fun x => Char.ofNat x.val))
  else fail .panic

open core.slice.iter core.ops.function core.iter.traits.iterator

def seekSlice {T B F : Type} (step : F → T → Result (Option B × F)) :
    List T → Nat → F → Result (Option B × Nat × F)
  | [], n, f => ok (none, n, f)
  | x :: xs, n, f => do
    let (out, f') ← step f x
    match out with
    | some b => ok (some b, n + 1, f')
    | none => seekSlice step xs (n + 1) f'

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
    {T F : Type} (p : FnMut F T Bool) (it : Iter T) (f : F) :
    Result (Bool × Iter T) := do
  let (out, n, _) ← seekSlice (fun c x => do
    let (yes, c') ← p.call_mut c x
    ok (if yes then some () else none, c')) (it.slice.val.drop it.i) it.i f
  ok (out.isSome, {it with i := n})

namespace entry.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator
def next {T B F : Type} (_ : Iterator (Iter T) T) (p : FnMut F T (Option B))
    (it : FilterMap (Iter T) F) : Result (Option B × FilterMap (Iter T) F) := do
  let (b, n, f) ← seekSlice p.call_mut (it.iter.slice.val.drop it.iter.i) it.iter.i it.f
  ok (b, ⟨{it.iter with i := n}, f⟩)

def fold {T B F A G : Type} (_ : Iterator (Iter T) T) (p : FnMut F T (Option B))
    (g : FnMut G (A × B) A) (it : FilterMap (Iter T) F) (init : A) (c : G) :
    Result A := do
  let (acc, _, _) ← (it.iter.slice.val.drop it.iter.i).foldlM (fun (acc, f, c) x => do
    let (out, f') ← p.call_mut f x
    match out with
    | none => ok (acc, f', c)
    | some b =>
      let (acc', c') ← g.call_mut c (acc, b)
      ok (acc', f', c')) (init, it.f, c)
  ok acc
end entry.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator

def Wait.first (hay needle : List Std.U8) : Option Nat :=
  (List.range (hay.length + 1)).find? (fun i => needle.isPrefixOf (hay.drop i))

def regexFindAt (pattern : regex.regex.bytes.Regex) (input : Slice Std.U8) (start : Std.Usize) :=
  if start.val ≤ input.val.length then ok (pattern (input.val.map fun b => b.val.toUInt8) start.val)
  else fail .panic

notation "regex.regex.bytes.Regex.find_at" => regexFindAt

set_option linter.dupNamespace false in
def regex.regex.bytes.Match.start (p : regex.regex.bytes.Match) := ok p.1
set_option linter.dupNamespace false in
def regex.regex.bytes.Match.end (p : regex.regex.bytes.Match) := ok p.2

def memchr_1.memmem.find (hay needle : Slice Std.U8) : Result (Option Std.Usize) := do
  match Wait.first hay.val needle.val with
  | none => ok none
  | some i => UScalar.tryMk .Usize i >>= fun n => ok (some n)
notation "size.Attachment" => _root_.entry.size.Attachment

def alloc.collections.vec_deque.VecDeque.iter {T A : Type}
    (q : alloc.collections.vec_deque.VecDeque T A) := ok q.items

namespace entry.journal.Writer
def record (w : Writer) (c : Call) : Writer :=
  {w with trace := {w.trace with items := w.trace.items ++ [c]}}

def reply (w : Writer) (id : Std.I64) (r : proto.message.Subscribed) :=
  ok (record w (.Reply id r))

def reject (w : Writer) (id : Std.I64) (e : proto.message.ErrorCode × String) :=
  ok (record w (.Reject id e.1 e.2))

def send (w : Writer) (frame : alloc.vec.Vec Std.U8) : Result (Bool × Writer) :=
  ok (!w.remaining.items.isEmpty,
    {record w (.Send frame) with remaining := {w.remaining with items := w.remaining.items.tail}})

def Insts.CoreCloneClone.clone (w : Writer) := ok w
end entry.journal.Writer

def core.slice.Slice.last {T : Type} (s : Slice T) := ok s.val.getLast?

def Shared0T.Insts.CoreFmtDisplay.fmt {T : Type} (d : core.fmt.Display T) := d.fmt
def alloc.string.String.Insts.CoreFmtDisplay.fmt (_ : String) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)


def alloc.string.String.len (s : String) := UScalar.tryMk .Usize s.utf8ByteSize

def decodeStr (s : Slice Std.U8) :=
  String.fromUTF8Lossy ⟨(s.val.map fun b => UInt8.ofNat b.val).toArray⟩

theorem decodeStr_toStr (text : String) (size : text.toByteArray.size ≤ Std.U32.max) :
    decodeStr (toStr text size) = text := by
  simp only [decodeStr, toStr, RustString.bytes, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse,
    List.map_map, Function.comp_def]
  change String.fromUTF8Lossy ⟨(text.toByteArray.data.toList.map (fun b : UInt8 => UInt8.ofNat b.toNat)).toArray⟩ = text
  simp
  exact String.fromUTF8Lossy_eq_of_isValidUTF8 text.isValidUTF8
def entry.journal.literal (s : Str) := ok (decodeStr s)

def core.str.Str.floor_char_boundary (s : Str) (max : Std.Usize) :=
  UScalar.tryMk .Usize (V2.truncate (decodeStr s) max.val).utf8ByteSize

def alloc.string.String.truncate (s : String) (n : Std.Usize) : Result String :=
  let cut := V2.truncate s n.val
  if cut.utf8ByteSize = min s.utf8ByteSize n.val then ok cut else fail .panic

def alloc.vec.Vec.clear {T : Type} (_ : Type) (_ : alloc.vec.Vec T) := ok (alloc.vec.Vec.new T)

def entry.pages.GuardSession.Insts.CoreCloneClone.clone (s : entry.pages.Guard entry.pages.Session) := ok s

def entry.pages.serde_json.to_writer (encode : pages.Codec proto.message.Session)
    (buf : alloc.vec.Vec Std.U8) (s : proto.message.Session) :
    Result (Option Unit × alloc.vec.Vec Std.U8) :=
  let bytes := buf.val ++ encode s
  if h : bytes.length ≤ Std.Usize.max then ok (some (), .from bytes h) else fail .panic

namespace entry.pages

def Index.find_row (idx : Index) (id : String) :=
  ok ((idx.val.find? (fun row => row.1 == id)).map Prod.snd)

def Index.range (idx : Index) (bounds : entry.core.ops.range.Bound String × entry.core.ops.range.Bound String) :
    Result Range :=
  match bounds.2 with
  | .Unbounded =>
    let xs := idx.val.filter fun row => match bounds.1 with
      | .Unbounded => true
      | .Excluded key => decide (key < row.1)
      | .Included key => decide (key ≤ row.1)
    ok (.from xs ((List.length_filter_le ..).trans idx.slice.property))
  | _ => fail .panic

def collect {X Y F : Type} (p : FnMut F X (Option Y)) :
    List X → F → Result (List Y)
  | [], _ => ok []
  | x :: xs, f => do
    let (o, f') ← p.call_mut f x
    let ys ← collect p xs f'
    ok (o.toList ++ ys)

def Range.filter_map {F : Type} (p : FnMut F (String × runner.Entry) (Option (Guard Session)))
    (r : Range) (f : F) : Result (alloc.vec.Vec (Guard Session)) := do
  let ys ← collect p r.val f
  if h : ys.length ≤ Std.Usize.max then ok (.from ys h) else fail .panic

end entry.pages

def alloc.sync.Arc.new {T : Type} (value : T) : Result (alloc.sync.Arc T) := ok value
def Str.Insts.CoreFmtDebug.fmt (_ : Str) := core.fmt.DebugUnit.fmt ()
def Str.Insts.CoreFmtDisplay.fmt (_ : Str) := core.fmt.DebugUnit.fmt ()
def core.option.Option.Insts.CoreFmtDebug.fmt {T : Type} (_ : core.fmt.Debug T) (_ : Option T) :=
  core.fmt.DebugUnit.fmt ()
def entry.opening.printable (s : Str) := ok (V2.AttachmentEnd.printable (decodeStr s))
