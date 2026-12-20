module
public import Gate.FunsExternal
public import Direct.Types
public import Status.FunsExternal
public import Life.FunsExternal
public import Model.Funs
public import Log.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

abbrev direct.alloc.string.String.into_bytes := entry.alloc.string.String.into_bytes

def checkedItems {I T E : Type}
    (iter : core.iter.traits.iterator.Iterator I (core.result.Result T E))
    (cursor : I) (acc : List T) : Result (core.result.Result (List T) E) := do
  let (item, next) ← iter.next cursor
  match item with
  | none => ok (.Ok acc.reverse)
  | some (.Err e) => ok (.Err e)
  | some (.Ok t) => checkedItems iter next (t :: acc)
partial_fixpoint

def direct.core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter
    {T E V I J : Type} (collect : core.iter.traits.collect.FromIterator V T)
    (into : core.iter.traits.collect.IntoIterator I (core.result.Result T E) J)
    (input : I) : Result (core.result.Result V E) := do
  let cursor ← into.into_iter input
  let items ← checkedItems into.iteratorInst cursor []
  match items with
  | .Err e => ok (.Err e)
  | .Ok xs =>
    let iter := entry.alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT T
    let out ← collect.from_iter (core.iter.traits.collect.IntoIterator.Blanket iter) xs
    ok (.Ok out)

def direct.Answers.parse (a : direct.Answers) (s : Str) : Result (Option direct.keyboard.KeyPress) := do
  let x ← gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from s
  ok (a.parseKey x)

def direct.Answers.decode (a : direct.Answers) (s : Str) : Result (core.result.Result (alloc.vec.Vec Std.U8) String) := do
  let x ← gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from s
  ok ((a.decodeData x).elim (.Err "") .Ok)

def direct.Char.Insts.CoreFmtDisplay.fmt (_ : Char) := core.fmt.DebugUnit.fmt ()

def direct.alloc.string.ToString.Blanket.to_string (_ : core.fmt.Display Char) (c : Char) :=
  ok (String.singleton c)

namespace direct

abbrev alloc.str.Str.to_ascii_lowercase := gate.alloc.str.Str.to_ascii_lowercase

abbrev Locked := Engine keyboard.KeyPress
abbrev Encoded := alloc.vec.Vec Std.U8

def EngineKeyPress.mode (t : Locked) (m : Std.U16) : Result (core.result.Result Bool String) :=
  ok ((t.mode m).elim (.Err "") .Ok)

def KeyEncoder.new (t : Locked) : Result (core.result.Result KeyEncoder String) :=
  ok (if t.init then .Ok 0 else .Err "")

def KeyEncoder.encode (i : KeyEncoder) (t : Locked) (k : keyboard.KeyPress) :
    Result (core.result.Result Encoded String × KeyEncoder) :=
  ok ((t.stroke i k).elim (.Err "") .Ok, i + 1)

def encode_paste (t : Locked) (s : Slice Std.U8) (b : Bool) :
    Result (core.result.Result Encoded String) :=
  ok ((t.paste (s.val.map fun x => UInt8.ofBitVec x.bv) b).elim (.Err "") .Ok)

abbrev alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend :=
  @lifecycle.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend

end direct
