module
public import Plain.Funs
public import Gate.FunsExternal
public import Model.FunsExternal
public import SnapshotTransfer.Types
@[expose] public section
open Aeneas Aeneas.Std Result

def core.slice.Slice.chunks {T : Type} (s : Slice T) (width : Std.Usize) :
    Result (core.slice.iter.Chunks T) :=
  if width.val = 0 then fail .panic else ok ⟨s, width⟩

def core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
    {T : Type} (it : core.slice.iter.Chunks T) :
    Result (Option (Slice T) × core.slice.iter.Chunks T) :=
  if it.rest.val = [] then ok (none, it)
  else
    let chunk := Slice.from (it.rest.val.take it.width.val) (by scalar_tac)
    let tail := Slice.from (it.rest.val.drop it.width.val) (by scalar_tac)
    ok (some chunk, ⟨tail, it.width⟩)

def core.ops.range.Range.contains {I U : Type} (_ : core.cmp.PartialOrd I I)
    (lo : core.cmp.PartialOrd I U) (hi : core.cmp.PartialOrd U I)
    (r : core.ops.range.Range I) (v : U) : Result Bool := do
  let lower ← lo.le r.start v
  if lower then hi.lt v r.end else ok false

def std.time.Instant.Insts.CoreCmpPartialEqInstant.eq (x y : Nat) := ok (x == y)
def std.time.Instant.Insts.CoreCmpPartialOrdInstant.partial_cmp (x y : Nat) :=
  ok (some (compare x y))
def std.time.Instant.Insts.CoreOpsArithAddDurationInstant.add (t d : Nat) := ok (t + d)

def transfer.Task.note_finished (_ : transfer.Task) := ok ()
