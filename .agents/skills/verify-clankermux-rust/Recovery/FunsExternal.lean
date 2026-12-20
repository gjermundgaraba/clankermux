module
public import Recovery.Types
@[expose] public section
open Aeneas Aeneas.Std Result startup V2.Recovery
noncomputable section
namespace startup

def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type} {N : Std.Usize}
    (a : Std.Array T N) : Result (core.array.iter.IntoIter T N) := ok a.val

def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type} {N : Std.Usize}
    (xs : core.array.iter.IntoIter T N) : Result (Option T × core.array.iter.IntoIter T N) :=
  ok (xs.head?, xs.tail)

def Shared0T.Insts.CoreConvertAsRef.as_ref {T U : Type} (a : core.convert.AsRef T U) := a.as_ref
def std.path.Path.Insts.CoreConvertAsRefPath.as_ref (p : std.path.Path) := ok p
def std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref (p : std.path.PathBuf) := ok p
def std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref (p : std.path.PathBuf) := ok p
def std.path.PathBuf.Insts.CoreCloneClone.clone (p : std.path.PathBuf) := ok p
def Str.Insts.CoreConvertAsRefPath.as_ref (s : Str) := ok (std.path.Path.part s)

def std.path.Path.join {P : Type} (a : core.convert.AsRef P std.path.Path)
    (p : std.path.Path) (s : P) : Result std.path.PathBuf := do
  let r ← a.as_ref s
  match p, r with
  | .child d n, .part x => ok (.leaf d n x)
  | _, _ => fail .panic

def std.path.Path.file_name (p : std.path.Path) : Result (Option std.ffi.os_str.OsStr) :=
  match p with
  | .session d => ok (some (.inr d.session))
  | .child _ n => ok (some (.inl n))
  | _ => fail .panic

def core.io.error.Error.kind (s : core.io.error.Error) : Result core.io.error.ErrorKind :=
  ok (match s with
      | .missing => .NotFound
      | .notDirectory => .NotADirectory
      | _ => .Other)

def std.fs.Metadata.is_file (f : std.fs.Metadata) := ok f

def statResult : Stat → core.result.Result std.fs.Metadata core.io.error.Error
  | .regular => .Ok true
  | .other => .Ok false
  | e => .Err e

def std.fs.metadata {P : Type} (a : core.convert.AsRef P std.path.Path) (p : P) :
    Result (core.result.Result std.fs.Metadata core.io.error.Error) := do
  let r ← a.as_ref p
  match r with
  | .leaf d n s =>
    if s = toStr V2.Persist.metadataName then ok (statResult (d.files n).metadata)
    else if s = toStr V2.Persist.snapshotName then ok (statResult (d.files n).snapshot)
    else fail .panic
  | _ => fail .panic

def std.fs.read_dir {P : Type} (a : core.convert.AsRef P std.path.Path) (p : P) :
    Result (core.result.Result std.fs.ReadDir core.io.error.Error) := do
  let r ← a.as_ref p
  match r with
  | .root none => ok (.Err .failed)
  | .root (some ds) => ok (.Ok (ds.map (Option.map std.path.Path.session)))
  | .session d => match d.listing with
    | none => ok (.Err .failed)
    | some xs => ok (.Ok (xs.map (Option.map (std.path.Path.child d))))
  | _ => fail .panic

def std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next
    (r : std.fs.ReadDir) :
    Result (Option (core.result.Result std.fs.DirEntry core.io.error.Error) × std.fs.ReadDir) :=
  match r with
  | [] => ok (none, r)
  | none :: xs => ok (some (.Err .failed), xs)
  | some n :: xs => ok (some (.Ok n), xs)

def std.fs.DirEntry.path (e : std.fs.DirEntry) := ok e
def std.fs.DirEntry.file_name (e : std.fs.DirEntry) : Result FileName :=
  match e with
  | .child _ n => ok n
  | _ => fail .panic

def std.ffi.os_str.OsString.Insts.CoreOpsDerefDerefOsStr.deref (n : FileName) :
    Result std.ffi.os_str.OsStr := ok (.inl n)

def core.option.Option.Insts.CoreCmpOrd.cmp {T : Type} (ord : core.cmp.Ord T) :
    Option T → Option T → Result Ordering
  | none, none => ok .eq
  | some _, none => ok .gt
  | none, some _ => ok .lt
  | some x, some y => ord.cmp x y

def core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp {T : Type}
    (_ : core.cmp.PartialOrd T T) (_ _ : Option T) : Result (Option Ordering) := fail .panic

def Pair.Insts.CoreCmpOrd.cmp {U T : Type} (a : core.cmp.Ord U) (b : core.cmp.Ord T)
    (x y : U × T) : Result Ordering := do
  let r ← a.cmp x.1 y.1
  match r with
  | .eq => b.cmp x.2 y.2
  | c => ok c

def Pair.Insts.CoreCmpPartialOrdPair.partial_cmp {U T : Type}
    (_ : core.cmp.PartialOrd U U) (_ : core.cmp.PartialOrd T T)
    (_ _ : U × T) : Result (Option Ordering) := fail .panic

def Pair.Insts.CoreCmpPartialEqPair.eq {U T : Type}
    (_ : core.cmp.PartialEq U U) (_ : core.cmp.PartialEq T T)
    (_ _ : U × T) : Result Bool := fail .panic

def Pair.Insts.CoreCmpPartialEqPair.ne {U T : Type}
    (_ : core.cmp.PartialEq U U) (_ : core.cmp.PartialEq T T)
    (_ _ : U × T) : Result Bool := fail .panic

def std.path.PathBuf.Insts.CoreCmpPartialEqPathBuf.eq
    (x y : std.path.PathBuf) : Result Bool :=
  match x, y with
  | .child _ a, .child _ b => ok (a == b)
  | _, _ => fail .panic

def std.path.PathBuf.Insts.CoreCmpOrd.cmp
    (x y : std.path.PathBuf) : Result Ordering :=
  match x, y with
  | .child _ a, .child _ b => ok (compare a b)
  | _, _ => fail .panic

def std.path.PathBuf.Insts.CoreCmpPartialOrdPathBuf.partial_cmp
    (_ _ : std.path.PathBuf) : Result (Option Ordering) := fail .panic

open Classical in
def lessOrEqual {T : Type} (ord : core.cmp.Ord T) (a b : T) :=
  decide (ord.cmp a b = ok .lt ∨ ord.cmp a b = ok .eq)

def core.slice.Slice.sort_unstable {T : Type} (ord : core.cmp.Ord T)
    (s : Slice T) : Result (Slice T) :=
  ok (.from (s.val.mergeSort (lessOrEqual ord)) (by simp))

def raw (s : Str) := (Slice.val s).map (fun x => UInt8.ofBitVec x.bv)

def borrow (bs : List UInt8) : Result Str :=
  if h : bs.length ≤ Std.Usize.max then
    ok (Slice.from (bs.map fun x => (⟨x.toBitVec⟩ : Std.U8)) (by simpa using h))
  else fail .maximumSizeExceeded

def alloc.string.String.as_str (s : String) := borrow s.toByteArray.data.toList
def alloc.string.String.Insts.CoreBorrowBorrowStr.borrow := alloc.string.String.as_str
def Str.Insts.AllocBorrowToOwnedString.to_owned (_ : Str) : Result String := fail .panic

def alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref {B O : Type}
    (inst : alloc.borrow.ToOwned B O) : alloc.borrow.Cow B O → Result B
  | .Borrowed b => ok b
  | .Owned x => inst.coreborrowBorrowInst.borrow x

def std.ffi.os_str.OsStr.to_string_lossy (x : std.ffi.os_str.OsStr) :
    Result (alloc.borrow.Cow Str String) := do
  match x with
  | .inl bytes => do let v ← borrow bytes; ok (.Borrowed v)
  | _ => fail .panic

def std.ffi.os_str.OsStr.to_str (x : std.ffi.os_str.OsStr) : Result (Option Str) := do
  match x with
  | .inr none => ok none
  | .inr (some s) => do let v ← alloc.string.String.as_str s; ok (some v)
  | _ => fail .panic

def utf8 : Option std.ffi.os_str.OsStr → Result (Option Str)
  | none => ok none
  | some x => std.ffi.os_str.OsStr.to_str x

def U64.Insts.CoreStrTraitsFromStrParseIntError.from_str (s : Str) :
    Result (core.result.Result Std.U64 core.num.error.ParseIntError) :=
  match h : generation (raw s) with
  | some v => ok (.Ok (UScalar.ofNatCore v (generationBound _ v h)))
  | none => ok (.Err ())


def Str.Insts.CoreCmpPartialEqStr.eq (x y : Str) := ok (decide (raw x = raw y))

def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne (s : String) (t : Str) :=
  ok (decide (s.toByteArray.data.toList ≠ raw t))

def invalid : Result core.io.error.Error := ok .failed

def parkFile (h : Header) : ParkFile :=
  ⟨⟨BitVec.ofNat 32 h.version⟩, h.engine, ⟨h.session⟩⟩

def read_session_json (p : std.path.Path) : Result (core.result.Result ParkFile core.io.error.Error) :=
  match p with
  | .leaf d n s =>
    if s = toStr V2.Persist.metadataName then
      match (d.files n).header with
      | some h => ok (.Ok (parkFile h))
      | none => ok (.Err .failed)
    else fail .panic
  | _ => fail .panic

def core.result.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type _}
    (i : core.result.IntoIter T) := ok (i, (none : Option T))

def core.result.Result.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T E : Type _}
    (r : core.result.Result T E) := core.result.Result.ok r

def core.iter.traits.iterator.Iterator.flatten.default {I X Y U : Type}
    (_ : core.iter.traits.iterator.Iterator I X) (_ : core.iter.traits.collect.IntoIterator X Y U)
    (i : I) : Result (core.iter.adapters.flatten.Flatten I X Y U) := ok ⟨i⟩

def core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator.next
    {I X Y U : Type _} (outer : core.iter.traits.iterator.Iterator I X)
    (inner : core.iter.traits.collect.IntoIterator X Y U)
    (step : core.iter.traits.iterator.Iterator U Y)
    (f : core.iter.adapters.flatten.Flatten I X Y U) :
    Result (Option Y × core.iter.adapters.flatten.Flatten I X Y U) :=
  loop (fun i => do
    let (item, after) ← outer.next i
    match item with
    | none => ok (.done (none, ⟨after⟩))
    | some x =>
      let iter ← inner.into_iter x
      let (value, _) ← step.next iter
      match value with
      | none => ok (.cont after)
      | some y => ok (.done (some y, ⟨after⟩))) f.source
