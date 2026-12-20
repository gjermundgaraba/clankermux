module
public import Gate.FunsExternal
public import Marker.Funs
public import Life.Funs
public import Launch.Types
@[expose] public section
open Aeneas Aeneas.Std Result launch
noncomputable section
namespace launch

def Shared0T.Insts.CoreFmtDisplay.fmt {T : Type} (d : core.fmt.Display T) := d.fmt
def Str.Insts.CoreFmtDisplay.fmt (_ : Str) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
def Slice.Insts.CoreFmtDebug.fmt {T : Type} (_ : core.fmt.Debug T) (_ : Slice T)
    (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
def alloc.string.String.Insts.CoreFmtDebug.fmt (_ : String) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
def core.io.error.Error.Insts.CoreConvertFromErrorKind.from (_ : core.io.error.ErrorKind) := ok ()
def core.io.error.Error.Insts.CoreFmtDisplay.fmt (_ : core.io.error.Error) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
def alloc.fmt.format (_ : core.fmt.Arguments) := ok ""
def alloc.string.ToString.Blanket.to_string {T : Type} (_ : core.fmt.Display T) (_ : T) := ok ""
def core.hint.must_use {T : Type} (x : T) := ok x

def core.option.Option.as_deref {T U : Type} (d : core.ops.deref.Deref T U) :
    Option T → Result (Option U)
  | none => ok none
  | some v => do let x ← d.deref v; ok (some x)

def core.option.Option.unwrap_or_else {T F : Type} (c : core.ops.function.FnOnce F Unit T)
    (o : Option T) (f : F) := match o with
  | some v => ok v
  | none => c.call_once f ()

def core.option.Option.map_or_else {T U D F : Type}
    (cd : core.ops.function.FnOnce D Unit U) (cf : core.ops.function.FnOnce F T U)
    (o : Option T) (d : D) (f : F) := match o with
  | some v => cf.call_once f v
  | none => cd.call_once d ()

def core.result.Result.unwrap_or_else {T E F : Type} (c : core.ops.function.FnOnce F E T)
    (o : core.result.Result T E) (f : F) := match o with
  | .Ok v => Aeneas.Std.Result.ok v
  | .Err e => c.call_once f e

def Str.Insts.CoreConvertAsRefOsStr.as_ref (s : Str) := gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from s
def std.path.PathBuf.Insts.CoreConvertFromShared0T.from {T : Type}
    (c : core.convert.AsRef T std.ffi.os_str.OsStr) := c.as_ref
def std.path.PathBuf.Insts.CoreConvertFromString.from (s : String) := ok s
def P.Insts.CoreOpsFunctionFnOnceTupleStringPathBuf.call_once
    (f : String → Result std.path.PathBuf) := f

namespace alloc.collections.btree.map

def BTreeMapKVGlobal.Insts.CoreDefaultDefault.default (K V : Type) := ok ([] : List (K × V))

def BTreeMap.insert {A : Type} (_ : core.alloc.AllocatorClone A) (_ : core.cmp.Ord String)
    (m : BTreeMap String String A) (k v : String) :=
  ok (m.lookup k, (k,v) :: m.filter (fun p => p.1 != k))

def BTreeMap.entry {A : Type} (_ : core.alloc.AllocatorClone A) (_ : core.cmp.Ord String)
    (m : BTreeMap String String A) (k : String) :
    Result (launch.alloc.collections.btree.map.entry.Entry String String A × (launch.alloc.collections.btree.map.entry.Entry String String A → BTreeMap String String A)) :=
  let e := match m.lookup k with
    | none => launch.alloc.collections.btree.map.entry.Entry.Vacant ()
    | some v => launch.alloc.collections.btree.map.entry.Entry.Occupied v
  ok (e, fun
    | .Vacant _ => m
    | .Occupied v => (k,v) :: m.filter (fun p => p.1 != k))

def entry.Entry.or_insert_with {A F : Type} (_ : core.cmp.Ord String)
    (_ : core.alloc.AllocatorClone A) (c : core.ops.function.FnOnce F Unit String)
    (e : launch.alloc.collections.btree.map.entry.Entry String String A) (f : F) :
    Result (String × (String → launch.alloc.collections.btree.map.entry.Entry String String A)) := do
  let v ← match e with
    | .Vacant _ => c.call_once f ()
    | .Occupied v => ok v
  ok (v, launch.alloc.collections.btree.map.entry.Entry.Occupied)

end alloc.collections.btree.map

def alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp (a b : String) := ok (some (compare a b))
def alloc.string.String.Insts.CoreCmpOrd.cmp (a b : String) := ok (compare a b)
def alloc.string.String.Insts.CoreConvertFromShared0Str.from (s : Str) := gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from s
def alloc.string.String.is_empty (s : String) := ok s.isEmpty

def checkedSize (n : Nat) : Result Std.Usize :=
  if h : n ≤ Std.Usize.max then ok (UScalar.ofNatCore n (by scalar_tac)) else fail .integerOverflow


def utf8 (s : String) := s.toByteArray.toList.map (fun b => (⟨b.toNat, by cases b; simp only [UInt8.toNat_ofBitVec, UScalarTy.U8_numBits_eq, Nat.reducePow]; omega⟩ : Std.U8))

def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (s : String) : Result Str :=
  if h : (utf8 s).length ≤ Std.Usize.max then ok (.from (utf8 s) h) else fail .integerOverflow

def contains (s : Str) (c : Char) : Result Bool :=
  if c.toNat < 128 then ok (s.val.any (fun b => b.val == c.toNat)) else fail .panic

def lookup (env : List (String × String)) (key : String) := ok (env.lookup key)

def byteSum (f : String → Result Std.Usize) : List String → Result Nat
  | [] => ok 0
  | x :: xs => do let i ← f x; let n ← byteSum f xs; ok (i.val + n)

def bytes {F : Type} (c : core.ops.function.Fn F String Std.Usize) (args : Slice String) (f : F) :
    Result Std.Usize := do let n ← byteSum (c.call f) args.val; checkedSize n

def anyWord (p : Str → Result Bool) (cwd : Str) : List String → Result Bool
  | [] => p cwd
  | x :: xs => do
    let s ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref x
    let b ← p s
    if b then ok true
    else anyWord p cwd xs

def strings {F : Type} (c : core.ops.function.Fn F Str Bool) (args : Slice String)
    (cwd : Str) (f : F) := anyWord (c.call f) cwd args.val

def pairs {F : Type} (c : core.ops.function.Fn F (String × String) Bool)
    (m : Option (List (String × String))) (f : F) := (m.getD []).anyM (c.call f)

def retainEntries {F : Type} (p : F → String × String → Result (Bool × F)) :
    List (String × String) → F → Result (List (String × String))
  | [], _ => ok []
  | x :: xs, f => do
    let (keep, f') ← p f x
    let rest ← retainEntries p xs f'
    ok (if keep then x :: rest else rest)

def retain {F : Type} (c : core.ops.function.FnMut F (String × String) Bool) :=
  retainEntries c.call_mut
def alloc.string.String.Insts.CoreConvertAsRefStr.as_ref :=
  alloc.string.String.Insts.CoreOpsDerefDerefStr.deref

def pipe (argv : Slice String) (cwd : Str) (env : List (String × String)) :=
  ok ((⟨argv⟩, ⟨cwd⟩, env) : alloc.vec.Vec String × alloc.vec.Vec Std.U8 × List (String × String))

def std.io.pipe.PipeWriter.try_clone (x : std.io.pipe.PipeWriter) :
    Result (core.result.Result std.io.pipe.PipeWriter core.io.error.Error) := ok (.Ok x)

def std.os.fd.owned.OwnedFd.try_clone (x : std.os.fd.owned.OwnedFd) :
    Result (core.result.Result std.os.fd.owned.OwnedFd core.io.error.Error) := ok (.Ok x)

def std.process.Stdio.null := ok std.process.Stdio.nullDevice
def std.process.Stdio.Insts.CoreConvertFromOwnedFd.from (x : Nat) := ok (std.process.Stdio.slave x)
def std.process.Stdio.Insts.CoreConvertFromPipeWriter.from (x : Nat) := ok (std.process.Stdio.writer x)

namespace descriptors.Command

def stdin (c : descriptors.Command) (x : std.process.Stdio) :=
  ok ({ c with input := some x }, @id descriptors.Command)

def stdout {T : Type} (toFd : core.convert.Into T std.process.Stdio)
    (c : descriptors.Command) (x : T) : Result (descriptors.Command × (descriptors.Command → descriptors.Command)) := do
  let fd ← toFd.into x
  ok ({ c with out := some fd }, id)

def stderr {T : Type} (toFd : core.convert.Into T std.process.Stdio)
    (c : descriptors.Command) (x : T) : Result (descriptors.Command × (descriptors.Command → descriptors.Command)) := do
  let fd ← toFd.into x
  ok ({ c with err := some fd }, id)

def kill_on_drop (c : descriptors.Command) (b : Bool) :=
  ok ({ c with kill := b }, @id descriptors.Command)

end descriptors.Command

def core.slice.Slice.split_first {T : Type} (xs : Slice T) : Result (Option (T × Slice T)) :=
  match h : xs.val with
  | [] => ok none
  | x :: rest =>
    ok (some (x, .from rest (by
      have bound := xs.property
      rw [h, List.length_cons] at bound
      omega)))

def tempfile.NamedTempFile.path (f : tempfile.NamedTempFile) := ok f.1

def keep_log (f : tempfile.NamedTempFile) : Result File := lifecycle.keep_log f.2

def log.create (d : log.Directory) (key : Str) :
    Result (core.result.Result tempfile.NamedTempFile core.io.error.Error) := do
  let result ← marker.create d.1 key
  match result with
  | .Ok _ => ok (.Ok ⟨d.2.1, d.2.2, false⟩)
  | .Err _ => ok (.Err ())

end launch
