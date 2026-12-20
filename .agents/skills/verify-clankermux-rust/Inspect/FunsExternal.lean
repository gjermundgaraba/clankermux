module
public import Inspect.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace inspect

def core.mem.drop {T : Type} (_ : T) := ok ()
def core.str.Str.len (s : Str) := UScalar.tryMk .Usize s.val.length
def core.io.error.Error.Insts.CoreFmtDisplay.fmt (_ : String) (f : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) := ok (.Ok (), f)
def alloc.string.String.Insts.CoreFmtDisplay.fmt := core.io.error.Error.Insts.CoreFmtDisplay.fmt

def std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref (p : std.path.PathBuf) := ok p
def std.path.PathBuf.Insts.CoreCloneClone.clone (p : std.path.PathBuf) := ok p
def std.fs.File.open {P : Type} (asPath : core.convert.AsRef P std.path.Path) (p : P) := asPath.as_ref p
def std.fs.File.metadata (file : std.fs.File) := ok file.stat
def std.fs.Metadata.len (m : std.fs.Metadata) := ok m.length
namespace std.fs.Metadata.Insts.StdOsUnixFsMetadataExt
def dev (m : std.fs.Metadata) := ok m.dev
def ino (m : std.fs.Metadata) := ok m.ino
def ctime (m : std.fs.Metadata) := ok m.seconds
def ctime_nsec (m : std.fs.Metadata) := ok m.nanos
end std.fs.Metadata.Insts.StdOsUnixFsMetadataExt

def Registry.get (r : Registry) (id : Str) : Result (core.result.Result Session (proto.message.ErrorCode × String)) := do
  let observed ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref r.id
  if observed ≠ id then fail .panic
  else ok (match r.observed with
    | none => .Err (.NoSuchSession, "")
    | some s => .Ok s)

def Recent.get {K V : Type} (d : core.cmp.Eq K) (r : Recent K V) (k : K) (rev : Std.U64) := do
  let (v, _) ← recent.get d r.fetched k rev
  ok v
def Recent.insert {K V : Type} (d : core.cmp.Eq K) (r : Recent K V)
    (k : K) (rev : Std.U64) (v : V) (n : Std.Usize) := do
  let (value, next) ← recent.insert d r.saved k rev v n
  ok (r.watch k rev value n next)

def Screen.term (s : Screen) : Term := ⟨s.token, s.cols, s.rows, ⟨s.x, s.y⟩⟩
def decodeTerm : core.result.Result Screen String → core.result.Result Term String
  | .Ok s => .Ok s.term
  | .Err e => .Err e
def snapshot.decode_screen (f : std.fs.File) := ok (decodeTerm f.screen)
def snapshot.decode (f : std.fs.File) := ok (decodeTerm f.full)
def internal {T : Type} (_ : core.fmt.Display T) (_ : T) := ok (proto.message.ErrorCode.Internal, "")

abbrev writeback (F A B : Type) := core.ops.function.FnOnce F A (B × F)

scoped macro:max "core.ops.function.FnOnce" f:term:max : term =>
  match f with
  | `(($fn:ident $_:ident $_:ident $_:ident $_:ident)) =>
      if fn.getId == `read.closure_3 then `(inspect.writeback $f)
      else `(_root_.Aeneas.Std.core.ops.function.FnOnce $f)
  | _ => `(_root_.Aeneas.Std.core.ops.function.FnOnce $f)

end inspect
