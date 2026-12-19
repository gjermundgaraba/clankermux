module
public import Library
public import Log.Types
@[expose] public section
open Aeneas Aeneas.Std Result entry
noncomputable section

def Shared0T.Insts.CoreFmtDisplay.fmt {T : Type} (d : core.fmt.Display T) := d.fmt

def Str.Insts.CoreFmtDisplay.fmt (_ : Str) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def core.hint.must_use {T : Type} (x : T) := ok x

def core.option.Option.as_ref {T : Type} (x : Option T) := ok x
def core.result.Result.is_err {T E : Type} (r : core.result.Result T E) : Result Bool :=
  match r with
  | .Ok _ => ok false
  | .Err _ => ok true

def std.fs.File.metadata (f : std.fs.File) := ok f.stat
def std.fs.Metadata.len (n : std.fs.Metadata) := ok n

@[trait_default]
def std.os.unix.fs.FileExt.read_exact_at.default {T : Type}
    (x : entry.std.os.unix.fs.FileExt T) (f : T) (s : Slice Std.U8) (pos : Std.U64) :
    Result (core.result.Result Unit core.io.error.Error × Slice Std.U8) := do
  let (r, v) ← x.read_at f s pos
  match r with
  | .Ok n => if n.val = s.val.length then ok (.Ok (), v) else ok (.Err "", v)
  | .Err e => ok (.Err e, v)

def std.fs.File.Insts.StdOsUnixFsFileExt.write_at (_ : std.fs.File)
    (_ : Slice Std.U8) (_ : Std.U64) : Result (core.result.Result Std.Usize core.io.error.Error) :=
  fail .panic

def std.fs.File.Insts.StdOsUnixFsFileExt.read_at (f : std.fs.File)
    (buf : Slice Std.U8) (pos : Std.U64) :
    Result (core.result.Result Std.Usize core.io.error.Error × Slice Std.U8) :=
  let n := buf.val.length
  let b := (f.output.drop pos.val).take n
  have hb : b.length ≤ Std.Usize.max := (List.length_take_le _ _).trans buf.property
  match f.damaged with
  | some v => if n = 0 then ok (.Ok 0#usize, buf)
              else ok (.Err "", if v.val.length = n then v else buf)
  | none => ok (.Ok (UScalar.ofNatCore b.length (by scalar_tac)), if b.length = n then .from b hb else buf)

def std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref (p : std.path.PathBuf) := ok p
def std.path.Path.join {P : Type} (_ : core.convert.AsRef P std.path.Path)
    (p : std.path.Path) (_ : P) := ok p
def alloc.string.String.Insts.CoreConvertAsRefPath.as_ref (_ : String) :
    Result std.path.Path := fail .panic

def alloc.fmt.format (_ : core.fmt.Arguments) := ok "<formatted>"
def payload (xs : List Std.U8) := String.ofList (xs.map fun x => Char.ofNat x.val)
def alloc.string.String.Insts.CoreConvertFromShared0Str.from (s : Str) := ok (payload (Slice.val s))

def proto.message.Exit.Insts.CoreCloneClone.clone (x : proto.message.Exit) := ok x
def «open» (p : std.path.Path) := ok p
def internal (err : core.io.error.Error) := ok (proto.message.ErrorCode.Internal, err)
def base64.engine.general_purpose.Engine.encode (_ : base64.engine.general_purpose.Engine)
    (b : alloc.vec.Vec Std.U8) := ok (payload b.val)
