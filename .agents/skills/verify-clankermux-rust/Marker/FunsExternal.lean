module
public import Marker.Types
public import Log.FunsExternal
@[expose] public section

open Aeneas Aeneas.Std Result

namespace marker
def alloc.string.String.Insts.CoreConvertFromShared0Str.from := logcheck.alloc.string.String.Insts.CoreConvertFromShared0Str.from

def core.str.Str.len (s : Str) := ok (Slice.len s)
def env.Path.join (p : env.Path) (id : Str) := ok { p with target := some id }

def env.io.Error.to_string (_ : env.io.Error) := ok ""

def env.uuid.Uuid.try_parse (p : env.Path) (id : Str) : Result (core.result.Result Unit Unit) :=
  ok (if p.uuid id then .Ok () else .Err ())

namespace env

abbrev Outcome (α : Type) := Result (core.result.Result α io.Error)

def tempfile.Builder.new : Result tempfile.Builder := ok ⟨toStr "", toStr "", 6#usize⟩
def tempfile.Builder.prefix (b : tempfile.Builder) (s : Str) := ok ({ b with start := s }, @id tempfile.Builder)
def tempfile.Builder.suffix (b : tempfile.Builder) (s : Str) := ok ({ b with ending := s }, @id tempfile.Builder)
def tempfile.Builder.rand_bytes (b : tempfile.Builder) (n : Std.Usize) := ok ({ b with random := n }, @id tempfile.Builder)

def tempfile.Builder.tempfile_in (b : tempfile.Builder) (dir : Path) : Outcome tempfile.NamedTempFile :=
  if dir.create b.start b.ending b.random then ok (.Ok ⟨dir.write, none⟩) else ok (.Err .prepare)

def tempfile.NamedTempFile.new_in (dir : Path) : Outcome tempfile.NamedTempFile :=
  if dir.prepared then ok (.Ok ⟨dir.write, none⟩) else ok (.Err .prepare)

def tempfile.NamedTempFile.persist_noclobber (f : tempfile.NamedTempFile) (path : Path) :
    Outcome Receipt :=
  match path.target, f.contents with
  | some id, some data =>
    if path.link id data then ok (.Ok ⟨id, data⟩) else ok (.Err (.persist ⟨id, data⟩))
  | _, _ => fail .panic

def io.Error.kind (e : io.Error) : Result core.io.error.ErrorKind :=
  match e with
  | .file .notFound => ok .NotFound
  | _ => ok .Other

def io.Error.other (_ : Str) : Result io.Error := ok (.file .other)
def io.BufReader.new (r : Reader) := ok r

def serde_json.to_writer (f : tempfile.NamedTempFile) (c : Completion) :
    Result (core.result.Result Unit io.Error × tempfile.NamedTempFile) :=
  let fields := Fields.mk c.exit c.offset c.incomplete
  if f.write fields then ok (.Ok (), { f with contents := some fields })
  else ok (.Err (.write fields), f)

def serde_json.from_reader (r : io.BufReader) : Outcome Completion :=
  if r.failed then ok (.Err (.file .other))
  else match r.parse r.bytes with
    | none => ok (.Err (.file .other))
    | some c => ok (.Ok ⟨c.exit, c.offset, c.incomplete, false⟩)

def File.options : Result Options := ok ⟨false, 0#i32⟩

def result {α : Type} : Except Fault α → Outcome α
  | .ok v => ok (.Ok v)
  | .error e => ok (.Err (.file e))

def File.metadata (file : File) := result file.stat

def File.take (file : File) (n : Std.U64) : Result Reader :=
  let input := file.input
  ok { input with
       bytes := input.bytes.take n.val
       failed := if n.val ≤ input.bytes.length then false else input.failed }

def Options.read (o : Options) (readOnly : Bool) := ok ({ o with readOnly }, @id Options)
def Options.custom_flags (o : Options) (flags : Std.I32) := ok ({ o with flags }, @id Options)
def Options.open (o : Options) (p : Path) : Outcome File :=
  match p.target with
  | none => fail .panic
  | some id => result (p.openFile id o.readOnly o.flags)

def Metadata.is_file (metadata : Metadata) := ok metadata

end env
end marker
