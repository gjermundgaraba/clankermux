import Inspect.Funs
import RecentProof
import V2.ReadFailure

open Aeneas Aeneas.Std Result inspect inspect.proto.message

namespace ReadIndex

deriving instance DecidableEq for Rows, ReadFormat, FileStamp, ReadKey

abbrev keyEq := ReadKey.Insts.CoreCmpEq

theorem format (x y : ReadFormat) :
    ReadFormat.Insts.CoreCmpPartialEqReadFormat.eq x y = ok (decide (x = y)) := by
  cases x <;> cases y <;> simp [ReadFormat.Insts.CoreCmpPartialEqReadFormat.eq, ReadFormat.read_discriminant]

theorem rows (x y : Rows) :
    Rows.Insts.CoreCmpPartialEqRows.eq x y = ok (decide (x = y)) := by
  cases x <;> cases y <;>
    simp [Rows.read_discriminant, Rows.Insts.CoreCmpPartialEqRows.eq, core.cmp.impls.PartialEqUsize.eq, lift]

theorem stamp (x y : FileStamp) :
    FileStamp.Insts.CoreCmpPartialEqFileStamp.eq x y = ok (decide (x = y)) := by
  rcases x with ⟨a,b,⟨c,d⟩,e⟩
  rcases y with ⟨f,g,⟨h,i⟩,j⟩
  simp [FileStamp.Insts.CoreCmpPartialEqFileStamp.eq, Pair.Insts.CoreCmpPartialEqPair.eq,
    core.cmp.impls.PartialEqI64.eq]
  grind

theorem same (x y : ReadKey) :
    ReadKey.Insts.CoreCmpPartialEqReadKey.eq x y = ok (decide (x = y)) := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  cases d <;> cases h <;>
    simp [ReadKey.Insts.CoreCmpPartialEqReadKey.eq, alloc.string.String.Insts.CoreCmpPartialEqString.eq,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, rows, format, stamp] <;> grind

theorem law : RecentProof.Agrees keyEq := by
  constructor
  · exact same
  · intro x y
    have eq := same x y
    simp [eq]

def region : Rows → V2.Read.Rows
  | .Screen n => .screen n.val
  | .History => .history
  | .Alternate => .alternate
  | .LastCommand => .lastCommand

def kind : ReadFormat → V2.Read.Format
  | .Text => .text
  | .Vt => .vt
  | .Html => .html

def file (s : FileStamp) : V2.Read.Stamp :=
  ⟨s.device.val, s.inode.val, (s.changed.1.val,s.changed.2.val), s.length.val⟩

def key (k : ReadKey) : V2.Read.Key :=
  ⟨k.session, region k.rows, kind k.format, k.file.map file⟩

theorem injective (a b : ReadKey) : key a = key b ↔ a = b := by
  have u {t} (x y : UScalar t) : x.val = y.val ↔ x = y := ⟨UScalar.eq_of_val_eq, congrArg _⟩
  have i (x y : Std.I64) : x.val = y.val ↔ x = y := ⟨IScalar.eq_of_val_eq, congrArg _⟩
  have r (x y : Rows) : region x = region y ↔ x = y := by
    cases x <;> cases y <;> simp [region,u]
  have k (x y : ReadFormat) : kind x = kind y ↔ x = y := by
    cases x <;> cases y <;> simp [kind]
  have f (x y : FileStamp) : file x = file y ↔ x = y := by
    rcases x with ⟨_,_,⟨_,_⟩,_⟩
    rcases y with ⟨_,_,⟨_,_⟩,_⟩
    simp [file,u,i]
  rcases a with ⟨_,_,_,x⟩
  rcases b with ⟨_,_,_,y⟩
  cases x <;> cases y <;> simp [key, r, k, f]

def metadata (m : std.fs.Metadata) : V2.Read.Stamp :=
  ⟨m.dev.val, m.ino.val, (m.seconds.val,m.nanos.val), m.length.val⟩

theorem observed (f : std.fs.File) :
    match f.stat with
    | .Ok m => ∃ s, FileStamp.of f = ok (.Ok s) ∧ file s = metadata m
    | .Err _ => FileStamp.of f = ok (.Err (.Internal, "")) := by
  rcases f with ⟨m | e,_,_⟩
  · exact ⟨⟨m.dev,m.ino,(m.seconds,m.nanos),m.length⟩, by simp [FileStamp.of, std.fs.File.metadata,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, std.fs.Metadata.len,
      std.fs.Metadata.Insts.StdOsUnixFsMetadataExt.dev, std.fs.Metadata.Insts.StdOsUnixFsMetadataExt.ino,
      std.fs.Metadata.Insts.StdOsUnixFsMetadataExt.ctime, std.fs.Metadata.Insts.StdOsUnixFsMetadataExt.ctime_nsec],rfl⟩
  · simp [FileStamp.of, std.fs.File.metadata, core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleT0PairErrorCodeString.call_once, internal,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

abbrev Raw := serde_json.value.RawValue
abbrev Cache := Recent ReadKey Raw
abbrev Queue := RecentProof.Queue ReadKey Raw

def item (e : recent.Entry ReadKey Raw) : V2.Recent.Item V2.Read.Key Raw :=
  ⟨key e.key,e.revision.val,e.value,e.bytes.val⟩

def liftKey (e : V2.Recent.Item ReadKey Raw) : V2.Recent.Item V2.Read.Key Raw :=
  ⟨key e.key,e.revision,e.value,e.bytes⟩

theorem liftList (q : Queue) : q.items.map item = (q.items.map RecentProof.view).map liftKey := by
  rw [List.map_map]; rfl

theorem query (cache : Cache) (k : ReadKey) (rev : Std.U64)
    (bound : RecentProof.Fits cache.fetched) :
    ∃ v next, recent.get keyEq cache.fetched k rev = ok (v, next) ∧ RecentProof.Fits next ∧
      Recent.get keyEq cache k rev = ok v ∧
      V2.Recent.get (cache.fetched.items.map item) (key k) rev.val = (v, next.items.map item) := by
  obtain ⟨v,next,call,sub,model,_⟩ := RecentProof.query law cache.fetched k rev bound
  refine ⟨v,next,call,RecentProof.sub bound sub,by simp [Recent.get,call],?_⟩
  have same' (e : V2.Recent.Item ReadKey Raw) :
      decide ((liftKey e).key = key k) = decide (e.key = k) := by simp [liftKey, injective]
  have mapped (xs : List (V2.Recent.Item ReadKey Raw)) :
      V2.Recent.get (xs.map liftKey) (key k) rev.val =
        (V2.Recent.get xs k rev.val).map id (List.map liftKey) := by
    unfold V2.Recent.get
    rw [List.findIdx?_map, show (fun e : V2.Recent.Item V2.Read.Key Raw => decide (e.key = key k)) ∘
      liftKey = (fun e => decide (e.key = k)) from funext same']
    cases xs.findIdx? (fun e => decide (e.key = k)) with
    | none => rfl
    | some i =>
      simp only [List.getElem?_map]
      cases xs[i]? with
      | none => rfl
      | some e =>
        by_cases h : e.revision = rev.val <;> simp [liftKey,h,List.eraseIdx_map]
  rw [liftList, liftList, mapped, model]
  rfl

theorem publish (cache : Cache) (k : ReadKey) (rev : Std.U64) (raw : Raw) (size : Std.Usize)
    (bound : RecentProof.Fits cache.saved) :
    ∃ next, recent.insert keyEq cache.saved k rev raw size = ok (raw,next) ∧ RecentProof.Fits next ∧
      Recent.insert keyEq cache k rev raw size = ok (cache.watch k rev raw size next) ∧
      next.items.map RecentProof.view = V2.Recent.insert (cache.saved.items.map RecentProof.view)
        ⟨k,rev.val,raw,size.val⟩ := by
  obtain ⟨next,call,fit,_,post⟩ := RecentProof.publish law cache.saved k rev raw size bound
  exact ⟨next,call,fit,by simp [Recent.insert,call],post⟩

end ReadIndex
