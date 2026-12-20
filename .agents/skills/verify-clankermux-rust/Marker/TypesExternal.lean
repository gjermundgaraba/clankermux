module
public import Life.Types
@[expose] public section
open Aeneas Aeneas.Std

namespace marker.env

abbrev Completion := logcheck.Completion

structure Fields where
  exit : logcheck.proto.message.Exit
  offset : Std.U64
  incomplete : Bool

structure Reader where
  bytes : List UInt8
  failed : Bool
  parse : List UInt8 → Option Fields

abbrev io.BufReader := Reader

inductive Fault where
  | notFound
  | other

abbrev Metadata := Bool

structure File where
  stat : Except Fault Metadata
  input : Reader

structure Options where
  readOnly : Bool
  flags : Std.I32

structure Receipt where
  id : Str
  fields : Fields

inductive io.Error where
  | file (fault : Fault)
  | prepare
  | write (fields : Fields)
  | persist (receipt : Receipt)

structure Path where
  uuid : Str → Bool
  openFile : Str → Bool → Std.I32 → Except Fault File
  create : Str → Str → Std.Usize → Bool
  prepared : Bool
  write : Fields → Bool
  link : Str → Fields → Bool
  target : Option Str

structure tempfile.Builder where
  start : Str
  ending : Str
  random : Std.Usize

structure tempfile.NamedTempFile where
  write : Fields → Bool
  contents : Option Fields

end marker.env
