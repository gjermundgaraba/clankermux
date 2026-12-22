module
public import KeyEvent.Types
public import Model.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace key_event
noncomputable section

abbrev core.bool.Bool.then_some {T : Type} := @entry.core.bool.Bool.then_some T
abbrev core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :=
  @entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch T
abbrev core.str.converts.from_utf8 := delivery.core.str.converts.from_utf8

def core.str.Str.parse {T E : Type} (p : core.str.traits.FromStr T E) := p.from_str

def U32.Insts.CoreStrTraitsFromStrParseIntError.from_str (s : Str) :
    Result (core.result.Result Std.U32 core.num.error.ParseIntError) :=
  match gate.decimal (s.val.map fun b => Char.ofNat b.val) with
  | none => ok (.Err ())
  | some n => if h : n < 2^32 then ok (.Ok (UScalar.ofNatCore _ h)) else ok (.Err ())

def Str.Insts.CoreCmpPartialEqStr.eq (s t : Str) := ok (s.val == t.val)

def Array.Insts.CoreSliceSlicePattern.as_slice {T : Type} {N : Std.Usize} (v : Array T N) :=
  ok (Slice.from v.val (by scalar_tac))

def core.slice.Slice.strip_prefix {P : Type} (f : core.slice.SlicePattern P Std.U8)
    (_ : core.cmp.PartialEq Std.U8 Std.U8) (s : Slice Std.U8) (p : P) : Result (Option (Slice Std.U8)) := do
  let front ← f.as_slice p
  let n := front.val.length
  ok (if (s.val.take n).map U8.bv == front.val.map U8.bv then
    some (Slice.from (s.val.drop n) (by simp; scalar_tac)) else none)

def core.slice.Slice.strip_suffix {P : Type} (f : core.slice.SlicePattern P Std.U8)
    (_ : core.cmp.PartialEq Std.U8 Std.U8) (s : Slice Std.U8) (p : P) : Result (Option (Slice Std.U8)) := do
  let suffix ← f.as_slice p
  let n := s.val.length - suffix.val.length
  ok (if (s.val.drop n).map U8.bv == suffix.val.map U8.bv then
    some (Slice.from (s.val.take n) (by simp)) else none)

def chars (xs : List (BitVec 8)) (h : xs.length ≤ Std.Usize.max) : Str :=
  Slice.from (xs.map fun b => ⟨b⟩) (by simpa)

def split (s : Str) (c : Char) : Result Parts :=
  if c.toNat < 128 then ok ((s.val.map U8.bv).splitOn (BitVec.ofNat 8 c.toNat)) else fail .panic

def Parts.next (parts : Parts) : Result (Option Str × Parts) :=
  match parts.head? with
  | none => ok (none,parts.tail)
  | some xs => if h : xs.length ≤ Std.Usize.max then ok (some (chars xs h),parts.tail) else fail .panic
