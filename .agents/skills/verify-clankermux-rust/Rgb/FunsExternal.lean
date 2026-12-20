module
public import Rgb.Types
public import Palette.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace rgb

abbrev core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :=
  @entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch T

def toByte (n : Std.U8) : UInt8 := UInt8.ofBitVec n.bv

def ascii (xs : List Std.U8) : Bool := xs.all fun x => toByte x < 128

def core.str.Str.is_ascii (s : Str) := ok (ascii s.val)

def strip (s : Str) (c : Char) : Result (Option Str) :=
  if c ≠ '#' then fail .panic else
    match eq : s.val with
    | [] => ok none
    | x::xs =>
      have bound : xs.length ≤ Std.Usize.max := by
        have h := s.bound
        have hl : s.val.length = s.leng := by exact Data.ListN.ListN_length s.list
        rw [eq] at hl
        simp only [List.length_cons] at hl
        omega
      ok (if toByte x == 35 then some (Slice.from xs bound) else none)

def slice (s : Str) (lo hi : Std.Usize) : Result Str :=
  if bounds : lo.val ≤ hi.val ∧ hi.val ≤ s.val.length ∧ ascii s.val then
    ok (Slice.from ((s.val.take hi.val).drop lo.val) (by
      have h := s.bound
      have hl : s.val.length = s.leng := by exact Data.ListN.ListN_length s.list
      simp only [List.length_drop,List.length_take]
      omega))
  else fail .panic

def core.num.U8.from_str_radix (s : Str) (base : Std.U32) :
    Result (core.result.Result Std.U8 Unit) :=
  if base = 16#u32 then
    match s.val with
    | [a,b] =>
      match V2.Hex.byte true (toByte a) (toByte b) with
      | some n => ok (.Ok ⟨n.toBitVec⟩)
      | none => ok (.Err ())
    | _ => fail .panic
  else fail .panic
