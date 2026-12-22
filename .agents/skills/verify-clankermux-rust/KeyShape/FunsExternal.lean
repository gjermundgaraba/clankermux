module
public import KeyShape.Types
public import Model.Funs
@[expose] public section

open Aeneas Aeneas.Std Result
namespace key_shape
noncomputable section

abbrev core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :=
  @entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch T

abbrev core.slice.Slice.first {T : Type} := @entry.core.slice.Slice.first T

def core.slice.Slice.split_last {T : Type} (s : Slice T) : Result (Option (T × Slice T)) :=
  ok (s.val.getLast?.map (fun b => (b, Slice.from s.val.dropLast (by simp; scalar_tac))))

def core.num.U8.is_ascii_digit (b : Std.U8) := ok (decide (48 ≤ b.val ∧ b.val ≤ 57))

abbrev core.option.Option.filter {T P : Type} := @entry.core.option.Option.filter T P
