import Regions.Funs
import Proof
import V2.ReadText

open Aeneas Aeneas.Std Result readtext
namespace ReadRegions

def rows : Rows → V2.Read.Rows
  | .Screen n => .screen n.val
  | .History => .history
  | .Alternate => .alternate
  | .LastCommand => .lastCommand

def Agrees (t : Term) (s : V2.Read.Terminal) : Prop :=
  s.alternate = t.alternate ∧ s.screenTop = t.top.map UScalar.val ∧
  ∀ n, s.historyStart n = (t.start n).map UScalar.val

def startResult : core.result.Result ScrollbackRow (proto.message.ErrorCode × String) →
    Option (Except V2.ErrorCode Nat)
  | .Ok n => some (.ok n.val)
  | .Err (.ScopeUnavailable, _) => some (.error .scopeUnavailable)
  | .Err (.Internal, _) => some (.error .internal)
  | _ => none

theorem select (t : Term) (s : V2.Read.Terminal) (agrees : Agrees t s)
    (request : Rows) (allowed : request ≠ .LastCommand) :
    ∃ r, readtext.select t request = ok r ∧
      startResult r = some (V2.Read.firstRow s (rows request)) := by
  obtain ⟨a, b, c⟩ := agrees
  cases request with
  | LastCommand => contradiction
  | History => exact ⟨_, rfl, by simp [startResult, V2.Read.firstRow, rows]⟩
  | Screen n =>
    simp only [readtext.select, Term.history_start, rows, V2.Read.firstRow, c]
    cases t.start n.val <;>
      simp [rowResult, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        P.Insts.CoreOpsFunctionFnOnceTupleErrorPairErrorCodeString.call_once,
        internal, startResult, V2.Read.observe, core.convert.FromSame.from]
  | Alternate =>
    simp only [readtext.select, Term.alternate_screen, Term.screen_top, rows, V2.Read.firstRow, a, b]
    cases t.alternate <;> cases t.top <;>
      simp [rowResult, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        P.Insts.CoreOpsFunctionFnOnceTupleErrorPairErrorCodeString.call_once,
        internal, startResult, V2.Read.observe, core.convert.FromSame.from, unavailable,
        core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from]

def wire : V2.Read.Format → proto.message.ReadFormat
  | .text => .Text
  | .vt => .Vt
  | .html => .Html

def style : V2.Read.Format → formatter.Format
  | .text => .Plain
  | .vt => .Vt { cursor := false, style := false, hyperlink := true, modes := false, keyboard := false }
  | .html => .Html

theorem options (format : V2.Read.Format) (row : ScrollbackRow) :
    readtext.options (wire format) row = ok ⟨style format, true, true, .FromRow row⟩ := by
  cases format <;> simp [readtext.options, wire, style,
    formatter.VtExtras.Insts.CoreDefaultDefault.default, core.default.DefaultBool.default]

private theorem clamp (x m : Std.U32) (h : 1 ≤ m.val) :
    ∃ r, core.cmp.impls.OrdU32.clamp x 1#u32 m = ok r ∧ r.val = max 1 (min m.val x.val) := by
  simp [core.cmp.impls.OrdU32.clamp, UScalar.clamp, massert, h]
  split_ifs <;> simp <;> omega

private theorem saturate (x y : Std.Usize) :
    ∃ z, core.num.Usize.saturating_mul x y = ok z ∧ z.val = min Std.Usize.max (x.val * y.val) := by
  have fits : UScalar.inBounds .Usize (min Std.Usize.max (x.val * y.val)) := by scalar_tac
  exact ⟨_, checkedMk fits, UScalar.ofNatCore_val_eq fits⟩

theorem probe (low high : Std.U32) (i : Std.I32) (large small budget : Std.Usize)
    (ordered : low.val ≤ high.val) (nonneg : 0 ≤ i.val)
    (lo : budget.val < large.val) (hi : small.val ≤ budget.val) :
    ∃ p, readtext.probe low high i large small budget = ok p ∧
      p.map UScalar.val =
        if low.val + 1 < high.val then
          some (V2.Read.probeRow Std.Usize.max i.val.toNat low.val high.val
            budget.val large.val small.val)
        else none := by
  obtain ⟨span, subtract, diff⟩ := checkedDiff high low ordered
  simp only [readtext.probe, subtract, bind_ok]
  split
  · rename_i h
    have : ¬low.val + 1 < high.val := by scalar_tac
    simp [this]
  rename_i h
  have longer : low.val + 1 < high.val := by scalar_tac
  have pos : 1 < span.val := by omega
  rw [ite_eq_left longer]
  have move (k : Std.U32) (hk : k.val ≤ span.val) :
      ∃ m, low + k = ok m ∧ m.val = low.val + k.val := by
    have h : UScalar.inBounds .U32 (low.val + k.val) := by scalar_tac
    exact ⟨_, (checkedAdd low k).trans (checkedMk h), UScalar.ofNatCore_val_eq h⟩
  simp only [V2.Read.probeRow, ← diff]
  split
  · rename_i first
    have early : i.val.toNat < 3 := by scalar_tac
    obtain ⟨x, subBudget, xv⟩ := checkedDiff large budget (by omega)
    obtain ⟨y, subSmall, yv⟩ := checkedDiff large small (by omega)
    obtain ⟨z, mul, zv⟩ := saturate x (UScalar.cast .Usize span)
    have widen : (UScalar.cast .Usize span).val = span.val :=
      UScalar.cast_val_mod_pow_greater_numBits_eq .Usize span (by
        change 32 ≤ System.Platform.numBits
        rcases System.Platform.numBits_eq with h|h <;> omega)
    rw [xv, widen] at zv
    obtain ⟨q, div, qv⟩ := UScalar.div_spec z (y := y) (by omega)
    rw [zv, yv] at qv
    have bounded : q.val ≤ span.val := by
      rw [qv]
      exact Nat.div_le_of_le_mul (le_trans (min_le_right _ _) (Nat.mul_le_mul_right _ (by omega)))
    have narrow : q.val ≤ UScalar.max .U32 := by scalar_tac
    have exactCast : (UScalar.cast .U32 q).val = q.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    obtain ⟨last, minus, lv⟩ := checkedDiff span 1#u32 (by scalar_tac)
    obtain ⟨k, clipped, kv⟩ := clamp (UScalar.cast .U32 q) last (by scalar_tac)
    rw [lv, exactCast] at kv
    obtain ⟨m, moved, mv⟩ := move k (by scalar_tac)
    have narrowOk : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from q =
        ok (.Ok (UScalar.cast .U32 q)) := by
      rw [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from, core.num.tryFromUScalar,
        ite_eq_left narrow]
    simp [subBudget, lift, mul, subSmall, div, narrowOk,
      core.result.Result.expect, minus, clipped, moved, mv, kv, qv, early]
  · rename_i late
    have binary : ¬i.val.toNat < 3 := by scalar_tac
    obtain ⟨k, half, kv⟩ := UScalar.div_spec span (y := 2#u32) (by simp)
    simp at kv
    obtain ⟨m, moved, mv⟩ := move k (by omega)
    simp [binary, half, moved, mv, kv]
    omega

theorem exampleProbe :
    ∃ p, readtext.probe 2#u32 12#u32 0#i32 20#usize 0#usize 8#usize = ok p ∧
      p.map UScalar.val = some 8 := by
  obtain ⟨p, r, v⟩ := probe 2#u32 12#u32 0#i32 20#usize 0#usize 8#usize
    (by simp) (by simp) (by simp) (by simp)
  refine ⟨p, r, ?_⟩
  rw [v]
  have size : 120 ≤ Std.Usize.max := by scalar_tac
  simp [V2.Read.probeRow, min_eq_right size]

end ReadRegions
