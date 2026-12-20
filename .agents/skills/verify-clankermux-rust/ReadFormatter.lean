import ReadCall
import ReadRegions

open Aeneas Aeneas.Std Result inspect inspect.proto.message ReadIndex ReadDispatch

namespace ReadProof

def regionRequest : Rows → readtext.Rows
  | .Screen n => .Screen n
  | .History => .History
  | .Alternate => .Alternate
  | .LastCommand => .LastCommand

def continuation (t : V2.Read.Terminal) (rows : V2.Read.Rows) (fmt : V2.Read.Format)
    (budget start : Nat) : Except V2.ErrorCode V2.Read.Text :=
  match fmt with
  | .text => do return V2.Read.fit (V2.Read.terminateLine (← V2.Read.plain t rows start)) budget
  | _ => V2.Read.styled t fmt start budget

def prepared (region : readtext.Term) (rows : Rows) (fmt : ReadFormat)
    (run : readtext.ScrollbackRow → readtext.formatter.Options → Answer Text) :
    Result (Option (Except V2.ErrorCode V2.Read.Text)) := do
  let selected ← readtext.select region (regionRequest rows)
  match selected with
  | .Ok start =>
    let options ← readtext.options (ReadRegions.wire (kind fmt)) start
    ok (some (value rendered (run start options)))
  | .Err e =>
    match ReadRegions.startResult (.Err e) with
    | some (.error code) => ok (some (.error code))
    | _ => ok none

structure Formatter (d : Calls) (i : Inputs) where
  screen : Term → readtext.Term
  agrees : ∀ t, ReadRegions.Agrees (screen t) (i.terminal t)
  run : Source → readtext.ScrollbackRow → readtext.formatter.Options → Answer Text
  call : ∀ t rows fmt budget, rows ≠ Rows.LastCommand →
    prepared (screen t) rows fmt (run (t,rows,fmt,budget)) =
      ok (some (value rendered (d.render (t,rows,fmt,budget))))
  formatted : ∀ t rows fmt budget start, rows ≠ Rows.LastCommand →
    V2.Read.firstRow (i.terminal t) (region rows) = .ok start.val →
    value rendered (run (t,rows,fmt,budget) start
      ⟨ReadRegions.style (kind fmt),true,true,.FromRow start⟩) =
      continuation (i.terminal t) (region rows) (kind fmt) budget.val start.val

theorem Formatter.terminal {d i} (w : Formatter d i) (t rows fmt budget)
    (notLast : rows ≠ Rows.LastCommand) :
    value rendered (d.render (t,rows,fmt,budget)) =
      V2.Read.fromTerminal (i.terminal t) (region rows) (kind fmt) budget.val := by
  have valid : regionRequest rows ≠ .LastCommand := by
    cases rows <;> simp_all [regionRequest]
  obtain ⟨selected,call,model⟩ := ReadRegions.select _ _ (w.agrees t) _ valid
  rw [show ReadRegions.rows (regionRequest rows) = region rows by cases rows <;> rfl] at model
  have eq := w.call t rows fmt budget notLast
  rw [prepared,call,bind_ok] at eq
  rw [V2.Read.fromTerminal]
  cases selected with
  | Ok start =>
    simp only [ReadRegions.startResult, Option.some.injEq] at model
    simp only [ReadRegions.options,bind_ok,Result.ok.injEq,Option.some.injEq] at eq
    rw [← eq,w.formatted _ _ _ _ _ notLast model.symm]
    rw [← model]
    cases fmt <;> rfl
  | Err pair =>
    simp only [model] at eq
    cases first : V2.Read.firstRow (i.terminal t) (region rows) <;> simp [first] at eq
    exact eq.symm

end ReadProof
