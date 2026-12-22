import V2.KeyScan
import V2.Outer

namespace V2.Client.KeyScan
open Outer

inductive Units (shape : WireBytes → Option Shape) (strings : Bool) :
    WireBytes → List UnitData → Prop where
  | done : Units shape strings [] []
  | tail {xs} (stop : scan strings xs = .incomplete) :
      Units shape strings xs [⟨xs,none⟩]
  | plain {xs n rest} (span : scan strings xs = .plain n) (positive : 0 < n)
      (later : Units shape strings (xs.drop n) rest) :
      Units shape strings xs (⟨xs.take n,none⟩ :: rest)
  | sequence {xs n rest} (span : scan strings xs = .sequence n)
      (later : Units shape strings (xs.drop n) rest) :
      Units shape strings xs (⟨xs.take n,shape (xs.take n)⟩ :: rest)

theorem conserve {shape strings xs parts} (parsed : Units shape strings xs parts) :
    parts.flatMap UnitData.bytes = xs := by
  induction parsed <;> simp [*]

theorem noPending (units : List UnitData) (sent : WireBytes) :
    filter [] sent units = ([], sent ++ units.flatMap UnitData.bytes) := by
  induction units generalizing sent with
  | nil => simp [filter]
  | cons x xs ih =>
    cases h : x.signature <;> simp [filter,h,consume,ih]

theorem unique {shape strings xs parts other}
    (parsed : Units shape strings xs parts) (also : Units shape strings xs other) :
    parts = other := by
  induction parsed generalizing other with
  | done => cases also <;> simp_all [scan]
  | tail stop => cases also <;> simp_all [scan]
  | plain span positive later ih =>
    cases also with
    | done => simp [scan] at span; omega
    | tail stop | sequence stop => simp [span] at stop
    | plain same _ more =>
      rw [span] at same
      cases same
      rw [ih more]
  | sequence span later ih =>
    cases also with
    | done => simp [scan] at span
    | tail stop | plain stop => simp [span] at stop
    | sequence same more =>
      rw [span] at same
      cases same
      rw [ih more]

end V2.Client.KeyScan
