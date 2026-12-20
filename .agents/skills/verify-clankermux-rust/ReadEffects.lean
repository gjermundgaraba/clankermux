import ReadCall

open Aeneas Aeneas.Std Result inspect inspect.proto.message ReadIndex ReadDispatch

namespace ReadProof

private theorem reached {α β : Type} {x : Result α} {f : α → Result β} {out : β}
    (returned : (x >>= f) = ok out) : ∃ y, x = ok y ∧ f y = ok out := by
  cases x <;> simp_all

theorem noInsert {d r s key content failure} :
    serve d r s key content = ok (.Err failure) ↔
      Recent.get keyEq r.reads key s.revision = ok none ∧
        (content = .Err failure ∨
        ∃ text detail, content = .Ok text ∧ d.encode (response s text) = .Err detail ∧
          failure = (.Internal, "")) := by
  constructor
  · intro err
    unfold serve at err
    obtain ⟨hit,get,rest⟩ := reached err
    cases hit with
    | some _ => simp at rest
    | none =>
      refine ⟨get,?_⟩
      change finish d r s key content = ok (.Err failure) at rest
      cases content with
      | Err _ => simpa [finish] using rest
      | Ok t =>
        cases enc : d.encode (response s t) with
        | Err detail =>
          simp [finish,enc] at rest
          exact .inr ⟨t,detail,rfl,enc,rest.symm⟩
        | Ok raw =>
          simp only [finish,enc] at rest
          obtain ⟨_,_,next⟩ := reached rest
          obtain ⟨_,_,last⟩ := reached next
          obtain ⟨_,_,bad⟩ := reached last
          simp at bad
  · rintro ⟨get,rfl | ⟨t,detail,rfl,enc,rfl⟩⟩ <;> simp_all [serve,finish]

theorem rejectedRead {d r p failure}
    (short : p.session.utf8ByteSize ≤ Std.U32.max) (id : r.id = p.session)
    (rejected : call d r p = ok (.Err failure)) (saved : Queue)
    (watch : ReadKey → Std.U64 → Raw → Std.Usize → Queue → Raw) :
    call d {r with reads := {r.reads with saved,watch}} p = ok (.Err failure) := by
  let other := {r with reads := {r.reads with saved,watch}}
  change call d other p = _
  obtain ⟨frame,limit,_⟩ := caps r.config.limits.max_frame
  obtain ⟨scroll,lines,_⟩ := caps r.config.limits.scrollback
  rcases selected p with ⟨bad,_⟩ | ⟨rows,valid,_⟩
  · rw [invalid d other p bad, ← invalid d r p bad,rejected]
  cases found : r.observed with
  | none =>
    rw [missing d other p rows short id found valid frame limit,
      ← missing d r p rows short id found valid frame limit,rejected]
  | some s =>
    rw [dispatch d r p s short id found frame scroll limit lines rows valid] at rejected
    rw [dispatch d other p s short id found frame scroll limit lines rows valid]
    have unchanged (k : ReadKey) (content : Answer Text) :
        serve d r s k content = ok (.Err failure) → serve d other s k content = ok (.Err failure) := by
      rw [noInsert,noInsert]
      exact fun h => h
    unfold path at rejected ⊢
    split at rejected <;> simp_all only [↓reduceIte]
    repeat' first | assumption | (apply unchanged; assumption) | split at *

end ReadProof
