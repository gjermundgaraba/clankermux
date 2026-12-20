import DispatchEnvelope

open Aeneas Aeneas.Std Result
open V2.Dispatch

namespace Operation
variable {T : Type}

def subscriptionParams (p : gate.proto.message.SubscribeParams) : entry.proto.message.SubscribeParams :=
  ⟨p.after, p.incarnation⟩

theorem subscribe {r : entry.journal.Registry} {xs d s}
    (h : Journal.Valid r.config.limits xs d s) (bound : xs.length < Std.U64.max)
    (w : entry.journal.Writer) (id : Std.I64) (p : gate.proto.message.SubscribeParams)
    (active : Bool) (page : entry.proto.message.Page) (prior : Journal.Subscribers)
    (room : prior.val.length < Std.Usize.max) (a : gate.Answers T) :
    let args := subscriptionParams p
    let choice := Journal.decision r xs active args
    let due := choice.replay xs
    let installed := choice.install active (Journal.complete w due)
    ∃ oldest latest : Std.U64, ∃ installedByHandler last next,
      oldest.val = (Journal.publicationCut r.config.limits xs).oldest ∧ latest.val = xs.length ∧
      r.subscribe w id args (!active) s page prior = ok (installedByHandler, last, next) ∧
      gate.invoke none active id (.Subscribe p) {a with installed := installedByHandler} =
        ok (.Ok (.Registered id (!active)), some (some id, .Subscribe p, .First (!active)), active || installed) ∧
      let trace := w.trace.items ++ [Journal.firstCall id args active oldest latest page choice]
      last = Journal.attempts {w with trace := {w.trace with items := trace}} due ∧
      next.val = prior.val ++ (if installed then [last] else []) := by
  intro args choice due installed
  obtain ⟨oldest, latest, low, high, actual⟩ := Journal.dispatch h bound w id args active page prior room
  obtain ⟨next, request, changes⟩ := actual
  have first : decide (¬active = true) = !active := by cases active <;> rfl
  cases ran : r.subscribe w id args (!active) s page prior with
  | vis | div => simp only [entry.journal.request, first, ran, bind_vis, bind_div] at request; simp at request
  | ret pair =>
    obtain ⟨added, last, after⟩ := pair
    simp only [entry.journal.request, first, ran, bind_ok] at request
    change ok (last, active || added, after) = _ at request
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at request
    obtain ⟨tail, same, final⟩ := request
    refine ⟨oldest, latest, added, last, after, low, high, rfl, ?_, tail, ?_⟩
    · rw [show (active || installed) = (active || added) from same.symm]
      simp [gate.invoke, gate.«using»]
    · rw [final, tail]
      exact changes

end Operation
