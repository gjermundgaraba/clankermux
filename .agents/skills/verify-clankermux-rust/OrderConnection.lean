import OrderTrace
import PagesVisit
import SummaryJoin

open Aeneas Aeneas.Std Result order OrderMap OrderSlot
open ExitChoice V2.Summary Pages.Visit SummaryQueue

namespace OrderState

def lookup (rs : Table) (id : String) := (rs.lookup id).bind slot

theorem visited {src : Source} {st : State} {t rs rs'} {p : entry.proto.message.Page} {m : Slots} {xs}
    (returned : Returned t rs rs' p.sessions.val src.id)
    (before : terminal (st.slots src.id) = lookup rs src.id)
    (after : terminal (m src.id) = lookup rs' src.id)
    (current : ∀ s, terminal (st.slots src.id) = some s → s.shared = src.handle)
    (counter : (t src.handle).2.val = st.issued)
    (sample : (t src.handle).1.to_proto false = ok (src.row st.now))
    (tail : Run src {st with slots := m} xs) :
    Run src st (pageActions src.id st.now p ++ xs) := by
  rcases returned with ⟨same, skipped⟩ | ⟨e, s, r, read, present, call, _, hit, written⟩
  · have none : p.sessions.val.filter (fun q => (Pages.project q).id == src.id) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x h
      simpa [Pages.project] using skipped x h
    rw [pageActions, none, List.map_nil, List.nil_append]
    exact .unrelated (by rw [before, after]; unfold lookup; rw [same]) tail
  · have found : terminal (st.slots src.id) = some s := by rw [before, lookup, read]; exact present
    obtain ⟨h, here⟩ := home found
    rw [current s found] at call written
    cases ok_injective (call.symm.trans sample)
    change Run src st (((p.sessions.val.filter (fun q => q.id == src.id)).map _) ++ xs)
    rw [hit, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    refine .page here counter (observe _ _ _) (.unrelated ?_ tail)
    simp only [after, lookup, written, OrderMap.read]
    cases h <;> cases e <;> rfl

theorem page {src : Source} {st : State} {size r after used high prior}
    (valid : Valid src st used high prior) (ready : Pages.Ready size r after)
    (t : Terminals) (rs : Table) (same : r.state.sessions.val = erased t rs)
    (sorted : rs.Pairwise fun x y => x.1 < y.1) (keyed : Keyed t rs)
    (before : terminal (st.slots src.id) = lookup rs src.id)
    (counter : (t src.handle).2.val = st.issued)
    (sample : (t src.handle).1.to_proto false = ok (src.row st.now)) :
    ∃ count budget p b u more rs',
      entry.proto.limits.cap r.config.limits.page = ok count ∧
      budget.val = min r.config.limits.max_frame.val Std.Usize.max - 4096 ∧
      entry.pages.Registry.page_of r r.state after = ok p ∧
      traverse t r.codec count budget after rs ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#usize, false⟩ =
        ok (⟨p.sessions, b, u, more⟩, rs') ∧
      ∀ (m : Slots) xs, terminal (m src.id) = lookup rs' src.id → Run src {st with slots := m} xs →
        Run src st (pageActions src.id st.now p ++ xs) := by
  obtain ⟨count, budget, out, b, u, more, result, limit, bytes, walked, call, each⟩ :=
    returned ready t rs same sorted keyed
  refine ⟨count, budget, _, b, u, more, result, limit, bytes, call, walked, fun m xs written tail =>
    visited (each src.id) before written ?_ counter sample tail⟩
  intro s found
  obtain ⟨prev, here, saved⟩ := valid.live
  cases Option.some.inj (here.symm.trans found)
  exact saved.shared

theorem reader {src : Source} {xs r limit encode w n seen} (trace : Trace src xs)
    (fifo : Reader r limit encode w n seen) (pairs : Pairs src.id w.ops xs) :
    Follows src.history 0 (observations src.id seen) :=
  fifo.selected pairs trace.refinement

end OrderState
