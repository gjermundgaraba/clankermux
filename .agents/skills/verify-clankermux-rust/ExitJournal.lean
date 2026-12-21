import PublicationTrace
import V2.ExitOrder

open Aeneas Aeneas.Std Result entry entry.journal.publication
open V2.Publication (publications Numbered)

namespace Publication.Trace

def observe (p : Offer) : V2.ExitOrder.Offer := (visible p.1, project p.2)

private theorem split (xs ys : List V2.ExitOrder.Offer) (start : Nat) :
    publications start (xs ++ ys) = publications start xs ++
      publications (start + (publications start xs).length) ys := by
  induction xs generalizing start with
  | nil => simp [publications]
  | cons p xs ih =>
    obtain ⟨v, e⟩ := p
    cases h : V2.Publication.allow v e <;>
      simp [publications, V2.Publication.offer, h, ih, Nat.add_assoc, Nat.add_comm]

theorem segment {r : journal.Registry} {xs d s} (valid : Journal.Valid r.config.limits xs d s)
    (encode : Encoder) (ws : Journal.Subscribers) (past offers : List Offer)
    (start : Nat) (prior : List Receipt) (base : start ≤ xs.length)
    (earlier : prior.map numbered = publications start (past.map observe))
    (frames : prior.map (frame encode) = xs.drop start)
    (cap : 2 * r.config.limits.max_frame.val ≤ Std.U64.max)
    (slots : r.config.limits.events.val < Std.Usize.max)
    (room : Fits r encode xs.length offers) :
    ∃ receipts t next k,
      run r encode s ws offers = ok (receipts, t, next) ∧
      (prior ++ receipts).map numbered =
        publications start ((past ++ offers).map observe) ∧
      (prior ++ receipts).map (frame encode) = (xs ++ receipts.map (frame encode)).drop start ∧
      FanOut encode ws.val receipts next.val ∧
      let all := xs ++ receipts.map (frame encode)
      Journal.Valid r.config.limits all k t ∧
      Journal.publicationCut r.config.limits all = ⟨k + 1, xs.length + receipts.length⟩ ∧
      t.retained.items.map Prod.snd = all.drop k := by
  have bridge : start + (publications start (past.map observe)).length = xs.length := by
    have size := congrArg List.length frames
    rw [List.length_map, List.length_drop] at size
    rw [← earlier, List.length_map, size, Nat.add_sub_of_le base]
  obtain ⟨receipts, t, next, k, call, numbers, state, writers⟩ :=
    refineTrace valid encode ws offers cap slots room
  obtain ⟨cut, kept⟩ := Journal.refinesCut state
  rw [cut] at kept
  refine ⟨receipts, t, next, k, call, ?_, ?_, writers, state, ?_, kept⟩
  · rw [List.map_append, earlier, List.map_append, split, bridge, numbers]; rfl
  · rw [List.map_append, frames, List.drop_append_of_le_length base]
  · simpa using cut

end Publication.Trace
