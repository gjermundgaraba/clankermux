import OrderTrace
import ExitChoice

open Aeneas Aeneas.Std Result order OrderLedger OrderMap OrderSlot OrderBatch
open ExitChoice V2.Summary OrderState

namespace OrderExample

private def row (i : Nat) : Row :=
  let s : Row := ⟨"t", if i = 0 then "" else if i < 3 then "old" else "new", .Running, .new _, "/",
    none, 80#u16, 24#u16, "", "", .Keep, "start", none, none, 0#u64, 0#u64, .new _, none,
    none, none, ⟨.Latest, none⟩⟩
  if i = 0 then s else
    {s with status := .Exited, exited_at := some "end", exit := some (.Code 0#i32), marker := if i = 1 then 0#u64 else 1#u64}

private def source : Source :=
  ⟨"t", 9#u64, Pages.project ∘ row, row, id, (· == 2), 2, by intro i; simp only [Function.comp_apply, row]; split <;> rfl,
    by intro i; simp only [Function.comp_apply, row]; split <;> rfl, rfl, strictMono_id, by simp⟩

private def first : Slot := ⟨9#u64, 0#u64, none⟩
private def slots (s : Slot) := put (fun _ => none) "t" .standalone s
private def start : State := ⟨0, 0, [], slots first⟩

private theorem begun {xs} (run : Run source start xs) : Trace source (created source start.slots :: xs) := by
  obtain ⟨s, init, trace⟩ := launch source (fun _ => none) rfl .standalone
  have eq : first = s := ok_injective (show ok first = ok s from init)
  subst s; exact trace xs run

private def batch : Batch :=
  ⟨⟨.from [.SessionChanged (row 1)] (by simp; scalar_tac), 0#u64⟩, some (.SessionExited (row 2))⟩

private theorem ending : Capture source start batch 2 :=
  ⟨rfl, by change 0 + 2 ≤ Std.U64.max; scalar_tac, rfl, Nat.zero_le _, fun _ => Iff.rfl⟩

private def waiting : State := ⟨2, 2, [[1, 2]], slots first⟩

private def edit : Batch := ⟨⟨.new _, 2#u64⟩, some (.SessionChanged (row 3))⟩

private theorem renamed : Capture source waiting edit 3 :=
  ⟨rfl, by change 2 + 1 ≤ Std.U64.max; scalar_tac, rfl, by decide, fun _ => Iff.rfl⟩

private theorem valid : Valid source waiting [] 0 0 := by
  have init : Valid source start [] 0 0 := Valid.initial (s := first)
    (by change terminal (put _ "t" _ _ "t") = _; rw [OrderMap.read]; rfl)
    ⟨rfl, rfl, le_rfl, by simp, fun _ => rfl⟩
  exact init.grant 2 2 ending.later ending.locked

theorem quiet :
    ∃ xs, Trace source xs ∧ (rows xs).map Observation.row =
      [Pages.project (row 0), Pages.project (row 1), Pages.project (row 2)] ∧
      (sent xs).map Prod.snd = [.SessionCreated (row 0), .SessionChanged (row 1), .SessionExited (row 2)] := by
  obtain ⟨_, m, a, next⟩ := valid.consume (left := []) (tail := [2]) (right := []) (p := 1#u64) rfl
  obtain ⟨_, n, b, _⟩ := next.consume (left := []) (tail := []) (right := []) (p := 2#u64) rfl
  have run : Run source waiting [.summary (source.item m 2 1 (row 1)), .summary (source.item n 2 2 (row 2))] :=
    .consume (left := []) (right := []) (tail := [2]) rfl a
      (.consume (left := []) (right := []) (tail := []) rfl b .stop)
  exact ⟨_, begun (granted ending run), rfl, rfl⟩

private def stopped (i : Nat) : sealed.Session :=
  ⟨"t", if i < 3 then "old" else "new", .Keep, some "end", some (.Code 0#i32), .new _, .Latest,
    none, ⟨(), .new _⟩, .new _, ⟨false, none, none⟩,
    .Live ⟨⟨0#u64, 1#u64⟩, none, false, ⟨80#u16, 24#u16, none, none⟩⟩⟩

private theorem kept (xs : List Action) : Retained source.history 2 stopped xs := by
  constructor
  · intro i _ _
    exact .label (p := ⟨"t", if i + 1 < 3 then "old" else "new"⟩) rfl
  · intro i lower _
    simp only [source, Function.comp_apply, row, show i ≠ 0 by omega, show i ≠ 1 by omega, ite_false]
    rfl

private theorem member {st used high prior} (v : Valid source st used high prior) :
    Publication.terminal (erase st.slots "t") = some 9#u64 := by
  obtain ⟨s, found, saved⟩ := v.live
  rw [listed]
  change terminal (st.slots "t") = some s at found
  rw [found]
  exact congrArg some saved.shared

open ExitSchedule in
theorem overtaken (key : Std.U64) :
    ∃ xs, Trace source xs ∧ Follows source.history 0 (rows xs) ∧
      Schedule "t" true (some (row 2)) (.finished (some key) false) [some key] .removed (ExitChoice.raw xs) ∧
      Retained source.history 2 stopped xs ∧
      V2.ExitOrder.Contract "t" true
        ((V2.Publication.publications 0 ((sent xs).map Publication.Trace.observe)).map V2.Publication.Numbered.event) ∧
      (ExitChoice.raw xs).map Prod.snd = [.SessionCreated (row 0), .SessionChanged (row 3),
        .SessionChanged (row 1), .SessionExited (row 2), .SessionRemoved "t"] ∧
      (sent xs).map Prod.snd = [.SessionCreated (row 0), .SessionChanged (row 3),
        .SessionChanged (row 3), .SessionExited (row 3), .SessionRemoved "t"] := by
  have issued : Valid source ⟨3, 3, [[3], [1, 2]], slots first⟩ [] 0 0 :=
    valid.grant 3 1 renamed.later renamed.locked
  obtain ⟨_, m, a, newer⟩ := issued.consume (left := []) (tail := []) (right := [[1, 2]]) (p := 3#u64) rfl
  obtain ⟨_, n, b, old⟩ := newer.consume (left := [[]]) (tail := [2]) (right := []) (p := 1#u64) rfl
  obtain ⟨_, k, c, completed⟩ := old.consume (left := [[]]) (tail := []) (right := []) (p := 2#u64) rfl
  have winner : (terminal (k "t")).map Slot.shared = some 9#u64 := (listed k "t").symm.trans (member completed)
  have take := (retire k "t").1
  rw [winner] at take
  let gone := withdrawn k "t"
  have stale := (reject gone (row 3) 9#u64 4#u64 (by
    change (terminal (withdrawn k "t" "t")).map Slot.shared ≠ _
    simp [(retire k "t").2.1])).1
  have after : Gone source gone [.event (erase gone) (.SessionRemoved "t")] :=
    .raw (by simp [Other]) (.delayed (row := row 3) rfl stale .stop)
  let delayed : Batch := ⟨⟨.new _, 3#u64⟩, some (.SessionChanged (row 4))⟩
  have final : Capture source ⟨3, 3, [[], []], k⟩ delayed 4 :=
    ⟨rfl, by change 3 + 1 ≤ Std.U64.max; scalar_tac, rfl, by change 3 ≤ 4; decide, fun _ => Iff.rfl⟩
  have run : Run source ⟨3, 3, [[3], [1, 2]], slots first⟩
      [.summary (source.item m 3 3 (row 3)), .summary (source.item n 3 1 (row 3)),
       .summary (source.item k 3 2 (row 3)), .event (erase gone) (.SessionRemoved "t")] :=
    .consume (left := []) (right := [[1, 2]]) (tail := []) rfl a
      (.consume (left := [[]]) (right := []) (tail := [2]) rfl b
        (.consume (left := [[]]) (right := []) (tail := []) rfl c (granted final (.take take after))))
  have trace := begun (granted ending (granted renamed run))
  let q := ExitBatch.Batch.mk key (.from [.SessionChanged (row 1)] (by simp; scalar_tac)) (row 2)
  have observed : ExitBatch.Observed "t" q := by
    refine ⟨rfl, rfl, rfl, fun e h => ?_⟩
    obtain rfl := List.mem_singleton.mp h
    trivial
  have born : Schedule "t" true (some (row 2)) .running [] .listed
      [(erase start.slots, .SessionCreated (row 0))] := .create (s := row 0) rfl rfl _
  have installed := born.install observed rfl (Publication.critical _ _ _ _)
  have interleave := installed.offer (m := erase m) (e := .SessionChanged (row 3)) trivial
    (by simp [Publication.visible, show Publication.terminal (erase m "t") = some 9#u64 from member newer])
  have drained := interleave.drain (by simp [q]) (erase n)
    (by simp [Publication.visible, show Publication.terminal (erase n "t") = some 9#u64 from member old])
  have ended := drained.finish (erase k)
  have fits : "t".toByteArray.size ≤ Std.U32.max := by
    have : "t".toByteArray.size = 1 := by decide
    scalar_tac
  obtain ⟨_, _, request, _, _, _, expiry⟩ := AttachmentEnd.contenders (toStr "t" fits) key
  have ticket := ended.request (key := some key) (decodeStr_toStr _ _) request
    (by simp [Stage.phase]) rfl (.inr ⟨_, rfl, expiry⟩)
  let live : lifecycle.State := ⟨fun _ => some (.Standalone 9#u64)⟩
  have found : Publication.terminal (Publication.slots live "t") = some 9#u64 := by
    unfold Publication.slots
    rw [dite_eq_left fits]
    rfl
  have work := Publication.withdraw ExitBatch.empty "t" (some key) (Publication.terminal (Publication.slots live "t"))
    8#u64 false
  have schedule := (ticket.take (gate := some key) (by simp) found work trivial).removed (erase gone)
  have actual := ExitChoice.order trace.refinement (kept _) schedule
  exact ⟨_, trace, trace.follows, schedule, kept _, (V2.ExitOrder.order actual 0).2, rfl, rfl⟩

end OrderExample
