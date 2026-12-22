import OrderActions
import OrderLedger
import OrderMap

open Aeneas Aeneas.Std Result order OrderLedger OrderMap OrderSlot
open ExitChoice V2.Summary

namespace OrderState

structure Source where
  id : String
  handle : Std.U64
  history : Nat → V2.Session
  row : Nat → Row
  stamp : Nat → Nat
  exited : Nat → Bool
  finish : Nat
  key : ∀ i, (history i).id = id
  sample : ∀ i, Pages.project (row i) = (history i).view false
  origin : stamp 0 = 0
  ordered : StrictMono stamp
  ended : ∀ i, exited i → stamp i = finish

theorem Source.identifier (src : Source) (i : Nat) : (src.row i).id = src.id :=
  (congrArg V2.Session.id (src.sample i)).trans (src.key i)

def Source.At (src : Source) (now issued : Nat) : Prop :=
  ∀ i, src.stamp i ≤ now ↔ i ≤ issued

theorem Source.atStamp (src : Source) (i : Nat) : src.At (src.stamp i) i :=
  fun _ => src.ordered.le_iff_le

def erase (m : Slots) : ExitSchedule.Map := fun id =>
  match m id with
  | none => none
  | some (.Standalone s) => some (.Standalone s.shared)
  | some (.Command t _ d) => some (.Command (t.map Slot.shared) () (d.map fun c => ⟨c.unsaved⟩))

theorem listed (m : Slots) (id : String) :
    Publication.terminal (erase m id) = (terminal (m id)).map Slot.shared := by
  simp only [erase]
  rcases m id with _ | (_ | _) <;> rfl

def Source.kind (src : Source) (i : Nat) : Kind := if src.exited i then .exited else .changed

def Source.item (src : Source) (m : Slots) (cut i : Nat) (sent : Row) : Choice :=
  ⟨erase m, src.kind i, ⟨cut, src.stamp i, false⟩, src.row (src.stamp i), sent⟩

structure State where
  now : Nat
  issued : Nat
  pending : Batches
  slots : Slots

structure Valid (src : Source) (st : State) (used : List Nat) (high prior : Nat) : Prop where
  allocated : Ledger st.issued st.pending used
  tracked : Within used high
  current : src.At st.now st.issued
  seen : src.At prior high
  earlier : prior ≤ st.now
  live : ∃ s, terminal (st.slots src.id) = some s ∧ Saved s src.handle used.length high (src.row prior)

theorem Valid.initial {src : Source} {m : Slots} {s}
    (here : terminal (m src.id) = some s) (saved : Saved s src.handle 0 0 (src.row 0)) :
    Valid src ⟨0, 0, [], m⟩ [] 0 0 := by
  have zero := src.atStamp 0
  rw [src.origin] at zero
  exact ⟨empty, List.nil_subset _, zero, zero, le_rfl, s, here, saved⟩

theorem Valid.grant {src st used high prior} (ok : Valid src st used high prior)
    (cut count : Nat) (later : st.now ≤ cut) (batch : src.At cut (st.issued + count)) :
    Valid src ⟨cut, st.issued + count, List.range' (st.issued + 1) count :: st.pending, st.slots⟩
      used high prior :=
  ⟨OrderLedger.grant ok.allocated count, ok.tracked, batch, ok.seen, ok.earlier.trans later, ok.live⟩

theorem Valid.page {src st used high prior} (valid : Valid src st used high prior) {s t home}
    (here : st.slots src.id = some (Home.entry home s)) {n : Std.U64} (count : n.val = st.issued)
    (visit : s.observe n (src.row st.now) = ok t) :
    Valid src { st with slots := put st.slots src.id home t } used st.issued st.now := by
  have advance := (valid.current high).mp (((valid.seen high).mpr le_rfl).trans valid.earlier)
  obtain ⟨prev, found, saved⟩ := valid.live
  have eq : s = prev := by
    rw [here] at found
    cases home <;> exact Option.some.inj found
  subst prev
  obtain ⟨t', call, next⟩ := OrderSlot.page saved n (src.row st.now) (count.symm ▸ advance)
  cases ok_injective (call.symm.trans visit)
  rw [count] at next
  refine ⟨valid.allocated, raised valid.tracked advance, valid.current, valid.current, le_rfl, t, ?_, next⟩
  simp only [OrderMap.read]; cases home <;> rfl

theorem home {m : Slots} {id s} (found : terminal (m id) = some s) :
    ∃ h : Home, m id = some (h.entry s) := by
  cases eq : m id with
  | none => simp [eq, terminal] at found
  | some e =>
    rw [eq] at found
    cases e with
    | Standalone v => exact ⟨.standalone, by rw [← Option.some.inj found]; rfl⟩
    | Command t _ d => exact ⟨.command d, by rw [show t = some s from found]; rfl⟩

theorem Valid.consume {src st used high prior} (valid : Valid src st used high prior)
    {left right tail} {p : Std.U64} (head : st.pending = left ++ (p.val :: tail) :: right) :
    let rank := max prior (src.stamp p.val)
    let raw := src.row (src.stamp p.val)
    src.stamp p.val ≤ st.now ∧ ∃ m,
      Registry.publish_summary ⟨st.slots, none⟩ src.handle p (offer (src.exited p.val) raw) =
        ok ⟨m, some (offer (src.exited p.val) (src.row rank))⟩ ∧
      Valid src {st with slots := m, pending := left ++ tail :: right} (p.val :: used)
        (max high p.val) rank := by
  intro rank raw
  have allocated := valid.allocated
  rw [head] at allocated
  obtain ⟨ledger, positive, bound, _⟩ := pop allocated
  have issued := (valid.current p.val).mpr bound
  obtain ⟨s, found, saved⟩ := valid.live
  obtain ⟨home, here⟩ := home found
  have chosen : ∃ t, s.select p raw = ok (t, src.row rank) ∧
      Saved t src.handle (p.val :: used).length (max high p.val) (src.row rank) := by
    rcases le_or_gt p.val high with due | later
    · dsimp only [rank]
      rw [Nat.max_eq_left ((valid.seen p.val).mpr due), Nat.max_eq_left due]
      exact substitute saved p raw due (clearance ledger valid.tracked positive due)
    · have late : prior < src.stamp p.val :=
        Nat.lt_of_not_ge (mt (valid.seen p.val).mp (Nat.not_le_of_gt later))
      dsimp only [rank]
      rw [Nat.max_eq_right late.le, Nat.max_eq_right later.le]
      exact advance saved p raw later
  obtain ⟨t, choice, next⟩ := chosen
  have same : raw.id = src.id := src.identifier _
  have call := upsert (src.exited p.val) (show st.slots raw.id = _ from same.symm ▸ here) saved.shared choice
  rw [same] at call
  refine ⟨issued, _, call, ledger, track valid.tracked positive, valid.current, ?_,
    Nat.max_le.mpr ⟨valid.earlier, issued⟩, t, ?_, next⟩
  · intro i
    exact (le_max_iff).trans (((valid.seen i).or (src.atStamp p.val i)).trans le_max_iff.symm)
  · simp only [OrderMap.read]; cases home <;> rfl

end OrderState
