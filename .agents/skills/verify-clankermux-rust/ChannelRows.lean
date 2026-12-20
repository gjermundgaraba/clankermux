import ChannelTable
import V2.Channels

open Aeneas Aeneas.Std Result gate
open V2.Channels

namespace Slots

def row (p : Row) := (p.1.bv, p.2.id.val, Admission.handle p.2)

def view (c : Connection) : Rows := c.channels.entries.map row

private theorem key (a b : Std.U32) : (a.bv == b.bv) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h), congrArg UScalar.bv⟩

theorem slotView (c : Connection) (ch : Std.U32) :
    atKey (view c) ch.bv = (existing c ch).map fun h => (h.id.val, Admission.handle h) := by
  simp only [atKey, view, List.find?_map, Option.map_map, existing, Function.comp_def, row, key]

theorem erased (c : Connection) (ch : Std.U32) :
    view (erase c ch) = dropKey (view c) ch.bv := by
  simp only [view, erase, withRows, dropKey, List.filter_map, Function.comp_def, row,
    bne, key]

theorem used (c : Connection) (ch : Std.U32) (h : Handle) :
    view (store c ch h) = install (view c) ch.bv h.id.val (Admission.handle h) := by
  rw [install, ← erased]
  rfl

theorem retained (c : Connection) : view (sweep c) = retain (view c) := by
  simp only [retain, view, List.filter_map]
  rfl

theorem removed (c : Connection) (ch : Std.U32) :
    ∃ prev rest, c.withdraw ch = ok (prev, rest) ∧
    (prev.map fun h => (h.id.val, Admission.handle h)) = atKey (view c) ch.bv ∧
    view rest = dropKey (view c) ch.bv ∧ existing rest ch = none :=
  ⟨_, _, withdraw c ch, (slotView c ch).symm, erased c ch, gone c ch⟩

end Slots
