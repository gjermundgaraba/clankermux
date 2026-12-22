import OrderSlot
import Publication

open Aeneas Aeneas.Std Result order order.runner OrderSlot

namespace OrderMap

abbrev Slots := order.Map PublishEntry

inductive Home where
  | standalone
  | command (done : Option Completion)

def Home.entry : Home → Slot → PublishEntry
  | .standalone, s => .Standalone s
  | .command done, s => .Command (some s) () done

def terminal : Option PublishEntry → Option Slot
  | none => none
  | some (.Standalone s) => some s
  | some (.Command t ..) => t

def put (m : Slots) (id : String) (home : Home) (s : Slot) : Slots :=
  order.Map.write m id (some (home.entry s))

theorem read (m : Slots) (id : String) (home : Home) (s : Slot) :
    put m id home s id = some (home.entry s) := by simp [put, order.Map.write]

theorem untouched (m : Slots) (id : String) (home : Home) (s : Slot) (other : String)
    (ne : other ≠ id) : put m id home s other = m other := by simp [put, order.Map.write, ne]

private theorem same {m : Slots} {id value} (h : m id = value) : order.Map.write m id value = m := by
  funext k
  by_cases eq : k = id <;> simp [order.Map.write, eq, h]

theorem install (m : Slots) (id : String) (home : Home) (handle : Std.U64) (row : Row) :
    ∃ s, Slot.new handle = ok s ∧ Saved s handle 0 0 row ∧
      Registry.insert_entry ⟨m, none⟩ id (home.entry s) (some row) =
        ok ⟨put m id home s, some (.SessionCreated row)⟩ := by
  obtain ⟨s, call, init⟩ := initial handle row
  exact ⟨s, call, init, by simp [Registry.insert_entry, order.Map.insert, Registry.publish, put]⟩

theorem pipe (m : Slots) (id : String) :
    Registry.insert_entry ⟨m, none⟩ id (.Command none () none) none =
      ok ⟨order.Map.write m id (some (.Command none () none)), none⟩ := by
  simp [Registry.insert_entry, order.Map.insert]

def offer (exit : Bool) (row : Row) : Offer :=
  if exit then .SessionExited row else .SessionChanged row

theorem upsert {m : Slots} {home : Home} {s t : Slot} {source : Std.U64}
    {position : Std.U64} {row sent : Row} (exit : Bool)
    (listed : m row.id = some (home.entry s)) (current : s.shared = source)
    (choice : s.select position row = ok (t, sent)) :
    Registry.publish_summary ⟨m, none⟩ source position (offer exit row) =
      ok ⟨put m row.id home t, some (offer exit sent)⟩ := by
  cases exit <;> cases home <;>
    simp [Registry.publish_summary, offer, order.key, order.Map.get_mut, listed, put,
      Home.entry, PublishEntry.slot_mut, core.option.Option.as_mut, Arc.ptr_eq, current,
      choice, Registry.publish]

theorem reject (m : Slots) (row : Row) (source position : Std.U64)
    (stale : (terminal (m row.id)).map Slot.shared ≠ some source) :
    Registry.publish_summary ⟨m, none⟩ source position (.SessionChanged row) = ok ⟨m, none⟩ ∧
    Registry.publish_summary ⟨m, none⟩ source position (.SessionExited row) = fail .assertionFailure := by
  cases listed : m row.id with
  | none => simp [Registry.publish_summary, order.key, order.Map.get_mut, listed, same listed, massert]
  | some e =>
    rw [listed] at stale
    rcases e with s | ⟨_ | s, _, _⟩ <;>
      simp [terminal] at stale <;>
      simp [Registry.publish_summary, order.key, order.Map.get_mut, listed, PublishEntry.slot_mut,
        core.option.Option.as_mut, Arc.ptr_eq, stale, same listed, massert]

def remainder : Option PublishEntry → Option PublishEntry
  | some (.Command _ _ (some ⟨true⟩)) => some (.Command none () (some ⟨true⟩))
  | _ => none

def withdrawn (m : Slots) (id : String) := order.Map.write m id (remainder (m id))

theorem retire (m : Slots) (id : String) :
    Registry.retire ⟨m, none⟩ id = ok ((terminal (m id)).map Slot.shared, ⟨withdrawn m id, none⟩) ∧
      terminal (withdrawn m id id) = none ∧ (∀ k, k ≠ id → withdrawn m id k = m k) := by
  refine ⟨?_, ?_, fun k ne => by simp [withdrawn, order.Map.write, ne]⟩
  · cases listed : m id with
    | none => simp [Registry.retire, order.Map.get_mut, listed, withdrawn, terminal, remainder]
    | some e =>
      rcases e with s | ⟨_ | s, _, _ | ⟨_ | _⟩⟩ <;>
        simp [Registry.retire, order.Map.get_mut, listed, order.Map.remove, withdrawn,
          same listed, terminal, remainder, PublishEntry.terminal, core.option.Option.as_ref,
          core.option.Option.is_some_and, core.option.Option.map, core.option.Option.take,
          Registry.retire.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompletionBool.call_once,
          Registry.retire.closure_1.Insts.CoreOpsFunctionFnOnceTupleSlotU64.call_once,
          core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.OptionShared0T.cloned, entry.core.option.OptionShared0T.cloned,
          core.clone.impls.CloneU64.clone]
  · simp [withdrawn, order.Map.write]
    rcases m id with _ | (_ | ⟨_, _, _ | ⟨_ | _⟩⟩) <;> rfl

end OrderMap
