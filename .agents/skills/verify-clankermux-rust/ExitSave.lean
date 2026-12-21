import ExitAdmission
import Parking

open Aeneas Aeneas.Std Result entry.journal.publication Publication

namespace ExitAdmission

structure Routine where
  locked : Nat
  read : Nat
  lookup : Nat
  released : Option Nat
  marked : Bool
  current : ShutdownCheck.Lookup

def Routine.holds (r : Routine) (pos : Nat) :=
  r.locked ≤ pos ∧ ∀ finish ∈ r.released, pos < finish

structure Routine.Ordered (r : Routine) (id : String) (held : Std.U64) (mark : Nat) : Prop where
  acquired : r.locked ≤ r.read
  sampled : r.read ≤ r.lookup
  marked : mark ≤ r.read → r.marked
  absent : mark ≤ r.lookup → r.current id ≠ some held

theorem stale (limit : Nat) (schedule : V2.Parking.Schedule) (stopping changed : Bool)
    (id : String) (held : Std.U64) (r : Routine) (mark : Nat)
    (order : r.Ordered id held mark) (seen : mark ≤ r.read) :
    parking.park_if ShutdownCheck.get (Parking.schedule limit schedule) stopping changed
      r.marked id held r.current = ok none := by
  rw [Parking.parkIf]
  have other := order.absent (seen.trans order.sampled)
  simp [V2.Shutdown.parkTarget, V2.Shutdown.stale, order.marked seen, other]

theorem saveCut (clock : Clock) (lag : Lag) (wake : Bool) (id : String)
    (gate : Option Std.U64) (winner lock : Std.U64) (busy : Bool) (closed cut : Nat)
    {edges : Edges} {events : Pending}
    (observed : ExitBatch.empty.withdraw id gate (some winner) lock busy = ok (edges, events))
    (accepted : clock.time 2 < closed) (passed : closed ≤ cut)
    (empty : (attempt clock lag wake id busy edges events).held cut = false)
    (limit : Nat) (schedule : V2.Parking.Schedule) (stopping changed : Bool) (r : Routine)
    (order : r.Ordered id winner (clock.time (5 + gate.toList.length)))
    (idle : ∀ pos, probe clock edges = some (lock.val, pos) → busy = false → ¬r.holds pos)
    (exclusive : ∀ j ∈ (attempt clock lag wake id busy edges events).child,
      j.id = id → j.lock = lock.val → ∀ pos ∈ j.token.done, ¬r.holds pos)
    (entered : parking.park_if ShutdownCheck.get (Parking.schedule limit schedule) stopping
      changed r.marked id winner r.current = ok (some winner)) :
    ∃ finish ∈ r.released, finish ≤ cut := by
  obtain ⟨pos, read, before, child⟩ :=
    completion clock lag wake id gate winner lock busy closed cut observed accepted passed empty
  have step : pos = clock.time (9 + gate.toList.length) := by
    rw [withdraw] at observed
    cases ok_injective observed
    cases gate <;> exact (congrArg Prod.snd (Option.some.inj read)).symm
  have early : r.read < clock.time (5 + gate.toList.length) := by
    by_contra! late
    rw [stale limit schedule stopping changed id winner r _ order late] at entered
    cases ok_injective entered
  have started := order.acquired.trans (Nat.le_of_lt (early.trans
    (clock.mono _ (9 + gate.toList.length) (by omega))))
  rw [← step] at started
  have cross : ∃ atLock, pos ≤ atLock ∧ atLock ≤ cut ∧ ¬r.holds atLock := by
    cases h : busy
    · exact ⟨pos, le_rfl, before, idle pos read h⟩
    · obtain ⟨j, member, key, same, _, time, done, later, last⟩ := child h
      exact ⟨time, later.le, last, exclusive j member key same time done⟩
  obtain ⟨time, later, last, free⟩ := cross
  by_contra! pending
  exact free ⟨started.trans later, fun f mem => last.trans_lt (pending f mem)⟩

end ExitAdmission
