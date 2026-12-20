import OutputTurn
import WaitTickets

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (history cursor)

namespace Wait

def Spawned (p : gate.PendingMap) (id : Std.I64) (stop : Nat) (w : Waiter)
    (timeout : Option Std.U64) (pos : StreamCursor) (c : gate.Claim) (after : gate.PendingMap) : Prop :=
  let ns := (timeout.map UScalar.val).map (1000000 * ·)
  let armed := some (w, ns)
  gate.arm_send (some ⟨.Ok w,timeout⟩) = ok (.Ok armed) ∧
  Ticket.initiate p id stop armed = ok (some (c, stop), after) ∧
  gate.after_write id pos armed (some (c, stop)) (.Ok ()) = ok (.Spawn (c, stop) w ns pos)

def Replied (id : Std.I64) (pos : StreamCursor) (c : gate.Claim) (after : gate.PendingMap)
    (result : Waited) : Prop :=
  let reply : Ticket.Answer (gate.Sent StreamCursor Waited) := .Ok ⟨pos,some result⟩
  gate.sent pos (.Ok result) = ok reply ∧
  ∃ final, gate.finish after c reply = ok (some (id,reply),final) ∧
    (Ticket.state final).active id.val = none

open Ticket in
theorem spawn (p : gate.PendingMap) (id : Std.I64) (stop : Nat) (w : Waiter)
    (timeout : Option Std.U64) (pos : StreamCursor) (room : p.serial.val < Std.U64.max) :
    ∃ c after, Spawned p id stop w timeout pos c after ∧
      ∀ result, Replied id pos c after result := by
  obtain ⟨c,after,registered,_,spec⟩ := register p id stop room
  obtain ⟨claimed,stateEq⟩ := Prod.mk.inj spec
  refine ⟨c,after,⟨?_,?_,?_⟩,?_⟩
  · simpa only [Option.map_map,Function.comp_def] using Ticket.arm (some ⟨.Ok w,timeout⟩)
  · simp [initiate,queue,V2.Pending.cancellable,registered]
  · simp [gate.after_write,core.result.Result.is_err]
  intro result
  let sent : gate.Sent StreamCursor Waited := ⟨pos,some result⟩
  obtain ⟨res,final,completed,agree,passed,_⟩ := Ticket.finish after c (.Ok sent)
  rw [stateEq,claimed] at agree
  have matched : terminal res = [.answer id.val] := by
    simpa [V2.Pending.register,V2.Pending.finish,Ticket.outcome] using congrArg Prod.fst agree
  refine ⟨waited pos (.Ok result),final,?_,?_⟩
  · obtain _|⟨key,out⟩ := res
    · contradiction
    obtain ⟨rfl,rfl⟩ := passed key out rfl
    have same : c.id = id := IScalar.eq_of_val_eq (congrArg V2.Pending.Claim.id claimed)
    rw [same] at completed
    exact completed
  · rw [show state final = _ from congrArg Prod.snd agree]
    simp [V2.Pending.finish,V2.Pending.remove]

end Wait
