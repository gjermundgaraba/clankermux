import DispatchReach
import Conn
open Aeneas Aeneas.Std Result
open V2.Dispatch

namespace Operation
open Rendezvous

variable {T : Type}

theorem envelope (c : gate.Connection) (r : Admission.Request) (raw : Option V2.Json)
    (bounded : Admission.bounded c r) (decode : Operand → gate.Decoded)
    (handler : gate.proto.catalog.Call → gate.Answers T) :
    ∃ first p, c.envelope (.Ok r) (rawInput raw) = ok (.Ok first) ∧
      Admission.decision first = V2.Access.admit (Admission.authority c.access) (Admission.observed c) (Admission.project r) ∧
      route c first decode handler = ok p ∧ reflects c r (decode r.params) handler p ∧
      (immediate p).map value = (receipt (returned c.subscribed r.id p).action).map (fun result => (r.id.val, result)) := by
  obtain ⟨first, admit, _, agrees⟩ := Admission.admit c r bounded
  obtain ⟨p, body, same⟩ := path c r bounded decode handler
  refine ⟨_, p, ?_, agrees, ?_, same, now c r _ handler p same⟩
  · simp [gate.Connection.envelope, admit]
  · simpa [dispatch, admit] using body
end Operation
