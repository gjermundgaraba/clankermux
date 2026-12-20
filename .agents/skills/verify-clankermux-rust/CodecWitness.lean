import CodecWriter
import CodecNamed

open Aeneas Aeneas.Std Result

namespace Codec.Example

def control (c : gate.Connection) := {c with access := gate.Access.Control}

def live : gate.PendingMap := ⟨⟨[(9#i64,1#u64,0)]⟩,1#u64⟩
def entry : Entries := [("id", .Number ⟨.PosInt 9#u64⟩)]
def bad : Entries := [("id", .Null)]

private theorem bounded (c : gate.Connection) (es : Entries) (fields : V2.Param.Fields)
    (rep : Rep es fields) (noSession : (V2.Json.obj fields).member? "session" = none) :
    Admission.bounded (control c) (request 7#i64 .cancel es) := by
  refine ⟨?_, ?_, ?_⟩
  · change "cancel".toByteArray.size ≤ Std.U32.max
    rw [U32.max_eq]; decide +kernel
  · simp [Admission.small, Admission.authority, control, V2.Authority.scope]
  · simp [request, session es fields rep, noSession, Admission.small]

private theorem fits (v : Atom) : Fits [("id",v)] := by
  intro k x h
  simp at h
  rw [h.1,U32.max_eq]; decide +kernel

theorem won (c : gate.Connection) (d : gate.Decoded) (a : gate.Answers Reply) :
    let call := gate.proto.catalog.Call.Cancel ⟨9#i64⟩
    ∃ x next out, decode entry (fun _ => "") d = ok x ∧
      gate.cancelling live 7#i64 ⟨9#i64⟩ =
        ok ((7#i64,some (9#i64,.Cancelled),⟨true⟩),next) ∧
      (Ticket.state next).active 9 = none ∧
      Operation.dispatch (control c) (request 7#i64 .cancel entry) (fun _ => x)
        (fun _ => {a with cancelled := ⟨true⟩}) =
        ok (.dispatched (some (operand entry)) 7#i64 call out (Operation.attempted 7#i64 out)) ∧
      Operation.read 7#i64 out = ⟨7,.reply ⟨true⟩,c.subscribed⟩ ∧
      Producer.produced (codec.pair ⟨7#i64,⟨true⟩⟩ ())
        (V2.Payload.replyObject 7 (.obj [("cancelled",.bool true)])) ∧
      output 9#i64 .Cancelled "cancelled" := by
  intro call
  have rep : Rep entry [("id",.int 9)] := .cons ⟨rfl,.number (.pos 9#u64)⟩ .nil
  obtain ⟨x,next,out,read,ran,state,sent,_,same,_,done,stop⟩ :=
    issued 7#i64 9#i64 entry _ rep (fits _) rfl (control c)
      (bounded c entry _ rep rfl) rfl live (fun _ => "") d a "cancelled"
  refine ⟨x,next,out,read,ran,?_,sent,same,done.1,(stop rfl).2.1⟩
  have finalState := congrArg Prod.snd state
  change Ticket.state next = V2.Pending.remove (Ticket.state live) 9 at finalState
  simp [finalState, V2.Pending.remove]

theorem malformed (c : gate.Connection) (d : gate.Decoded) (a : gate.Answers Reply) :
    ∃ x why, decode bad (fun _ => "wrong type") d = ok x ∧
      let e : Operation.Reason := (.InvalidRequest, Operation.issueText (.Malformed why))
      Operation.dispatch (control c) (request 7#i64 .cancel bad) (fun _ => x) (fun _ => a) =
        ok (.unknown (some (operand bad)) e (some (7#i64,e))) ∧
      output 7#i64 .InvalidRequest e.2 := by
  have rep : Rep bad [("id",.null)] := .cons ⟨rfl,.null⟩ .nil
  obtain ⟨x,why,h,ran,sent⟩ := invalid 7#i64 .cancel bad _ rep (fits _) (Or.inl ⟨rfl,rfl⟩)
    (fun _ => "wrong type") d (control c) (bounded c bad _ rep rfl) rfl (fun _ => a)
  exact ⟨x,why,h,ran,sent.2.1⟩

end Codec.Example
