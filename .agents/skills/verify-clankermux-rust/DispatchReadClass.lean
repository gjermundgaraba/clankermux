import Dispatch
import SessionSender
open Aeneas Aeneas.Std Result V2.Dispatch

namespace Operation

def listBody (p : entry.proto.message.Page) :=
  V2.Payload.pageObject V2.Payload.sessionObject (Pages.page p)

def sessionBody (s : entry.proto.message.Session) := V2.Payload.sessionObject (Pages.project s)

theorem listed {size r after} (ready : Pages.Ready size r after) (w : entry.pages.Writer)
    (id : Std.I64) (active : Bool) (answers : gate.Answers entry.proto.message.Page) :
    let p : gate.proto.message.ListParams := ⟨after⟩
    ∃ item,
      gate.invoke none active id (.List p) answers =
        ok (.Ok (.Page id), some (some id, .List p, .Direct), active) ∧
      entry.pages.dispatch r w id (.List ⟨p.after⟩) = ok (.Ok (), Pages.trace w [.Page id item]) ∧
      Pages.page item = Pages.model size r p.after ∧ advertised .list id.val listBody (.ok item) := by
  intro p
  obtain ⟨item, run, same, shape⟩ := Pages.listSender ready w id
  refine ⟨item, ?_, run, same, shape⟩
  · simp [gate.invoke, gate.observe, gate.«using», p]

theorem inspected {r : entry.pages.Registry} (valid : Pages.ValidRows r.state)
    (w : entry.pages.Writer) (id : Std.I64) (key : String) {s}
    (found : V2.Pages.inspect (Pages.rows r.state) key = some s)
    (active : Bool) (answers : gate.Answers entry.proto.message.Session) :
    let p : gate.proto.message.SessionParams := ⟨key⟩
    ∃ item,
      entry.pages.dispatch r w id (.Inspect ⟨p.session⟩) = ok (.Ok (), Pages.trace w [.Reply id item]) ∧
      gate.invoke none active id (.Inspect p) {answers with typed := .Ok item} =
        ok (.Ok (.Reply id item), some (none, .Inspect p, .Detail true), active) ∧
      Pages.project item = s ∧ advertised .inspect id.val sessionBody (.ok item) := by
  intro p
  obtain ⟨item, run, same, shape⟩ := Pages.inspectSender valid w id key found
  rw [← same] at shape
  refine ⟨item, run, ?_, same, shape⟩
  · simp [gate.invoke, gate.«using», core.result.Result.Insts.CoreOpsTry.branch, p]

end Operation
