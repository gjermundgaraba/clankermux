module
public import Arrival.Types
public import Inbox.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace arrival

abbrev alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from

abbrev Response := core.result.Result serde_json.value.Value proto.message.ErrorMessage
abbrev Parser := Decode Frame (proto.message.Reply serde_json.value.Value) proto.message.ErrorMessage proto.message.Numbered
abbrev Pending := Remaining (Endpoint Response)
abbrev Calls := Log Response

def channel (n : Std.Usize) (e : Pair) : Result (Port × Std.Usize) :=
  ok (⟨e.sender,some n.val⟩,e.sender.key)

def EndpointResultValueErrorMessage.complete (tx : Endpoint Response) (r : Response) (seen : Calls) : Result Calls :=
  ok (seen ++ [(tx.key,r,tx.accepted r)])

def RemainingEndpointResultValueErrorMessage.remove (s : Pending) (k : Std.I64) :
    Result (Option (Endpoint Response) × Pending) :=
  ok ((s.find? fun p => p.1 == k).map Prod.snd,s.filter fun p => p.1 != k)

def Port.post (s : Port) (e : proto.message.Numbered) (n w : Std.Usize) (seen : Posted) :
    Result (core.result.Result Unit (SendError proto.message.Numbered) × Posted) := do
  let (reply,posts) ← inbox.Sender.send s e n w seen
  ok ((match reply with
    | .Ok () => .Ok ()
    | .Err .Closed => .Err .Closed
    | .Err (.Full event) => .Err (.Full event)),posts)

def decoded {A : Type} : Except Std.Usize A → Result (core.result.Result A Error)
  | .error reason => ok (.Err (.Decode reason))
  | .ok data => ok (.Ok data)

def Frame.reply (f : Frame) (p : Parser) := decoded (p.reply f)
def Frame.error (f : Frame) (p : Parser) := decoded (p.error f)
def Frame.event (f : Frame) (p : Parser) := decoded (p.event f)
