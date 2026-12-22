module
public import Settle.Types
public import Departure.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace settle

abbrev alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from

def Connection.begin (self : Connection) (method : Str) (params : Object) :
    Result (core.result.Result Reply ReceiptError × Connection) := do
  let (r,next) ← self.source.begin method params
  ok ((match r with
    | .Ok reply => .Ok ⟨reply.id,reply.rx⟩
    | .Err e => .Err (.Initial e)),{self with source := next})

def Connection.note (self : Connection) (action : Action) :=
  {self with history := self.history ++ [action]}

def Connection.awaited (self : Connection) (rx : Receiver) :
    Result (core.result.Result arrival.Response Unit × Connection) :=
  ok ((match self.answered rx with | none => .Err () | some answer => .Ok answer), self.note (.wait rx))

def Connection.ended (self : Connection) :=
  ok (self.endedWith.map ReceiptError.Ended,self.note .status)

def Connection.typed (self : Connection) (v : Value) :
    Result (core.result.Result Typed Std.Usize × Connection) :=
  ok ((match self.parse v with | .error e => .Err e | .ok data => .Ok data),self.note (.decode v))
