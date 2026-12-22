import V2.Greeting

namespace V2.Client.Pump

inductive Cause (R E : Type) where
  | protocol (error : FrameError)
  | routed (error : R)
  | io (error : E)
  | closed

inductive Decision (R E : Type) where
  | stopped
  | next
  | endLoop (why : Cause R E)

variable {R E : Type}

def refill : Option (Except E WireBytes) → Decision R E
  | none => .stopped
  | some (.error e) => .endLoop (.io e)
  | some (.ok []) => .endLoop .closed
  | some (.ok (_ :: _)) => .next

def dispatch : Option R → Decision R E
  | none => .next
  | some e => .endLoop (.routed e)

def receive (stopped : Bool) (seen : Decoder.Observation) (route : Header → WireBytes → Option R)
    (input : Option (Except E WireBytes)) : Decision R E :=
  if stopped then .stopped else
  match seen with
  | .failed e => .endLoop (.protocol e)
  | .frame h bytes => dispatch (route h bytes)
  | .pending => refill input

def write (dequeued : Option Bool) (completion : Option (Option E × Option E)) :
    Decision R E × Bool :=
  match dequeued with
  | none => (.stopped,false)
  | some false => (.endLoop .closed,false)
  | some true =>
    match completion with
    | none => (.stopped,false)
    | some (write,flush) =>
      let (result,tried) := Greeting.transmit write flush
      (match result with | none => .next | some e => .endLoop (.io e),tried)

theorem buffered (h : Header) (xs : WireBytes) (route : Header → WireBytes → Option R)
    (input : Option (Except E WireBytes)) :
    receive false (.frame h xs) route input = dispatch (route h xs) := rfl

theorem finished (bytes : Option Bool) (completion : Option (Option E × Option E)) :
    (write (R := R) bytes completion).1 = .next ↔ bytes = some true ∧ completion = some (none,none) := by
  rcases bytes with _ | _ | _ <;> simp [write]
  rcases completion with _ | ⟨w,f⟩
  · simp
  cases w <;> cases f <;> simp [Greeting.transmit]

end V2.Client.Pump
