import V2.Decoder
import V2.Connection

namespace V2.Client.Greeting

def offer (name version : String) (engine : Option String) : Connection.Hello :=
  ⟨⟨name,version⟩,engine,Connection.defaultCapabilities⟩

inductive Failure (S E : Type) where
  | wire (e : FrameError)
  | unexpected (k : FrameKind)
  | invalid (k : FrameKind) (e : E)
  | server (e : S)

variable {W S E : Type}

def first (welcome : WireBytes → Except E W) (error : WireBytes → Except E S) :
    Decoder.Observation → Except (Failure S E) (Option W)
  | .failed e => .error (.wire e)
  | .pending => .ok none
  | .frame h bytes =>
    match h.kind with
    | .welcome =>
      match welcome bytes with
      | .ok w => .ok (some w)
      | .error e => .error (.invalid .welcome e)
    | .error =>
      match error bytes with
      | .ok s => .error (.server s)
      | .error e => .error (.invalid .error e)
    | other => .error (.unexpected other)

def compliant (channel : BitVec 32) (version : Nat) :=
  channel = 0 ∧ version = protocolVersion

theorem accepts (welcome : WireBytes → Except E W) (error : WireBytes → Except E S)
    (h : Header) (bytes : WireBytes) (w : W) :
    first welcome error (.frame h bytes) = .ok (some w) ↔
      h.kind = .welcome ∧ welcome bytes = .ok w := by
  cases h with
  | mk k channel len =>
    cases k <;> simp [first]
    · cases welcome bytes <;> simp
    · cases error bytes <;> simp

theorem notChecked (welcome : WireBytes → Except E W) (error : WireBytes → Except E S)
    (bytes : WireBytes) (w : W) (ch len : BitVec 32) (version : W → Nat)
    (parsed : welcome bytes = .ok w) (mismatch : ch ≠ 0 ∨ version w ≠ protocolVersion) :
    ¬compliant ch (version w) ∧ first welcome error (.frame ⟨.welcome,ch,len⟩ bytes) = .ok (some w) := by
  refine ⟨?_,(accepts ..).2 ⟨rfl,parsed⟩⟩
  exact fun legal => mismatch.elim (· legal.1) (· legal.2)

def transmit (write flush : Option E) : Option E × Bool :=
  if write.isSome then (write,false) else (flush,true)

theorem noFlush (e : E) (flush : Option E) :
    transmit (some e) flush = (some e,false) := by rfl

end V2.Client.Greeting
