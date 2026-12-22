namespace V2.Client.Settlement

inductive Failure (B E C : Type) where
  | localError (e : B)
  | server (e : E)
  | ended (reason : C)
  | closed
  | malformed (method : String) (reason : C)

variable {B E C V D : Type}

def finish (status : Option C) : Option (Except E V) → Except (Failure B E C) V
  | none => .error (match status with | none => .closed | some e => .ended e)
  | some (.error e) => .error (.server e)
  | some (.ok value) => .ok value

def request (start : Except B Nat) (answers : Nat → Option (Except E V)) (status : Option C) :
    Except (Failure B E C) V :=
  match start with
  | .error e => .error (.localError e)
  | .ok endpoint => finish status (answers endpoint)

def call (method : String) (reply : Except (Failure B E C) V) (decode : V → Except C D) :
    Except (Failure B E C) D :=
  match reply with
  | .error e => .error e
  | .ok value =>
    match decode value with
    | .error e => .error (.malformed method e)
    | .ok result => .ok result

theorem delivered (answer : Except E V) (a b : Option C) :
    finish (B := B) a (some answer) = finish b (some answer) := by
  cases answer <;> rfl

theorem missing (answers : Nat → Option (Except E V)) (key : Nat) (status : Option C)
    (dropped : answers key = none) :
    request (B := B) (.ok key) answers status =
      .error (match status with | none => .closed | some e => .ended e) := by
  simp [request,dropped,finish]

theorem parsed (method : String) (reply : Except (Failure B E C) V)
    (decode : V → Except C D) (value : D) :
    call method reply decode = .ok value ↔ ∃ raw, reply = .ok raw ∧ decode raw = .ok value := by
  cases reply with
  | error => simp [call]
  | ok raw => cases eq : decode raw <;> simp [call,eq]

end V2.Client.Settlement
