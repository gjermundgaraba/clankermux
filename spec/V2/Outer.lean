import V2.Wire

namespace V2.Client.Outer

inductive Shape where
  | csi (flag : Option (BitVec 8)) (middle : WireBytes) (last : BitVec 8)
  | osc (number : WireBytes)
  | dcs (code : WireBytes)
  | apc (kind : Option (BitVec 8))
  deriving DecidableEq

def isString : Shape → Bool
  | .csi .. => false
  | _ => true

abbrev Pending := List (Shape × Nat)

def arm (enabled : Bool) (pending : Pending) (q : Shape) (atNs : Nat) : Pending :=
  if enabled then pending ++ [(q,atNs)] else pending

def live (now : Nat) (pending : Pending) := pending.filter (fun p => now - p.2 < 2000000000)

def strings (pending : Pending) := pending.any (fun p => isString p.1)

def consume (q : Shape) : Pending → Option Pending
  | [] => none
  | x :: xs => if x.1 = q then some xs else (consume q xs).map (x :: ·)

structure UnitData where
  bytes : WireBytes
  signature : Option Shape

def filter (pending : Pending) (sent : WireBytes) : List UnitData → Pending × WireBytes
  | [] => (pending,sent)
  | u :: us =>
    match u.signature.bind (fun q => consume q pending) with
    | none => filter pending (sent ++ u.bytes) us
    | some rest => filter rest sent us

def remember (time : Nat → Nat) (pos : Nat) (pending : Pending) : List UnitData → Pending
  | [] => pending
  | u :: us =>
    let next := match u.signature with | none => pending | some q => pending ++ [(q,time pos)]
    remember time (pos + u.bytes.length) next us

theorem filteredSize (pending : Pending) (out : WireBytes) (parts : List UnitData) :
    (filter pending out parts).2.length ≤ out.length + (parts.flatMap UnitData.bytes).length := by
  induction parts generalizing pending out with
  | nil => simp [filter]
  | cons part rest ih =>
    rw [filter]
    split
    · simpa [Nat.add_assoc] using ih pending (out ++ part.bytes)
    · rename_i remaining _
      have h := ih remaining out
      simp at h ⊢
      omega

theorem once (q : Shape) (a b : Nat) (bytes : WireBytes) :
    filter [(q,a),(q,b)] [] [⟨bytes,some q⟩] = ([(q,b)],[]) ∧
    filter [(q,a)] [] [⟨bytes,some q⟩,⟨bytes,some q⟩] = ([],bytes) := by
  simp [filter,consume]

theorem delayed (q : Shape) (atNs : Nat) (bytes : WireBytes) :
    filter (live (atNs + 1999999999) [(q,atNs)]) [] [⟨bytes,some q⟩] = ([],[]) ∧
    filter (live (atNs + 2000000000) [(q,atNs)]) [] [⟨bytes,some q⟩] = ([],bytes) := by
  have x : live (atNs + 1999999999) [(q,atNs)] = [(q,atNs)] := by
    simp only [live,List.filter_cons,List.filter_nil,decide_eq_true_eq]
    split <;> first | rfl | omega
  have y : live (atNs + 2000000000) [(q,atNs)] = [] := by
    simp only [live,List.filter_cons,List.filter_nil,decide_eq_true_eq]
    split <;> first | rfl | omega
  rw [x,y]
  simp [filter,consume]

end V2.Client.Outer
