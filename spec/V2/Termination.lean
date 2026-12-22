import V2.Outbox

namespace V2.Client.Termination

inductive Reason where
  | other (identity : Nat)
  | closed
  | desync (detail : String)
  deriving DecidableEq

structure Table where
  pending : List (Int × Nat)
  channels : List (Nat × Option Nat)
  events : Option Nat
  ended : Option Reason

structure Attempt where
  channel : Nat
  sender : Nat
  message : String
  deriving DecidableEq

def target (why : Reason) : Nat × Option Nat → Option Attempt
  | (channel,some sender) =>
    match why with
    | .desync msg => some ⟨channel,sender,msg⟩
    | _ => none
  | (_,none) => none

def stop (routes : Table) (why : Reason) : Table × List Attempt :=
  match routes.ended with
  | some _ => (routes,[])
  | none => (⟨[],[],none,some why⟩, routes.channels.filterMap (target why))

theorem winner (s : Table) (why : Reason) :
    (stop s why).1.ended = some (s.ended.getD why) := by
  cases h : s.ended <;> simp [stop,h]

theorem once (s : Table) (first next : Reason) :
    stop (stop s first).1 next = ((stop s first).1,[]) := by
  cases h : s.ended <;> simp [stop,h]

theorem attempted (s : Table) (why : Reason) (a : Attempt) :
    a ∈ (stop s why).2 ↔ s.ended = none ∧ why = .desync a.message ∧
      (a.channel,some a.sender) ∈ s.channels := by
  cases h : s.ended with
  | some _ => simp [stop,h]
  | none =>
    simp only [stop,h,List.mem_filterMap]
    constructor
    · rintro ⟨⟨k,slot⟩,has,got⟩
      cases slot <;> cases why <;> simp [target] at got
      subst a
      exact ⟨trivial,rfl,has⟩
    · rintro ⟨_,rfl,has⟩
      exact ⟨_,has,rfl⟩

end V2.Client.Termination
