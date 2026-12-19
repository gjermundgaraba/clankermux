namespace V2

structure Command where
  start : Nat
  output : Option Nat
  «end» : Option Nat
  exit : Option Int
  deriving DecidableEq, Repr

namespace Command

def current (commands : List Command) : Option Command :=
  commands.reverse.find? (·.output.isSome)

theorem latest (commands : List Command) (c : Command) :
    current (commands ++ [c]) = if c.output.isSome then some c else current commands := by
  cases h : c.output.isSome <;> simp [current, h]

end Command
end V2
