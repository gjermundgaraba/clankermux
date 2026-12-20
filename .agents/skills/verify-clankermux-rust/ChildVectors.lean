import V2.ChildClock

open V2.ChildClock

private def check (c : Civil) (ns : Fin 1000000000) : IO Unit := do
  let stamp := render c ns
  unless parseUTC stamp == some c do throw (IO.userError stamp)
  IO.println s!"{c.year} {c.month} {c.day} {c.hour} {c.minute} {c.second} {ns.val} {stamp}"

def main (args : List String) : IO Unit := do
  let [stamp] := args | throw (IO.userError "expected one session::now sample")
  unless (parseUTC stamp).isSome do throw (IO.userError stamp)
  for y in [0:10000] do
    check ⟨y, 1, 2, 12, 34, 56⟩ 0
  for y in [1900, 2000, 2024, 9998] do
    for m in [1:13] do
      for ns in ([0, 1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 999999999] :
          List (Fin 1000000000)) do
        check ⟨y, m, lastDay y m, 23, 59, 59⟩ ns
