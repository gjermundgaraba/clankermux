import V2.KeyRoute
import V2.KeyPrefix

open V2 V2.Client V2.Client.KeyEvent

private def bytes (xs : WireBytes) := String.intercalate "." (xs.map (toString ·.toNat))

private def field : Option WireBytes → String
  | none => "-"
  | some [] => "_"
  | some xs => bytes xs

private def emit (key : BitVec 8) (held : Option WireBytes) (xs : WireBytes) : IO Unit := do
  for strings in [false,true] do
    for flush in [false,true] do
      let (input,_) := KeyPrefix.splitInput flush strings xs
      let (detach, out, armed) := match KeyRoute.route key strings ⟨held,[]⟩ input with
        | .detach sent => (true, sent, none)
        | .proceed next => (false, next.out, next.armed)
      IO.println s!"{key.toNat} {strings} {flush} {field held} {field (some xs)} {input.length} {detach} {field (some out)} {field armed}"

def main : IO Unit := do
  emit 1 none [1,100]
  emit 1 none [1,101]
  let press := sequence "92;5"
  let up := sequence "92;5:3"
  for shortcut in [[28,100], press ++ up ++ sequence "100"] do
    emit 28 none ([97,28,120] ++ shortcut ++ [98])
    emit 28 (some (press ++ up)) ([120] ++ shortcut ++ [98])
  for i in [:256] do
    let b := BitVec.ofNat 8 i
    let encoded := sequence s!"{KeyRoute.control b};197:2"
    emit b none (encoded ++ [100])
    emit b (some [b]) encoded
    emit b none [b,b,65]
    emit 28 (some (press ++ up)) [b,100]
    emit 28 none [97,b,28,100]
  for held in [none, some [28], some press, some (press ++ up)] do
    for a in [[], [97], [28], press, up, sequence "97;1:3", [27,93], [27,91]] do
      for b in [[], [28], press, up, [100], sequence "100;;100", sequence "100;5",
          sequence "100;1:3", [28,100,7], [255,27], [27,91], [226,130]] do
        emit 28 held (a ++ b)
