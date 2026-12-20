import Lean.Data.Json
import V2.SendKeys

open Lean V2.Send

private def stroke (s : Stroke) := Json.mkObj [
  ("key", toJson s.key), ("mods", toJson s.mods), ("text", toJson s.text),
  ("unshifted", toJson (s.unshifted.map String.singleton)), ("shiftConsumed", toJson s.shiftConsumed)]

private def check (name : String) : IO Unit :=
  IO.println (toJson (name, (parseKey name).map stroke)).compress

def main : IO Unit := do
  IO.println (toJson namedKeys).compress
  IO.println (toJson (punctuation.map fun (lo, hi, key) =>
    (String.singleton lo, String.singleton hi, key))).compress
  for name in namedKeys.map Prod.fst ++ ["space"] ++ functionKeys do
    check name
    check ("cTrL+Shift+" ++ name.toUpper)
  for i in [0:160] do
    let c := String.singleton (Char.ofNat i)
    check c
    check ("shift+" ++ c)
  let modifiers := ["ctrl", "shift", "alt", "super"]
  let mut orders := [[]]
  for _ in [:5] do
    for order in orders do
      let stem := String.join (order.map (· ++ "+"))
      check (stem ++ "a")
      check (stem ++ "+")
      for word in order do check (stem ++ word.toUpper ++ "+a")
    orders := orders.flatMap fun order =>
      (modifiers.filter (!order.contains ·)).map (· :: order)
  for name in ["", "ctrl+", "ctrl+++", "++", "+a", "ctrl++a", "ctrl+ +a", "\u0301",
      "shift+space", "ctrl+ ", "Ctrl+alt+Shift+SUPER+F12", "hyper+a", "f0", "f01", "F00012",
      "f13", "f+1", "f-1", "f１２", "f2147483649", "fa", " enter", "tab ", "esC", "e\u0301",
      "É", "shift+é", "K", "☃", "💫", "return", "escape", "control+a", "meta+a", "opt+a",
      "option+a", "cmd+a", "command+a"] do
    check name
