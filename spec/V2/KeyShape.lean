import V2.Outer

namespace V2.Client.KeyShape
open Outer

def digit (b : BitVec 8) : Bool := decide (48 ≤ b.toNat ∧ b.toNat ≤ 57)

def intermediate (b : BitVec 8) : Bool := decide (32 ≤ b.toNat ∧ b.toNat ≤ 47)

def flag (b : BitVec 8) : Bool := decide (60 ≤ b.toNat ∧ b.toNat ≤ 63)

def code : WireBytes → WireBytes
  | [] => []
  | b::bs => if 64 ≤ b.toNat ∧ b.toNat ≤ 126 then [b] else b :: code bs

def csi (bytes : WireBytes) : Option Shape := do
  let last ← bytes.getLast?
  let body := bytes.dropLast
  return .csi (body.head?.filter flag) (body.filter intermediate) last

def recognize : WireBytes → Option Shape
  | _ :: k :: tail =>
    if k.toNat = 91 then csi tail
    else if k.toNat = 93 then some (.osc (tail.takeWhile digit))
    else if k.toNat = 80 then some (.dcs (code (tail.dropWhile digit)))
    else if k.toNat = 95 then some (.apc tail.head?)
    else none
  | _ => none

theorem signatures :
    recognize [27,91,63,49,59,50,36,121] = some (.csi (some 63) [36] 121) ∧
    recognize [27,91,49,59,50,82] = some (.csi none [] 82) ∧
    recognize [27,93,49,48,59,63,7] = some (.osc [49,48]) ∧
    recognize [27,80,49,43,114,51,27,92] = some (.dcs [43,114]) ∧
    recognize [27,80,48,43,114,52,27,92] = some (.dcs [43,114]) ∧
    recognize [27,95,71,59,27,92] = some (.apc (some 71)) ∧
    recognize [27,94,71,59,27,92] = none := by decide

end V2.Client.KeyShape
