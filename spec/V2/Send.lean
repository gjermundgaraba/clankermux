import V2.Base64

namespace V2.Send

structure Request where
  text : Option String
  keys : Option (List String)
  data : Option String
  paste : Bool

inductive Payload (Key : Type) where
  | bytes (raw : List UInt8)
  | keys (keys : List Key)

def select (parse : String → Option K) (p : Request) : Option (Payload K) :=
  match p.text, p.keys, p.data with
  | some s, none, none => some (.bytes s.toByteArray.toList)
  | none, some names, none =>
    if p.paste then none else (names.mapM parse).map .keys
  | none, none, some s => (V2.Base64.decode? s).map .bytes
  | _, _, _ => none


structure Encoder (K : Type) where
  mode2004 : Option Bool
  paste : List UInt8 → Bool → Option (List UInt8)
  new : Bool
  key : Nat → K → Option (List UInt8)

def batch (e : Encoder K) (index : Nat) : List K → Option (List UInt8)
  | [] => some []
  | k :: ks => do
    let bytes ← e.key index k
    let rest ← batch e (index + 1) ks
    return bytes ++ rest

def encode (e : Encoder K) (paste : Bool) (payload : Payload K) : Option (List UInt8) :=
  match payload with
  | .bytes bytes => if paste then e.paste bytes (e.mode2004.getD false) else some bytes
  | .keys keys => if e.new then batch e 0 keys else none

end V2.Send
