module
public import Charges.Types
public import Charges.Values
@[expose] public section
open Aeneas Aeneas.Std Result readtext

noncomputable section

def core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.next
    (bs : List Std.U8) := ok (bs.head?, bs.tail)

def core.str.Str.bytes (s : Str) := ok s.val

def proto.frame.json_char_len (c : Char) : Result Std.Usize :=
  UScalar.tryMk .Usize ((String.utf8EncodeChar c).map
    (fun b => byteCosts[b.toNat]?.getD 0)).sum

namespace readtext

def word (n : Nat) : Std.Usize := .ofNatCore (n % 2^UScalarTy.Usize.numBits)
  (Nat.mod_lt _ (by positivity))

def json_len.BYTE_LENGTHS : Result (Std.Array Std.Usize 256#usize) :=
  ok (.make 256#usize (byteCosts.map word) (by simp only [List.length_map, show byteCosts.length = 256 by decide +kernel]; simp))

end readtext
