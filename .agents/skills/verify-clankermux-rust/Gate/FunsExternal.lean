module
public import V2.Settings
public import Init.Data.String.Lemmas.Lossy
public import Library
public import Gate.Types
@[expose] public section
open Aeneas Aeneas.Std Result gate
open std.collections.hash.map serde_json.value
noncomputable section

def core.sync.atomic.AtomicBoolAlign1U8.load (b : Bool) (_ : core.sync.atomic.Ordering) := ok b
def tokio.runtime.task.join.JoinHandle.is_finished (b : Bool) := ok b
def alloc.sync.Weak.upgrade {T A : Type} (_ : core.alloc.AllocatorClone A) (s : Option T) := ok s
def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq (s : String) (t : Str) :=
  ok (if h : s.toByteArray.size ≤ Std.U32.max then decide (toStr s h = t) else false)
def U32.Insts.CoreHashHash.hash {H : Type} (_ : core.hash.Hasher H) (_ : Std.U32) (_ : H) :
    Result H := fail .undef
def std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish (_ : Unit) : Result Std.U64 :=
  fail .undef
def std.hash.random.DefaultHasher.Insts.CoreHashHasher.write (_ : Unit) (_ : Slice Std.U8) :
    Result Unit := fail .undef
def std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher (_ : Unit) :
    Result Unit := fail .undef

def I64.Insts.CoreHashHash.hash {H : Type} (_ : core.hash.Hasher H) (_ : Std.I64) (_ : H) :
    Result H := fail .undef

namespace std.collections.hash.map.HashMap
variable {K V S A H : Type}

def clear (_ : HashMap K V S A) : Result (HashMap K V S A) := ok ⟨[]⟩

def get [BEq K]
    (_ : core.cmp.Eq K) (_ : core.hash.Hash K) (_ : core.hash.BuildHasher S H)
    (_ : core.borrow.Borrow K K) (_ : core.hash.Hash K) (_ : core.cmp.Eq K)
    (m : HashMap K V S A) (k : K) :=
  ok ((m.entries.find? fun e => e.1 == k).map Prod.snd)

def insert [BEq K]
    (_ : core.cmp.Eq K) (_ : core.hash.Hash K) (_ : core.hash.BuildHasher S H)
    (m : HashMap K V S A) (k : K) (v : V) :
    Result (Option V × HashMap K V S A) :=
  ok ((m.entries.find? fun e => e.1 == k).map Prod.snd,
    ⟨(k, v) :: m.entries.filter fun e => e.1 != k⟩)

def remove [BEq K]
    (_ : core.cmp.Eq K) (_ : core.hash.Hash K) (_ : core.hash.BuildHasher S H)
    (_ : core.borrow.Borrow K K) (_ : core.hash.Hash K) (_ : core.cmp.Eq K)
    (m : HashMap K V S A) (k : K) :
    Result (Option V × HashMap K V S A) :=
  ok ((m.entries.find? fun e => e.1 == k).map Prod.snd, ⟨m.entries.filter fun e => e.1 != k⟩)
end std.collections.hash.map.HashMap

def std.collections.hash.map.HashMap.values {K V S A : Type} (m : HashMap K V S A) :
    Result (Values K V) := ok ⟨m.entries.map Prod.snd⟩

def std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
    {K V : Type} (i : Values K V) : Result (Option V × Values K V) :=
  ok (i.remaining.head?, ⟨i.remaining.tail⟩)

def seekValue {T F : Type} (p : core.ops.function.FnMut F T Bool) :
    List T → F → Result (Bool × List T)
  | [], _ => ok (false, [])
  | x :: xs, f => do
    let (b, next) ← p.call_mut f x
    if b then ok (true, xs) else seekValue p xs next

@[trait_default]
def core.iter.traits.iterator.Iterator.any.default {K T F : Type}
    (_ : core.iter.traits.iterator.Iterator (Values K T) T)
    (p : core.ops.function.FnMut F T Bool) (i : Values K T) (f : F) :
    Result (Bool × Values K T) := do
  let (found, rest) ← seekValue p i.remaining f
  ok (found, ⟨rest⟩)

def Str.Insts.Serde_jsonValueIndexIndex.index_into (key : Str) (v : Value) :=
  ok (match v with | .object fields => fields key | _ => none)
def Str.Insts.Serde_jsonValueIndexIndex.index_into_mut (_ : Str) (_ : Value) :
    Result (Option Value × (Option Value → Value)) := fail .undef
def Str.Insts.Serde_jsonValueIndexIndex.index_or_insert (_ : Str) (_ : Value) :
    Result (Value × (Value → Value)) := fail .undef

def Shared0T.Insts.Serde_jsonValueIndexIndex.index_into {T : Type}
    (i : serde_json.value.index.Index T) := i.index_into
def Shared0T.Insts.Serde_jsonValueIndexIndex.index_into_mut {T : Type}
    (i : serde_json.value.index.Index T) := i.index_into_mut
def Shared0T.Insts.Serde_jsonValueIndexIndex.index_or_insert {T : Type}
    (i : serde_json.value.index.Index T) := i.index_or_insert

def serde_json.value.Value.Insts.CoreOpsIndexIndexIValue.index {T : Type}
    (i : serde_json.value.index.Index T) (v : Value) (key : T) : Result Value := do
  let field ← i.index_into key v
  ok (field.getD .other)

def serde_json.value.Value.as_str (v : Value) : Result (Option Str) := do
  match v with
  | .text s => do let t ← alloc.string.String.as_str s; ok (some t)
  | _ => ok none

def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne (s : String) (t : Str) :
    Result Bool := do
  let same ← alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s t
  ok (!same)

def gate.alloc.string.String.Insts.CoreConvertFromShared0Str.from (s : Str) : Result String :=
  ok (String.fromUTF8Lossy ⟨((Slice.val s).map (fun b => UInt8.ofNat b.val)).toArray⟩)

def serde_json.value.Value.get {I : Type} (index : serde_json.value.index.Index I)
    (v : Value) (key : I) := index.index_into key v

def serde_json.value.Value.is_object (v : Value) : Result Bool :=
  ok (match v with | .object _ => true | _ => false)

def serde_json.value.Value.as_i64 (v : Value) : Result (Option Std.I64) :=
  ok (match v with
    | .integer i => if -(2^63) ≤ i ∧ i < 2^63 then some ⟨BitVec.ofInt 64 i⟩ else none
    | _ => none)

def serde_json.value.Value.as_u64 (v : Value) : Result (Option Std.U64) :=
  ok (match v with
    | .integer i => if 0 ≤ i ∧ i < 2^64 then some ⟨BitVec.ofNat 64 i.toNat⟩ else none
    | _ => none)

def std.collections.hash.map.HashMapKVRandomStateGlobal.new (K V : Type) :
    Result (HashMap K V std.hash.random.RandomState alloc.alloc.Global) := ok ⟨[]⟩

def std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    (K V : Type) {S : Type} (_ : core.default.Default S) :
    Result (HashMap K V S alloc.alloc.Global) := ok ⟨[]⟩

def std.hash.random.RandomState.Insts.CoreDefaultDefault.default : Result std.hash.random.RandomState := ok ()

namespace gate

abbrev text := alloc.string.String.Insts.CoreConvertFromShared0Str.from

def asSlice (cs : List Char) := alloc.string.String.as_str (String.ofList cs)

def core.char.methods.Char.is_ascii_digit (c : Char) := ok c.isDigit

def core.str.Str.trim (s : Str) := do
  asSlice (V2.Settings.trim (← text s).toList)
def alloc.str.Str.to_ascii_lowercase (s : Str) := do
  ok (← text s).toLower

def decimal : List Char → Option Nat
  | '+' :: ds => if ds.all Char.isDigit then V2.Settings.decimal ds else none
  | ds => if ds.all Char.isDigit then V2.Settings.decimal ds else none

def U16.Insts.CoreStrTraitsFromStrParseIntError.from_str (s : Str) :
    Result (core.result.Result Std.U16 core.num.error.ParseIntError) := do
  let input ← text s
  match decimal input.toList with
  | none => ok (.Err ())
  | some n =>
    if h : n < 2^16 then ok (.Ok (UScalar.ofNatCore _ h)) else ok (.Err ())

def U64.Insts.CoreStrTraitsFromStrParseIntError.from_str (s : Str) :
    Result (core.result.Result Std.U64 core.num.error.ParseIntError) := do
  let input ← text s
  match decimal input.toList with
  | none => ok (.Err ())
  | some n =>
    if h : n < 2^64 then ok (.Ok (UScalar.ofNatCore _ h)) else ok (.Err ())

def core.str.Str.parse {T E : Type} (f : core.str.traits.FromStr T E) := f.from_str

def split : List Char → Nat → Result (List Char × List Char)
  | xs, 0 => ok ([], xs)
  | [], _ + 1 => fail .panic
  | c :: cs, n + 1 => do
    if n + 1 < c.utf8Size then fail .panic
    else
      let (left, right) ← split cs (n + 1 - c.utf8Size)
      ok (c :: left, right)

def core.str.Str.split_at (s : Str) (n : Std.Usize) := do
  let input ← text s
  let (left, right) ← split input.toList n.val
  ok (← asSlice left, ← asSlice right)

def search {F : Type} (p : core.ops.function.FnMut F Char Bool) :
    List Char → F → Nat → Result (Option Std.Usize)
  | [], _, _ => ok none
  | c :: cs, f, n => do
    let (yes, g) ← p.call_mut f c
    if yes then
      if h : n ≤ Std.Usize.max then ok (some (UScalar.ofNatCore n (by scalar_tac)))
      else fail .integerOverflow
    else search p cs g (n + c.utf8Size)

def find {F : Type} (p : core.ops.function.FnMut F Char Bool) (s : Str) (f : F) := do
  search p (← text s).toList f 0

end gate
def alloc.sync.Arc.downgrade {T A : Type} (_ : core.alloc.AllocatorClone A) (s : T) := ok (some s)
def core.sync.atomic.AtomicU64Align8U64.new (v : Std.U64) := ok v
def core.sync.atomic.AtomicU64Align8U64.fetch_add (v _ : Std.U64) (_ : core.sync.atomic.Ordering) := ok v

def gate.retain_table {F S A : Type} (f : core.ops.function.Fn F (Std.U32 × gate.Handle) Bool)
    (table : HashMap Std.U32 gate.Handle S A) (pred : F) : Result (HashMap Std.U32 gate.Handle S A) := do
  let remaining ← table.entries.filterMapM fun row => do
    let accepted ← f.call pred row
    ok (if accepted then some row else none)
  ok ⟨remaining⟩

def gate.core.option.Option.ok_or {T E : Type} (o : Option T) (e : E) : core.result.Result T E :=
  match o with
  | none => .Err e
  | some v => .Ok v
def gate.core.option.Option.or {T : Type} (a b : Option T) : Result (Option T) :=
  ok (a <|> b)
