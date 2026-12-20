module
public import Ref.Types
public import Gate.FunsExternal
public import Library
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section

def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | none => ok (.Break none)
  | some x => ok (.Continue x)

def SharedBStr.Insts.CoreStrPatternPattern.strip_prefix_of (pre s : Str) : Result (Option Str) :=
  if s.val.take pre.val.length = pre.val then
    ok (some (.from (s.val.drop pre.val.length) (by
      rw [List.length_drop]; exact le_trans (Nat.sub_le _ _) s.property)))
  else ok none

def proto.serde_json.value.Value.get {T : Type} (i : proto.serde_json.value.index.Index T)
    (v : serde_json.value.Value) (k : T) := i.index_into k v

namespace proto.Shared0T.Insts.Serde_jsonValueIndexIndex

def index_into {T : Type} (i : serde_json.value.index.Index T) := i.index_into
def index_into_mut {T : Type} (i : serde_json.value.index.Index T) := i.index_into_mut
def index_or_insert {T : Type} (i : serde_json.value.index.Index T) := i.index_or_insert

end proto.Shared0T.Insts.Serde_jsonValueIndexIndex
