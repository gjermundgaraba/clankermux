module
public import Model.Funs
public import Order.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section

namespace order

abbrev core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :=
  @entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch T

abbrev core.option.OptionShared0T.cloned {T : Type} := @entry.core.option.OptionShared0T.cloned T

abbrev proto.message.Session.Insts.CoreCloneClone.clone :=
  entry.proto.message.Session.Insts.CoreCloneClone.clone

def key (row : proto.message.Session) := ok row.id

def Map.write {T : Type} (m : Map T) (key : String) (x : Option T) : Map T :=
  fun id => if id = key then x else m id

def Map.get_mut {T : Type} (m : Map T) (key : String) := ok (m key, Map.write m key)

def Map.insert {T : Type} (m : Map T) (key : String) (x : T) := ok (Map.write m key (some x))

def Map.remove {T : Type} (m : Map T) (key : String) := ok (m key, Map.write m key none)

end order
