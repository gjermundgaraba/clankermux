module
public import Model.Funs
public import Shutdown.Types
@[expose] public section
open Aeneas.Std

structure readtext.Term where
  alternate : Bool
  top : Option U32
  start : Nat → Option U32
