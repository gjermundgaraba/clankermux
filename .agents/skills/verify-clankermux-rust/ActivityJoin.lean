import ActivityKey
import CliLinkProof

open Aeneas Aeneas.Std Result cli_link CliLinkProof
open V2.Client.Activity

namespace ActivityProof

def observe : Observation := fun past input =>
  current (past.map fun xs => xs.map U8.bv) (input.map U8.bv)

def replay (past : List Chunk) (s : Shell) :=
  {s with activity := past.map Slice.val, observe := observe}

theorem classifier (past : List Chunk) (b : Bytes) :
    ∃ s t,
      (do let x ← sizing.initial; reads x past) = ok ((batches .ready (inputs past)).1,s) ∧
      s.typed b.deref = ok (observe (past.map Slice.val) b.val,t) ∧
      valid t ∧ view t = (typed (batches .ready (inputs past)).2 (b.val.map U8.bv)).2 := by
  obtain ⟨s,ran,good,vs⟩ := history past
  obtain ⟨t,step,gt,vt⟩ := typedBatch s good b.deref
  refine ⟨s,t,ran,?_,gt,?_⟩
  · simpa [observe,current,vs,inputs,Function.comp_def,alloc.vec.Vec.deref] using step
  · simpa [vs,alloc.vec.Vec.deref] using vt

def Choice (past : List Chunk) (s : Shell) (l : Link) (b : Bytes) (leaving : Bool) : Prop :=
    let shell := replay past s
    let action := if leaving then Keys.Detach b else Keys.Send b
    let (reportOk,inputOk) := match l with
      | .Up c _ => (succeeded c.report_result,succeeded c.send_result)
      | .Down _ => (false,false)
    let answer := observe (past.map Slice.val) b.val
    ∃ state next,
      (do let x ← sizing.initial; reads x past) = ok ((batches .ready (inputs past)).1,state) ∧
      state.typed b.deref = ok (answer,next) ∧ valid next ∧
      keyboard shell l action = ok (leaving,
        (if V2.Client.CliLink.send (up l) s.opts.read_only b.val.length && enabled l
         then replay (past ++ [b.deref]) s else shell),
        record l (trace shell b (V2.Client.CliLink.batch (up l) s.opts.read_only b.val.length
          (enabled l) answer reportOk inputOk)))

theorem keyboardChoice (past : List Chunk) (s : Shell) (l : Link) (b : Bytes) (leaving : Bool) :
    Choice past s l b leaving := by
  obtain ⟨state,next,ran,step,good,_⟩ := classifier past b
  refine ⟨state,next,ran,step,good,?_⟩
  cases leaving
  · cases l <;> simpa [decision,observed,replay,alloc.vec.Vec.deref] using input (replay past s) _ b
  · cases l <;> simpa [decision,observed,replay,alloc.vec.Vec.deref] using detach (replay past s) _ b

end ActivityProof
