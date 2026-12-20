import Access
open Aeneas Aeneas.Std Result gate
open gate.proto.catalog (Call)

namespace Operation

def method : Call → V2.Method
  | .Run _ => .run
  | .Follow _ => .follow
  | .Stop _ => .stop
  | .Create _ => .create
  | .List _ => .list
  | .Inspect _ => .inspect
  | .End _ => .end
  | .Signal _ => .signal
  | .Remove _ => .remove
  | .Label _ => .label
  | .Resize _ => .resize
  | .Read _ => .read
  | .Tail _ => .tail
  | .Record _ => .record
  | .Send _ => .send
  | .Wait _ => .wait
  | .Cancel _ => .cancel
  | .Detach _ => .detach
  | .Subscribe _ => .subscribe
  | .Ack _ => .ack
  | .Describe _ => .describe

structure Field where
  Params : Type
  answer : core.result.Result Params String
  select : Params → Call

def field (d : Decoded) : V2.Method → Field
  | .run => ⟨_, d.run, .Run⟩
  | .follow => ⟨_, d.follow, .Follow⟩
  | .stop => ⟨_, d.stop, .Stop⟩
  | .create => ⟨_, d.create, .Create⟩
  | .list => ⟨_, d.list, .List⟩
  | .inspect => ⟨_, d.inspect, .Inspect⟩
  | .end => ⟨_, d.end, .End⟩
  | .signal => ⟨_, d.signal, .Signal⟩
  | .remove => ⟨_, d.remove, .Remove⟩
  | .label => ⟨_, d.label, .Label⟩
  | .resize => ⟨_, d.resize, .Resize⟩
  | .read => ⟨_, d.read, .Read⟩
  | .tail => ⟨_, d.tail, .Tail⟩
  | .record => ⟨_, d.record, .Record⟩
  | .send => ⟨_, d.send, .Send⟩
  | .wait => ⟨_, d.wait, .Wait⟩
  | .cancel => ⟨_, d.cancel, .Cancel⟩
  | .detach => ⟨_, d.detach, .Detach⟩
  | .subscribe => ⟨_, d.subscribe, .Subscribe⟩
  | .ack => ⟨_, d.ack, .Ack⟩
  | .describe => ⟨_, d.describe, .Describe⟩

def Field.parse (f : Field) : core.result.Result Call String :=
  match f.answer with
  | .Ok p => .Ok (f.select p)
  | .Err s => .Err s

theorem selected (d : Decoded) (m : V2.Method) (call : Call) :
    (field d m).parse = .Ok call →
      method call = m ∧ ∃ p, (field d m).answer = .Ok p ∧ call = (field d m).select p := by
  intro found
  unfold Field.parse at found
  split at found
  · next p h =>
    cases found
    refine ⟨?_, p, h, rfl⟩
    cases m <;> rfl
  · contradiction

private def applyField (f : Field) : Result (Option (core.result.Result Call String)) := do
  let value ← core.result.Result.map ⟨fun (_ : Unit) x => ok (f.select x)⟩ f.answer ()
  ok (some value)

private def lookup (d : Decoded) : Option V2.Method → Result (Option (core.result.Result Call String))
  | some m => applyField (field d m)
  | none => ok none

private theorem step (d : Decoded) (s : String) (m : V2.Method) (ms : List V2.Method) :
    lookup d ((m :: ms).find? fun n => s == n.name) =
      if s = m.name then applyField (field d m) else lookup d (ms.find? fun n => s == n.name) := by
  by_cases same : s = m.name <;> simp [same, lookup]

theorem parse (s : String) (n : s.toByteArray.size ≤ Std.U32.max) (d : Decoded) :
    gate.parse_operation (toStr s n) d = ok ((V2.Method.parse s).map fun m => (field d m).parse) := by
  have found : gate.parse_operation (toStr s n) d = lookup d (V2.Method.parse s) := by
    simp only [gate.parse_operation, Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, decide_eq_true_eq,
      RustString.toStr_inj, V2.Method.parse, V2.Method.all, step]
    simp only [V2.Method.name]
    rfl
  rw [found]
  cases V2.Method.parse s with
  | none => rfl
  | some m =>
    simp only [lookup, Option.map, applyField, Field.parse]
    cases (field d m).answer <;> simp [core.result.Result.map]

end Operation
