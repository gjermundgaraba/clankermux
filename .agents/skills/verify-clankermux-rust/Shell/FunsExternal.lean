module
public import Shell.Types
public import History.Funs
public import Recent.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section

def shell.core.option.Option.filter {T P : Type} (test : core.ops.function.FnOnce P T Bool)
    (x : Option T) (p : P) : Result (Option T × (Option T → Option T)) := do
  match x with
  | none => ok (none, fun _ => none)
  | some a => do
    let keep ← test.call_once p a
    if keep then ok (x, id) else ok (none, fun _ => x)

namespace alloc.collections.vec_deque
namespace VecDeque
variable {T A : Type}
def back (q : VecDeque T A) := ok q.items.getLast?
def back_mut (q : VecDeque T A) : Result (Option T × (Option T → VecDeque T A)) :=
  ok (q.items.getLast?, fun x => { q with items := q.items.dropLast ++ x.toList })

def pop_back (q : VecDeque T A) : Result (Option T × VecDeque T A) :=
  ok (q.items.getLast?, { q with items := q.items.dropLast })
end VecDeque
end alloc.collections.vec_deque

namespace shell

namespace alloc.collections.vec_deque.VecDeque
export recent.alloc.collections.vec_deque.VecDeque (retain)
end alloc.collections.vec_deque.VecDeque

def toHistory (c : proto.message.Command) : Saved.proto.message.Command :=
  ⟨c.start, c.output, c.end, c.exit⟩

def fromHistory (c : Saved.proto.message.Command) : proto.message.Command :=
  ⟨c.start, c.output, c.end, c.exit⟩

def Commands.current (s : Commands) : Result (Option proto.message.Command) := do
  let c ← Saved.history.Commands.current ⟨⟨s.list.items.map toHistory, s.list.splitAt⟩⟩
  ok (c.map fromHistory)

end shell
