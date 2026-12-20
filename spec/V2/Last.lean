import V2.Command
import V2.Stream
import V2.Size
import V2.ReadText

namespace V2.Last

inductive Source where
  | parked
  | live (history : History) (capacity : Nat)

def slice (source : Source) (output : Nat) (stop : Option Nat) : List UInt8 × Bool :=
  match source with
  | .parked => ([], true)
  | .live h capacity =>
    let retained := h.bytes.length - capacity
    let start := max output retained
    let limit := stop.getD h.bytes.length
    ((h.bytes.drop start).take (limit - start), decide (output < retained))

def select (commands : List Command) (source : Source) : Except ErrorCode (List UInt8 × Bool) :=
  match Command.current commands with
  | some { output := some offset, «end» := stop, .. } => .ok (slice source offset stop)
  | _ => .error .scopeUnavailable

theorem prompt (xs : List Command) (c : Command) (s : Source) (unmarked : c.output = none) :
    select (xs ++ [c]) s = select xs s := by
  simp [select, Command.latest, unmarked]

theorem marked (xs : List Command) (c : Command) (s : Source) (offset : Nat)
    (h : c.output = some offset) :
    select (xs ++ [c]) s = .ok (slice s offset c.end) := by
  cases c; simp_all [select, Command.latest]

theorem unavailable (xs : List Command) (s : Source) :
    select xs s = .error .scopeUnavailable ↔ ∀ c ∈ xs, c.output = none := by
  generalize rev : xs.reverse = rs
  have hx : xs = rs.reverse := by simp [← rev]
  rw [hx]
  clear hx rev
  induction rs with
  | nil => simp [select, Command.current]
  | cons c xs ih =>
    rw [List.reverse_cons]
    cases h : c.output with
    | none => simp [prompt xs.reverse c s h, ih]; grind
    | some n => simp [marked xs.reverse c s n h, h]

theorem retained (h : History) (capacity offset : Nat) (stop : Option Nat) :
    let first := h.bytes.length - capacity
    let finish := min h.bytes.length (stop.getD h.bytes.length)
    let pair := slice (.live h capacity) offset stop
    pair.1 = (h.bytes.take finish).drop (max offset first) ∧
    pair.1.length = finish - max offset first ∧
    (pair.2 ↔ offset < first) := by
  simp only [slice, List.length_take, List.length_drop, decide_eq_true_eq]
  let start := max offset (h.bytes.length - capacity)
  let stopAt := stop.getD h.bytes.length
  have bound : min h.bytes.length stopAt - start =
      min (stopAt - start) (h.bytes.length - start) := by omega
  have allBytes : (h.bytes.drop start).take (h.bytes.length - start) = h.bytes.drop start :=
    List.take_of_length_le (by simp)
  rw [List.drop_take, bound, ← List.take_take, allBytes]
  exact ⟨rfl, rfl, trivial⟩

abbrev Engine := Size.Dimensions → Nat → List UInt8 → Option Read.Terminal

def render (engine : Engine) (size : Size.Dimensions) (format : Read.Format)
    (scrollback budget : Nat) (bytes : List UInt8) : Except ErrorCode Read.Text := do
  let term ← Read.observe (engine size scrollback bytes)
  Read.fromTerminal term .history format budget

def replay (engine : Engine) (size : Size.Dimensions) (format : Read.Format)
    (scrollback budget : Nat) (input : List UInt8 × Bool) : Except ErrorCode Read.Text := do
  let result ← render engine size format scrollback budget input.1
  return { result with truncated := result.truncated || input.2 }

theorem formatted (engine : Engine) (size : Size.Dimensions) (format : Read.Format)
    (scrollback budget : Nat) (input : List UInt8 × Bool) (result : Read.Text)
    (ok : replay engine size format scrollback budget input = .ok result) :
    Json.textBytes result.text ≤ budget ∧
    ∃ term text, engine size scrollback input.1 = some term ∧
      Read.fromTerminal term .history format budget = .ok text ∧
      result.text = text.text ∧ (result.truncated ↔ text.truncated ∨ input.2) := by
  cases setup : engine size scrollback input.1 with
  | none => simp [replay, render, setup, Read.observe, bind, Except.bind] at ok
  | some term =>
    cases rendered : Read.fromTerminal term .history format budget with
    | error e => simp [replay, render, setup, Read.observe, rendered, bind, Except.bind] at ok
    | ok text =>
      simp [replay, render, setup, Read.observe, rendered, bind, Except.bind, pure, Except.pure] at ok
      subst result
      have fits := Read.bounded rendered
      exact ⟨fits, term, text, rfl, rendered, rfl, by simp⟩

end V2.Last
