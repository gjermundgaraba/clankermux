import V2.Wait
import V2.WaitArm
import V2.WaitMark
import V2.Lossy

namespace V2.Wait

inductive Fact where
  | matched (text : String) (offset : Nat)
  | prompt
  | status (record : StatusRecord)
  | exited (exit : Option Exit)
  | quiet
  | timeout
  deriving DecidableEq, Repr

inductive Check where
  | fired (reason : Fact) (pos : Cursor)
  | pending (recheckNs : Option Nat)
  | failed (error : ErrorCode)
  deriving DecidableEq, Repr

structure Sample where
  current : Cursor
  prompts : List Cursor
  records : List Reported
  ended : Bool
  exit : Option Exit
  lastOutputNs : Nat
  nowNs : Nat
  deriving DecidableEq, Repr

def due (since : Nat) (ms : Option Nat) : Option Nat :=
  ms.map (fun n => since + 1000000 * n)

def earlier : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | none, b => b
  | a, none => a

def timer (now : Nat) (quiet deadline : Option Nat) (pos : Cursor) : Check :=
  if quiet.any (· ≤ now) then .fired .quiet pos
  else if deadline.any (· ≤ now) then .fired .timeout pos
  else .pending (earlier quiet deadline)

def remaining (w : Arm) (s : Sample) (deadline : Option Nat) : Check :=
  if s.ended && w.facts.exited then .fired (.exited s.exit) s.current
  else if s.ended && (w.facts.output.isSome || w.facts.prompt || w.facts.quietMs.isSome) then
    .failed .notRunning
  else timer s.nowNs (due (max w.startedNs s.lastOutputNs) w.facts.quietMs) deadline s.current

def fallback (w : Arm) (s : Sample) (timeoutMs : Option Nat) : Check :=
  match s.prompts.find? (fun p => w.facts.prompt && w.after.offset < p.offset), status w s.records with
  | some pos, _ => .fired .prompt pos
  | _, some record => .fired (.status record) s.current
  | _, _ => remaining w s (due w.startedNs timeoutMs)

structure Pass where
  chunk : Option Chunk
  fallback : Check
  deriving DecidableEq, Repr

def observe (w : Arm) (window : Window) (s : Sample) (live : Option (History × Nat))
    (timeoutMs : Option Nat) : Pass :=
  let chunk := match w.facts.output, live with
    | some _, some (h, ring) => unscanned window.scanned ring h.bytes
    | _, _ => none
  ⟨chunk, fallback w s timeoutMs⟩

def matchAt (window : Window) (i j marker : Nat) : Check :=
  let (offset, stop) := locate window i j
  .fired (.matched (lossy ((window.bytes.drop i).take (j-i))) offset) ⟨stop, marker⟩

def resolve (pass : Pass) (window : Window) (found : Option (Nat × Nat))
    (removed : Bool) (marker : Nat → Nat) : Check :=
  if removed then .failed .noSuchSession
  else match found with
    | none => pass.fallback
    | some (i,j) => matchAt window i j (marker (locate window i j).2)

theorem miss (pass window marker) : resolve pass window none false marker = pass.fallback := rfl

theorem wins (pass window i j marker) :
    resolve pass window (some (i,j)) false marker =
      matchAt window i j (marker (locate window i j).2) := rfl

theorem removed (pass window found marker) :
    resolve pass window found true marker = .failed .noSuchSession := rfl

theorem timeoutCursor {w s t pos} (fired : fallback w s t = .fired .timeout pos) :
    pos = s.current := by
  simp only [fallback, remaining, timer] at fired
  grind

theorem stillPending {now quiet deadline pos recheck}
    (pending : timer now quiet deadline pos = .pending recheck) :
    (∀ t ∈ quiet, now < t) ∧ (∀ t ∈ deadline, now < t) ∧ recheck = earlier quiet deadline := by
  cases quiet <;> cases deadline <;> simp [timer] at * <;> grind

end V2.Wait
