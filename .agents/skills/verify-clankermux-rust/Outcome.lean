import Remaining

open Aeneas Aeneas.Std Result entry entry.proto.message entry.plain.decision
open StreamProof (cursor history)

namespace Wait

def outcome (wake now : Nat) : Outcome → Option V2.Wait.Check
  | .Ok (.Fired ⟨.Matched,pos,none,some m,none⟩) =>
    some (.fired (.matched m.text m.offset.val) (cursor pos))
  | .Ok (.Fired ⟨.Prompt,pos,none,none,none⟩) => some (.fired .prompt (cursor pos))
  | .Ok (.Fired ⟨.Status,pos,none,none,some r⟩) => some (.fired (.status (Pages.record r)) (cursor pos))
  | .Ok (.Fired ⟨.Exited,pos,e,none,none⟩) => some (.fired (.exited (e.map StreamProof.exit)) (cursor pos))
  | .Ok (.Fired ⟨.Quiet,pos,none,none,none⟩) => some (.fired .quiet (cursor pos))
  | .Ok (.Fired ⟨.Timeout,pos,none,none,none⟩) => some (.fired .timeout (cursor pos))
  | .Ok (.Pending id d) => if id = wake then some (.pending (d.map (instant now))) else none
  | .Err (.NotRunning, _) => some (.failed .notRunning)
  | .Err (.NoSuchSession, _) => some (.failed .noSuchSession)
  | _ => none

theorem timerSpec (now wake : Nat) (pos : StreamCursor) (q d : Option Int) :
    outcome wake now (timer pos wake q d) =
      some (V2.Wait.timer now (q.map (instant now)) (d.map (instant now)) (cursor pos)) := by
  simp only [timer, liftingDue now, V2.Wait.timer]
  split_ifs <;> simp [outcome, liftingMin]

def sample (s : Session) (pos : StreamCursor) (live : Option Live) (now : Nat)
    (prompts : List V2.Cursor) : V2.Wait.Sample :=
  ⟨cursor pos, prompts, reports s.records, s.exited_at.isSome || live.isNone,
    s.exit.map StreamProof.exit, (live.map (fun l => instant now l.last_output)).getD 0, now⟩

theorem outputSome {compile f facts} (ok : represents compile f facts) :
    f.output.isSome = facts.output.isSome := by
  obtain ⟨_,_,_,_,o⟩ := ok
  generalize f.output = a at *
  generalize facts.output = b at *
  rcases a with _ | (_|_) <;> rcases b with _ | (_|_) <;> simp_all

theorem remainingSpec {w : Waiter} {v : V2.Wait.Arm} {compile now}
    (armed : armedLike compile now w v) (nonnegative : 0 ≤ (now : Int) + w.started)
    (s : Session) (pos : StreamCursor) (live : Option Live) (d : Option Int) (prompts : List V2.Cursor) :
    outcome s.wake now (reason w s pos live d) =
      some (V2.Wait.remaining v (sample s pos live now prompts) (d.map (instant now))) := by
  obtain ⟨rep, _, _, started⟩ := armed
  have out := outputSome rep
  obtain ⟨exited, prompt, quiet, _, _⟩ := rep
  have quietOn : w.facts.quiet.isSome = v.facts.quietMs.isSome := by simp [quiet]
  simp only [reason, V2.Wait.remaining, sample, exited, out, prompt, quietOn]
  split_ifs <;> simp_all only [↓reduceIte]
  · rfl
  · rfl
  rw [timerSpec]
  cases live with
  | none =>
    simp_all [V2.Wait.due]
  | some l =>
    have bounded : 0 ≤ (now : Int) + max w.started l.last_output := by omega
    simp only [Option.bind_some, Option.map_some, Option.getD_some, Bool.false_eq_true, ↓reduceIte, lifting now _ _ bounded,
      liftingMax, started]

end Wait
