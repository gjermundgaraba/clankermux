import Drain
import MarkerFile
import V2.OutputLog

open Aeneas Aeneas.Std Result V2.OutputLog drain
namespace OutputLog

def empty : env.Joined := ⟨[], none, []⟩

def joined (j : env.Joined) (terminal : Option Std.U64) : env.Joined :=
  if terminal.isSome then ⟨j.setup ++ [.spawn], terminal, j.writer ++ [.abort, .join]⟩ else j

def screen : Option Std.U64 → Output
  | some handle => .Terminal ⟨(), handle, ()⟩
  | none => .Pipe ()

def reaped (child : env.Child) (command : Bool) :=
  if command then child.supervised else child.waited.getD (.Code (-1)#i32)

def value (c : drain.Completion) := Follow.completion (env.project c)

private theorem handoff (s : env.Status) : env.handoff (env.childExit s) = s := by cases s <;> rfl

theorem wait (ps : List Poll) (terminal : Option Std.U64) (command logged flushed : Bool) (child : env.Child)
    (initial : env.Joined) (e : End) (room : e.raw.length ≤ Std.U64.max)
    (run : scan (terminal.map UScalar.val) command flushed (start logged) ps = some e) :
    ∃ c t, Output.wait (screen terminal) ⟨ps, flushed, false, []⟩ initial child (present logged)
        (present command) = ok (c, t, joined initial terminal) ∧
      t.events = e.effects ∧ value c = completion e (Follow.status (reaped child command)) := by
  obtain ⟨t, off, read, count, seen⟩ := readOutput ps terminal command logged flushed e room run
  cases terminal <;> cases command <;> cases waited : child.waited <;>
    simp [screen, present, reaped, waited, Output.wait, env.Notify.new, env.Notify.notify_one,
      env.Joined.spawn, env.Shared.clear_pid, env.Child.wait, core.result.Result.map_or,
      P.Insts.CoreOpsFunctionFnOnceTupleStatusExit.call_once, env.supervise, env.exit_of,
      env.Writer.abort, env.Writer.join, joined] at read ⊢ <;>
    simp [read, seen, count, value, env.project, Follow.completion, completion, handoff] <;> rfl

def publication (dir : marker.env.Path) (id : Str) (c : drain.Completion) :=
  let fields := MarkerFile.fields (env.project c)
  V2.MarkerFile.publish (value c) dir.prepared (dir.write fields) (dir.link id fields)

def observed : env.Published → V2.MarkerFile.Publication
  | .Ok r => .published (MarkerFile.stored r.fields)
  | .Err .prepare => .noTemp
  | .Err (.write fields) => .writeFailed (MarkerFile.stored fields)
  | .Err (.persist r) => .refused (MarkerFile.stored r.fields)
  | .Err (.file _) => .noTemp

def call : env.Call → Handoff Str
  | .publish id c r => .publish id (Follow.completion c) (observed r)
  | .send c => .send (c.map Follow.completion)
  | .ended handle exit => .ended handle.val (Follow.status exit)
  | .retire id => .retire id

def accepted : V2.MarkerFile.Publication → core.result.Result Unit Unit
  | .published _ => .Ok ()
  | _ => .Err ()

private theorem publish (dir : marker.env.Path) (id : Str) (c : drain.Completion) :
    ∃ r, env.log.publish ⟨some dir, []⟩ id c =
      ok (accepted (publication dir id c), ⟨some dir, [.publish id (env.project c) r]⟩) ∧
      observed r = publication dir id c := by
  have actual : MarkerFile.Published id (marker.publish dir id (env.project c))
      (publication dir id c) := MarkerFile.publish dir id _
  cases h : publication dir id c <;> rw [h] at actual
  · simp [MarkerFile.Published] at actual
    simp [env.log.publish, actual, accepted, observed]
  all_goals
    obtain ⟨v, eq, rfl⟩ := actual
    simp [env.log.publish, eq, accepted, observed]

private theorem copy (exit : proto.message.Exit) :
    proto.message.Exit.Insts.CoreCloneClone.clone exit = ok exit := by
  cases exit <;> simp [proto.message.Exit.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone]

def initial : Option Std.U64 → env.Joined
  | some handle => ⟨[.managed handle], none, []⟩
  | none => empty

theorem managed (dir : marker.env.Path) (id : Str) (ps : List Poll) (terminal : Option Std.U64) (flushed : Bool)
    (child : env.Child) (e : End) (room : e.raw.length ≤ Std.U64.max)
    (run : scan (terminal.map UScalar.val) true flushed (start true) ps = some e) :
    let input := env.Trace.mk ps flushed false []
    let setup := initial terminal
    ∃ c t h, Output.wait (screen terminal) input setup child (some ()) (some ()) =
        ok (c, t, joined setup terminal) ∧
      value c = completion e (Follow.status child.supervised) ∧ t.events = e.effects ∧
      drain.managed (screen terminal) input empty child () () ⟨some dir, []⟩ id =
        ok (t, joined setup terminal, h) ∧
      h.calls.map call = V2.OutputLog.managed id (terminal.map UScalar.val) e (Follow.status child.supervised)
        (publication dir id c) := by
  intro input setup
  obtain ⟨c, t, done, events, result⟩ := wait ps terminal true true flushed child setup e room run
  obtain ⟨r, save, seen⟩ := publish dir id c
  refine ⟨c, t, ?_⟩
  have matchExit : Follow.status (env.handoff c.exit) = Follow.status child.supervised :=
    congrArg V2.Log.Completion.exit result
  change Follow.completion (env.project c) = completion e (Follow.status child.supervised) at result
  simp [input, setup, initial, present] at done ⊢
  cases terminal <;>
    simp [screen, drain.managed, env.Shared.managed, empty] at done ⊢ <;>
    simp [done, save]
  all_goals
    cases h : publication dir id c <;>
      simp [accepted, copy, env.History.send_replace, env.History.ended, env.History.retire,
        call, V2.OutputLog.managed, delivered, seen, h, matchExit, ← result, value, events] <;> rfl

theorem created (dir : Option marker.env.Path) (id : Str) (handle : Std.U64) (ps : List Poll) (flushed : Bool)
    (child : env.Child) (e : End) (room : e.raw.length ≤ Std.U64.max)
    (run : scan (some handle.val) false flushed (start dir.isSome) ps = some e) :
    let input := env.Trace.mk ps flushed false []
    ∃ c t h, Output.wait (screen (some handle)) input empty child (present dir.isSome) none =
        ok (c, t, joined empty (some handle)) ∧
      value c = completion e (Follow.status (reaped child false)) ∧ t.events = e.effects ∧
      drain.created ⟨(), handle, ()⟩ input empty child (present dir.isSome) ⟨dir, []⟩ id =
        ok (t, joined empty (some handle), h) ∧
      h.calls.map call = V2.OutputLog.created id handle.val e (Follow.status (reaped child false))
        (dir.map fun d => publication d id c) := by
  intro input
  obtain ⟨c, t, done, events, result⟩ := wait ps (some handle) false dir.isSome flushed child empty e room run
  refine ⟨c, t, ?_⟩
  have matchExit : Follow.status (env.handoff c.exit) = Follow.status (reaped child false) :=
    congrArg V2.Log.Completion.exit result
  have flag : c.incomplete = e.incomplete := congrArg V2.Log.Completion.incomplete result
  simp only [screen, present, Bool.false_eq_true, ite_false] at done
  simp [input, screen, present, drain.created, done, events, result, flag]
  cases dir with
  | none =>
    cases e.incomplete <;>
      simp [env.History.directory, env.History.ended, V2.OutputLog.created, call, matchExit]
  | some dir =>
    obtain ⟨r, save, seen⟩ := publish dir id c
    cases bad : e.incomplete <;> cases h : publication dir id c <;>
      simp [env.History.directory, env.History.ended, V2.OutputLog.created, save,
        call, matchExit, seen, h, bad, accepted, ← result, value]

private theorem sentValue (calls : List env.Call) (v : V2.Log.Completion)
    (sent : (calls.map call)[1]? = some (.send (some v))) :
    ∃ c, calls[1]? = some (.send (some c)) ∧ Follow.completion c = v := by
  rw [List.getElem?_map] at sent
  obtain ⟨event, original, same⟩ := Option.map_eq_some_iff.mp sent
  cases event with
  | send result =>
    cases result with
    | some c => exact ⟨c, original, by simpa [call] using same⟩
    | none => simp [call] at same
  | _ => contradiction

theorem retirement (dir : marker.env.Path) (p : lifecycle.proto.message.FollowParams)
    (fits : p.session.toByteArray.size ≤ Std.U32.max)
    (ps : List Poll) (terminal : Option Std.U64) (flushed : Bool)
    (child : env.Child) (e : End) (room : e.raw.length ≤ Std.U64.max)
    (run : scan (terminal.map UScalar.val) true flushed (start true) ps = some e) :
    let id := toStr p.session fits
    let exit := Follow.status child.supervised
    ∃ t h c sent,
      drain.managed (screen terminal) ⟨ps, flushed, false, []⟩ empty child () () ⟨some dir, []⟩ id =
        ok (t, joined (initial terminal) terminal, h) ∧
      t.events = e.effects ∧ value c = completion e exit ∧
      h.calls.map call = V2.OutputLog.managed id (terminal.map UScalar.val) e exit (publication dir id c) ∧
      h.calls[1]? = some (.send (some sent)) ∧
      Follow.completion sent = delivered (completion e exit) (publication dir id c) ∧
      (let fields := MarkerFile.fields (env.project c)
       sent.unsaved = !(dir.prepared && dir.write fields && dir.link id fields)) ∧
      ∀ (s : lifecycle.State) (job : V2.Lifecycle.Job),
        (Life.slot (s.sessions id)).managed = some job →
        job.result = some (Follow.completion sent) →
        ∀ (disk : marker.env.Path) (path : logcheck.std.path.Path) (frame : Std.U64),
          ∃ next effects request r m,
            lifecycle.remove_now s p.session [] = ok (next, effects) ∧
            Life.lookup next id (.error .noSuchSession) ∧
            lifecycle.observe next p (some (MarkerFile.received sent)) = ok request ∧
            request.isSome = sent.unsaved ∧
            marker.completion disk id = ok r ∧ MarkerFile.result r = some m ∧
            Follow.agrees
              (logcheck.follow.Registry.follow (Follow.registry p.session (some m) path frame)
                (Life.params p) (request.map fun _ => ⟨.Err (), some sent⟩))
              (V2.Log.follow (some (MarkerFile.expected disk id))
                (if sent.unsaved then some ⟨true, some (Follow.completion sent)⟩ else none)
                (Follow.file path) p.after.val (p.max_bytes.map UScalar.val)
                (p.timeout_ms.map UScalar.val)) := by
  intro id exit
  obtain ⟨c, t, h, _, completionEq, events, outcome, calls⟩ :=
    managed dir id ps terminal flushed child e room run
  obtain ⟨sent, issued, exactValue⟩ := sentValue h.calls
    (delivered (completion e exit) (publication dir id c)) (by rw [calls]; rfl)
  refine ⟨t, h, c, sent, outcome, events, completionEq, calls, issued, exactValue, ?_, ?_⟩
  · have saved := congrArg V2.Log.Completion.unsaved exactValue
    unfold publication at saved
    rw [completionEq] at saved
    exact saved.trans (V2.OutputLog.unsaved e exit _ _ _)
  · intro s job current done disk path frame
    obtain ⟨next, effects, r, m, request, removed, gone, read, poll, lookup, seen, reply⟩ :=
      MarkerFile.afterRemoval s p fits job sent current done disk path frame
    refine ⟨next, effects, request, r, m, removed, gone, read, ?_, lookup, seen, reply⟩
    have choose := congrArg Option.isSome poll
    cases bad : sent.unsaved <;>
      simpa [bad, V2.Lifecycle.observe, V2.Lifecycle.channel, done] using choose

namespace Example

def late : List Poll :=
  [⟨none, .interrupted, true⟩, ⟨none, .wouldBlock, true⟩, ⟨some 499999999, .data 255 [0] (by decide), false⟩,
   ⟨some 499999999, .data 65 [] (by decide), true⟩, ⟨some 500000000, .data 66 [] (by decide), true⟩]

theorem failedLog :
    ∃ t off, read_output ⟨late, true, false, []⟩ (some 7#u64) () (some ()) true = ok ((off, true), t) ∧
      off.val = 3 ∧ t.events = [.write [255, 0] false, .output 7 [255, 0], .emit, .output 7 [65], .emit] := by
  exact readOutput late (some 7#u64) true true true
    ⟨[255, 0, 65], [.write [255, 0] false, .output 7 [255, 0], .emit, .output 7 [65], .emit], true⟩
    (by simp [U64.max_eq]) rfl

theorem flushFailure :
    ∃ t off, read_output ⟨[⟨some 500000000, .eio, true⟩], false, false, []⟩ (some 7#u64) () (some ()) false =
      ok ((off, true), t) ∧ off.val = 0 ∧ t.events = [.flush false] := by
  exact readOutput [⟨some 500000000, .eio, true⟩] (some 7#u64) false true false ⟨[], [.flush false], true⟩
    (by simp) rfl

theorem race :
    let ps : List Poll := [⟨some 500000000, .eof, true⟩]
    (∃ t off, read_output ⟨ps, true, false, []⟩ (some 7#u64) () (some ()) true = ok ((off, true), t) ∧
      off.val = 0 ∧ t.events = [.flush true]) ∧
    (∃ t off, read_output ⟨ps, true, false, []⟩ (some 7#u64) () (some ()) false = ok ((off, false), t) ∧
      off.val = 0 ∧ t.events = [.flush true]) := by
  intro ps
  exact ⟨readOutput ps (some 7#u64) true true true ⟨[], [.flush true], true⟩ (by simp) rfl,
    readOutput ps (some 7#u64) false true true ⟨[], [.flush true], false⟩ (by simp) rfl⟩

end Example
end OutputLog
