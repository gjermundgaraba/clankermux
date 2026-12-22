import BudgetReader.Funs
import V2.RestoreBudget
import Proof

open Aeneas Aeneas.Std Result
open reader V2.RestoreBudget

namespace ReaderBudget

abbrev Reply (α : Type) := core.result.Result α ReaderError

def checked (n : Std.I32) : Reply Unit :=
  if n = 0#i32 then .Ok ()
  else if n = (-1)#i32 then .Err .OutOfMemory
  else if n = (-2)#i32 then .Err .InvalidValue
  else if n = (-3)#i32 then .Err .OutOfSpace
  else if n = (-4)#i32 then .Err .NoValue
  else if n = (-5)#i32 then .Err .Io
  else if n = (-6)#i32 then .Err .LimitExceeded
  else if n = (-7)#i32 then .Err .Rejected
  else .Err (.Unknown n)

theorem codes (n : Std.I32) : reader.check n = ok (checked n) := by
  unfold reader.check checked
  simp only [ghostty_vt_sys.bindings.GHOSTTY_SUCCESS, ghostty_vt_sys.bindings.GHOSTTY_NO_VALUE,
    ghostty_vt_sys.bindings.GHOSTTY_INVALID_VALUE, ghostty_vt_sys.bindings.GHOSTTY_OUT_OF_MEMORY,
    ghostty_vt_sys.bindings.GHOSTTY_OUT_OF_SPACE, ghostty_vt_sys.bindings.GHOSTTY_IO_ERROR,
    ghostty_vt_sys.bindings.GHOSTTY_LIMIT_EXCEEDED, ghostty_vt_sys.bindings.GHOSTTY_REJECTED]
  split_ifs <;> rfl

def empty : Decoder :=
  ⟨⟨0#i32, false⟩, 0#usize, none, false, none, none, false, none, 0#usize, 0#usize⟩

theorem initial : Decoder.initial = ok empty := by rfl

def attempt (d : Decoder) (t : Terminal) (n : Std.Usize) : Reply Unit × Decoder :=
  (t.status, {d with original_terminal := some {t with written := some n}})

def acquire (d : Decoder) : Reply Unit × Decoder :=
  match d.original_terminal with
  | none => (.Ok (),d)
  | some t =>
    match t.declared with
    | .Err err => (.Err err,d)
    | .Ok none => (.Ok (),d)
    | .Ok (some n) =>
      if n = 0#usize then (.Ok (),d) else
      let saved := {d with declared_scrollback := some n}
      match t.resident with
      | .Err err => (.Err err,saved)
      | .Ok base => attempt {saved with restored_bytes := base} t core.num.Usize.MAX

theorem beginBudget (d : Decoder) :
    Decoder.begin_scrollback_budget d = ok (acquire d) := by
  rcases d with ⟨raw,pos,next,swap,term,_|t,done,cap,bytes,pages⟩
  · simp [Decoder.begin_scrollback_budget, acquire, core.option.Option.as_mut]
  rcases t with ⟨((_|limit)|e),r,a,w,u⟩
  all_goals cases r <;> cases u <;>
      simp [Decoder.begin_scrollback_budget, acquire, Terminal.primary_resident_bytes,
        Terminal.scrollback_max_bytes, Terminal.set_scrollback_max_bytes, attempt,
        core.option.Option.as_mut, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  all_goals by_cases zero : limit = 0#usize
  all_goals first | subst limit; simp | have pos : limit.val > 0 := by scalar_tac
  all_goals simp [zero, pos]

def allowance (declared bytes pages : Std.Usize) : Std.Usize :=
  if pages > 0#usize then
    core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.max declared bytes)
      (UScalar.ofNatCore (Std.Usize.max - 1) (by scalar_tac))
  else declared

def restore (d : Decoder) : Reply Unit × Decoder :=
  let released := {d with declared_scrollback := none}
  match d.declared_scrollback, d.original_terminal with
  | some limit, some t => attempt released t (allowance limit d.restored_bytes d.history_pages)
  | _, _ => (.Ok (),released)

theorem releaseBudget (d : Decoder) :
    d.restore_scrollback_budget = ok (restore d) := by
  have sub : core.num.Usize.MAX - 1#usize =
      ok (UScalar.ofNatCore (Std.Usize.max - 1) (by scalar_tac) : Std.Usize) := by
    obtain ⟨v,h,e⟩ := specResult (UScalar.sub_spec (x := core.num.Usize.MAX)
      (y := 1#usize) (by scalar_tac))
    rw [h]; congr 1
    apply UScalar.eq_of_val_eq
    simp at e ⊢; exact e.1
  rcases d with ⟨raw,pos,next,swap,term,_|t,done,_|cap,bytes,pages⟩
  all_goals simp [Decoder.restore_scrollback_budget, core.option.Option.take, core.option.Option.as_mut,
    restore, attempt, allowance, Terminal.set_scrollback_max_bytes, lift, sub]
  split <;> simp

def charge (d : Decoder) (before after : Std.Usize) : Result (Reply Bool × Decoder) := do
  let delta := core.num.Usize.saturating_sub after before
  if delta > 0#usize then
    let n ← d.history_pages + 1#usize
    ok (.Ok true, {d with
      history_pages := n
      restored_bytes := core.num.Usize.saturating_add d.restored_bytes delta})
  else ok (.Ok true,d)

def called (d : Decoder) : Decoder := {d with raw := {d.raw with called := true}}

def advance (d : Decoder) (sample : Option (Std.Usize × Reply Std.Usize)) :
    Result (Reply Bool × Decoder) :=
  let advanced := called d
  match checked d.raw.outcome with
  | .Err .NoValue => ok (.Ok false,advanced)
  | .Err e => ok (.Err e,advanced)
  | .Ok () =>
    match sample with
    | none => ok (.Ok true,advanced)
    | some (_, .Err e) => ok (.Err e,advanced)
    | some (before, .Ok after) => charge advanced before after

def next (d : Decoder) : Result (Reply Bool × Decoder) :=
  match d.declared_scrollback, d.original_terminal with
  | some _, some t =>
    match t.resident with
    | .Err e => ok (.Err e,d)
    | .Ok before => advance d (some (before,t.after))
  | _, _ => advance d none

private theorem finished (n : Std.I32) :
    checked n = .Err .NoValue ↔ n = ghostty_vt_sys.bindings.GHOSTTY_NO_VALUE := by
  unfold checked ghostty_vt_sys.bindings.GHOSTTY_NO_VALUE
  split_ifs <;> simp_all

theorem step (d : Decoder) : d.step_next = next d := by
  rcases d with ⟨raw,pos,stop,swap,term,owner,done,cap,bytes,pages⟩
  have eq := finished raw.outcome
  by_cases last : raw.outcome = ghostty_vt_sys.bindings.GHOSTTY_NO_VALUE
  · have h := eq.mpr last
    cases cap <;> rcases owner with _|⟨limit, (_|_), a, w, u⟩ <;>
      simp [Decoder.step_next, next, advance, Terminal.primary_resident_bytes, Raw.next, called,
        core.option.Option.as_ref, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        last, show checked ghostty_vt_sys.bindings.GHOSTTY_NO_VALUE = .Err .NoValue from by rwa [← last]]
  have ne := mt eq.mp last
  cases cap <;> rcases owner with _|⟨limit, (_|_), (_|_), w, u⟩ <;>
    simp [Decoder.step_next, next, advance, Terminal.primary_resident_bytes, Raw.next, called,
      core.option.Option.as_ref, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      core.option.Option.is_some, last, codes, charge, lift, Bind.bind]
  all_goals cases outcome : checked raw.outcome
  all_goals simp
  all_goals split <;> simp_all

def Accounts (d : Decoder) (limit : Std.Usize) (base : Nat) (pages : List Sample) : Prop :=
  d.declared_scrollback = some limit ∧
  d.restored_bytes.val = min Std.Usize.max (base + credit pages) ∧
  d.history_pages.val = charged pages

theorem opened (d : Decoder) (t : Terminal) (limit base : Std.Usize)
    (fresh : d.history_pages = 0#usize) (installed : d.original_terminal = some t)
    (declared : t.declared = .Ok (some limit)) (enabled : limit ≠ 0#usize)
    (resident : t.resident = .Ok base) :
    let state := {d with
      original_terminal := some {t with written := some core.num.Usize.MAX}
      declared_scrollback := some limit, restored_bytes := base}
    d.begin_scrollback_budget = ok (t.status,state) ∧ Accounts state limit base.val [] := by
  rw [beginBudget]
  simp only [acquire, installed, declared, enabled, ↓reduceIte, resident, attempt]
  refine ⟨trivial, rfl, ?_, ?_⟩
  · simp [credit]; scalar_tac
  · simp [charged, fresh]

private theorem added (x y : Std.Usize) :
    (core.num.Usize.saturating_add x y).val = min Std.Usize.max (x.val + y.val) := by
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  rw [UScalar.max_USize_eq]
  apply Nat.mod_eq_of_lt
  apply lt_of_le_of_lt (Nat.min_le_left ..)
  scalar_tac

theorem chargedStep {d : Decoder} {limit base pages} (account : Accounts d limit base pages)
    (before after : Std.Usize) (space : before.val < after.val → charged pages < Std.Usize.max) :
    ∃ n bytes,
      let d' := {d with history_pages := n, restored_bytes := bytes}
      charge d before after = ok (.Ok true,d') ∧
        Accounts d' limit base (pages ++ [⟨before.val, after.val⟩]) := by
  obtain ⟨saved, total, used⟩ := account
  simp only [charge]
  split
  · next h =>
    have gt : before.val < after.val := by
      simp [core.num.Usize.saturating_sub, satVal] at h; omega
    have room := space gt
    obtain ⟨n,call,val⟩ := specResult (UScalar.add_spec (x := d.history_pages)
      (y := 1#usize) (by scalar_tac))
    rw [call,bind_ok]
    refine ⟨n, _, rfl, saved, ?_, ?_⟩
    · simp [added, total, credit, growth, core.num.Usize.saturating_sub, satVal]
      omega
    · simp [charged, growth, gt] at val used ⊢
      omega
  · next h =>
    have le : after.val ≤ before.val := by
      simp [core.num.Usize.saturating_sub, satVal] at h; omega
    refine ⟨d.history_pages, d.restored_bytes, rfl, saved, ?_, ?_⟩
    · simpa [credit, growth, le] using total
    · simpa [charged, growth, le] using used

theorem finishedBudget {d : Decoder} {limit base pages} (account : Accounts d limit base pages)
    (fits : limit.val < Std.Usize.max) (t : Terminal) (installed : d.original_terminal = some t) :
    ∃ n, d.restore_scrollback_budget =
        ok (t.status,{d with
          declared_scrollback := none
          original_terminal := some {t with written := some n}}) ∧
      n.val = finite Std.Usize.max limit.val base pages := by
  obtain ⟨saved, total, used⟩ := account
  rw [releaseBudget]
  simp only [restore, saved, installed, attempt]
  refine ⟨_, rfl, ?_⟩
  unfold allowance finite wanted
  have := V2.RestoreBudget.positive pages
  split <;> simp [used, total] at * <;> split <;> omega

def action (d : Decoder) : Result (Reply ReaderStep × Decoder) :=
  if d.replaced || d.terminal.isNone then ok (.Err .InvalidValue,d)
  else if d.finished then ok (.Ok .Finished,d)
  else match d.end with
    | none => ok (.Ok .NeedMore,d)
    | some stop => do
      let (r, advanced) ← next d
      match r with
      | .Err e => ok (.Err e,advanced)
      | .Ok true => ok (.Ok .Page,{advanced with next_record := stop})
      | .Ok false =>
        let (status, state) := restore {advanced with next_record := stop, finished := true}
        match status with
        | .Ok () => ok (.Ok .Finished,state)
        | .Err err => ok (.Err err,state)

theorem page (d : Decoder) : Decoder.next_page d = action d := by
  simp only [Decoder.next_page, action, Decoder.refuse_replaced_terminal]
  by_cases replaced : d.replaced
  · simp [replaced, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  cases term : d.terminal <;> cases fin : d.finished <;> cases cut : d.end <;>
    simp [replaced, core.option.Option.is_none,
      core.result.Result.Insts.CoreOpsTry.branch]
  rw [step]
  congr 1
  funext input
  rcases input with ⟨(_|_), state⟩
  · rename_i okPage
    cases okPage
    · simp [releaseBudget]
      generalize restore _ = outcome
      rcases outcome with ⟨(_|_), final⟩ <;>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    · simp
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

def handoff (d : Decoder) : core.result.Result Std.Usize ReaderNoTerminal × Decoder :=
  if d.replaced then (.Err .Replaced,d)
  else
    let released := (restore d).2
    let answer := match d.terminal with
      | none => core.result.Result.Err .BeforeReady
      | some handle => .Ok handle
    (answer,{released with terminal := none})

theorem transfer (d : Decoder) : Decoder.into_terminal d = ok (handoff d) := by
  have same : (restore d).2.terminal = d.terminal := by
    unfold restore
    split <;> rfl
  cases swap : d.replaced <;>
    simp [Decoder.into_terminal, Decoder.refuse_replaced_terminal, core.result.Result.is_err, swap,
      releaseBudget, core.option.Option.take, handoff]
  generalize restore d = outcome at *
  rcases outcome with ⟨st,next⟩
  simp only at same
  rw [← same]
  dsimp only
  cases state : next.terminal <;> simp [core.option.Option.ok_or, state]

theorem once (d : Decoder) :
    let released := (restore d).2
    released.declared_scrollback = none ∧
    released.restore_scrollback_budget = ok (.Ok (),released) := by
  have no : (restore d).2.declared_scrollback = none := by
    unfold restore
    split <;> rfl
  refine ⟨no,?_⟩
  rw [releaseBudget]
  generalize h : (restore d).2 = x at *
  simp [restore, no]
  rw [← no]

structure Active (d : Decoder) (t : Terminal) (stop : Std.Usize) : Prop where
  intact : d.replaced = false
  installed : d.terminal.isSome = true
  owner : d.original_terminal = some t
  running : d.finished = false
  complete : d.end = some stop

theorem decoded {d : Decoder} {t : Terminal} {stop limit base pages}
    (live : Active d t stop) (state : Accounts d limit base pages)
    (before after : Std.Usize) (room : before.val < after.val → charged pages < Std.Usize.max)
    (first : t.resident = .Ok before) (last : t.after = .Ok after)
    (success : d.raw.outcome = 0#i32) :
    ∃ d', d.next_page = ok (.Ok .Page,d') ∧
      Accounts d' limit base (pages ++ [⟨before.val,after.val⟩]) ∧
      d'.next_record = stop ∧ Active d' t stop ∧ d'.terminal = d.terminal ∧ d'.raw.called = true := by
  have moved : Accounts (called d) limit base pages := state
  obtain ⟨n,bytes,run,account⟩ := chargedStep moved before after room
  refine ⟨{called d with next_record := stop, history_pages := n, restored_bytes := bytes},
    ?_, account, rfl, ⟨live.intact,live.installed,live.owner,live.running,live.complete⟩, rfl, rfl⟩
  have notEmpty : d.terminal.isNone = false := by simpa using live.installed
  rw [page]
  simp [action,live.intact,notEmpty,live.running,live.complete,next,advance,state.1,
    live.owner,first,last,success,checked,run]

theorem completed {d : Decoder} {t : Terminal} {stop limit base pages}
    (live : Active d t stop) (state : Accounts d limit base pages)
    (fits : limit.val < Std.Usize.max) (before : Std.Usize)
    (first : t.resident = .Ok before) (eof : d.raw.outcome = (-4)#i32) :
    ∃ n d', d.next_page = ok ((match t.status with
          | .Ok () => .Ok .Finished
          | .Err e => .Err e),d') ∧
      d'.original_terminal = some {t with written := some n} ∧
      n.val = finite Std.Usize.max limit.val base pages ∧
      d'.next_record = stop ∧ d'.finished = true ∧ d'.declared_scrollback = none := by
  let stopped := {called d with next_record := stop, finished := true}
  obtain ⟨n,result,cost⟩ := finishedBudget (d := stopped) (limit := limit) (base := base) (pages := pages)
    state fits t live.owner
  refine ⟨n,{stopped with
    original_terminal := some {t with written := some n},
    declared_scrollback := none},?_,rfl,cost,rfl,rfl,rfl⟩
  have notEmpty : d.terminal.isNone = false := by simpa using live.installed
  have noValue : checked (-4)#i32 = .Err .NoValue := (finished _).mpr (by decide +kernel)
  rw [releaseBudget] at result
  have release := ok_injective result
  rw [page]
  simp [action,live.intact,notEmpty,live.running,live.complete,next,advance,state.1,live.owner,
    first,eof,noValue]
  rw [release, first]
  cases t.status <;> rfl

theorem adopted (d : Decoder) : d.adopted = ok (acquire d) := by
  rw [Decoder.adopted, beginBudget, bind_ok]
  generalize acquire d = outcome
  rcases outcome with ⟨(_|_), state⟩ <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem drained (d : Decoder) (handle : Std.Usize) (original : d.replaced = false)
    (installed : d.terminal = some handle) :
    d.drained = ok (match restore d with
      | (.Err e,released) => (.Err e,released)
      | (.Ok (),released) => (.Ok handle,{released with terminal := none})) := by
  have same : (restore d).2.terminal = some handle ∧ (restore d).2.replaced = false := by
    unfold restore
    split <;> exact ⟨installed,original⟩
  have clear := (once d).1
  rw [Decoder.drained, releaseBudget, bind_ok]
  generalize restore d = output at *
  rcases output with ⟨(_|_), released⟩
  · simp only at clear same
    have free : restore released = (.Ok (), released) := by
      simp [restore, clear]
      rw [← clear]
    simp [core.result.Result.Insts.CoreOpsTry.branch, transfer, handoff, same.1, same.2,
      free, core.result.Result.expect]
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem setterFailed {d : Decoder} {t : Terminal} {handle : Std.Usize} {err : ReaderError}
    (original : d.replaced = false) (installed : d.terminal = some handle)
    (owner : d.original_terminal = some t) (armed : d.declared_scrollback.isSome)
    (fault : t.status = .Err err) :
    ∃ released,
      d.drained = ok (.Err err,released) ∧
      d.into_terminal = ok (.Ok handle,{released with terminal := none}) ∧
      released.declared_scrollback = none := by
  obtain ⟨limit,saved⟩ := Option.isSome_iff_exists.mp armed
  rw [drained d handle original installed, transfer]
  simp [handoff,restore,original,installed,owner,saved,attempt,fault]

theorem sample :
    let t : Terminal := ⟨.Ok (some 11#usize), .Ok 10#usize, .Ok 502#usize, none, .Ok ()⟩
    let d := {empty with original_terminal := some t, terminal := some 1#usize}
    let supply := fun (s : Decoder) (code : Std.I32) (stop before : Std.Usize) => {s with
      «end» := some stop, raw := ⟨code,false⟩
      original_terminal := s.original_terminal.map fun (u : Terminal) => {u with resident := .Ok before}}
    ∃ start paged done : Decoder,
      d.adopted = ok (.Ok (),start) ∧
      start.original_terminal.bind (·.written) = some core.num.Usize.MAX ∧
      (supply start 0#i32 20#usize 500#usize).next_page = ok (.Ok .Page,paged) ∧
      paged.next_record = 20#usize ∧ paged.history_pages.val = 1 ∧ paged.restored_bytes.val = 12 ∧
      (supply paged (-4)#i32 30#usize 700#usize).next_page = ok (.Ok .Finished,done) ∧
      (done.original_terminal.bind (·.written)).map (·.val) = some 12 ∧
      done.next_record = 30#usize ∧ done.finished = true ∧ done.declared_scrollback = none := by
  intro t d supply
  obtain ⟨beginRun,initialState⟩ := opened d t 11#usize 10#usize rfl rfl rfl (by decide +kernel) rfl
  rw [beginBudget] at beginRun
  let owner := {t with written := some core.num.Usize.MAX, resident := .Ok 500#usize}
  let pageIn := supply (acquire d).2 0#i32 20#usize 500#usize
  have live : Active pageIn owner 20#usize := by constructor <;> rfl
  have start : Accounts pageIn 11#usize 10 [] := initialState
  obtain ⟨paged,pageRun,state,pos,active,_,_⟩ := decoded live start 500#usize 502#usize
    (by simp [charged]; scalar_tac) rfl rfl rfl
  let last := supply paged (-4)#i32 30#usize 700#usize
  have nextLive : Active last {owner with resident := .Ok 700#usize} 30#usize :=
    ⟨active.intact, active.installed, by simp [last,supply,active.owner], active.running, rfl⟩
  have prior : Accounts last 11#usize 10 [⟨500,502⟩] := state
  obtain ⟨n,done,finishRun,write,value,stop,finished,clear⟩ :=
    completed nextLive prior (by scalar_tac) 700#usize rfl rfl
  refine ⟨(acquire d).2,paged,done,?_,rfl,pageRun,pos,?_,?_,finishRun,?_,stop,finished,clear⟩
  · rw [adopted,ok_injective beginRun]
  · rw [state.2.2]; decide
  · rw [state.2.1]; simp [credit,growth]; scalar_tac
  · simp [write,value,finite,wanted,credit,growth]; scalar_tac

end ReaderBudget
