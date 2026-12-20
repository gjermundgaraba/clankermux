import Commands
import V2.Shell
import Shell.Funs
open Aeneas Aeneas.Std Result shell ghostty_vt
open alloc.collections.vec_deque
namespace Shell

abbrev Record := proto.message.Command

def view (c : Record) : V2.Command := History.view (toHistory c)
def records (s : Commands) := s.list.items.map view

def kind : PromptKind → V2.Command.Kind
  | .Primary => .primary
  | .Right => .right
  | .Continuation => .continuation
  | .Secondary => .secondary

def markOf (exit : Option Std.I32) : SemanticPrompt → V2.Command.Mark
  | .PromptStart k => .prompt (kind k)
  | .InputStart => .input
  | .OutputStart => .output
  | .CommandEnd => .finish (exit.map (·.val))

theorem projection (c : Record) :
    (view c).start = c.start.val ∧
    (view c).output = c.output.map (·.val) ∧
    (view c).end = c.end.map (·.val) ∧
    (view c).exit = c.exit.map (·.val) ∧
    fromHistory (toHistory c) = c :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def saved (s : Commands) : Saved.history.Commands :=
  ⟨⟨s.list.items.map toHistory, s.list.splitAt⟩⟩

theorem initial : ∃ s, shell.init = ok s ∧ records s = [] :=
  ⟨⟨⟨[], 0⟩⟩, by simp [shell.init, Commands.Insts.CoreDefaultDefault.default,
    VecDequeTGlobal.Insts.CoreDefaultDefault.default, VecDequeTGlobal.new], rfl⟩

theorem current (s : Commands) :
    ∃ c, s.current = ok c ∧ c.map view = V2.Command.current (records s) := by
  let t := saved s
  have h := History.currentV2 t
  rw [History.current, bind_ok, ok.injEq] at h
  refine ⟨((t.list.items.filter (fun c => c.output.isSome)).getLast?.map fromHistory),
    by simp [Commands.current, History.current, t, saved], ?_⟩
  simpa [Option.map_map, t, saved, records, Function.comp_def, view, toHistory, fromHistory] using! h

private theorem count {T : Type} (q : VecDeque T alloc.alloc.Global)
    (fit : q.items.length ≤ Std.Usize.max) :
    q.len = ok (UScalar.ofNatCore (ty := .Usize) q.items.length (by scalar_tac)) := by
  have h : UScalar.inBounds .Usize q.items.length := by scalar_tac
  rw [VecDeque.len, UScalar.tryMk, UScalar.tryMkOpt,
    dite_eq_left ((UScalar.check_bounds_eq_inBounds ..).mpr h)]
  rfl

private theorem evict (n : Std.Usize) (xs : List Record) (splitAt : Nat)
    (fit : xs.length ≤ Std.Usize.max) :
    Commands.push_loop ⟨xs, splitAt⟩ n = ok ⟨V2.Command.newest n.val xs, splitAt⟩ := by
  induction xs with
  | nil =>
    unfold Commands.push_loop
    rw [loop.eq_1]
    simp [Commands.push_loop.body, count (T := Record) ⟨[], splitAt⟩ fit, V2.Command.newest]
  | cons x xs ih =>
    unfold Commands.push_loop at *
    rw [loop.eq_1]
    by_cases h : xs.length + 1 ≤ n.val
    · simp [Commands.push_loop.body, count ⟨x :: xs, splitAt⟩ fit, V2.Command.newest, Nat.not_le.mpr h,
        Nat.sub_eq_zero_of_le h]
    · have step : xs.length + 1 - n.val = xs.length - n.val + 1 := by omega
      simpa [Commands.push_loop.body, count ⟨x :: xs, splitAt⟩ fit, VecDeque.pop_front, V2.Command.newest,
        Nat.lt_of_not_ge h, step] using ih (by simp at fit; omega)

theorem push (s : Commands) (c : Record) (n : Std.Usize)
    (fit : s.list.items.length < Std.Usize.max) :
    s.push c n = ok ⟨⟨V2.Command.newest n.val (s.list.items ++ [c]), s.list.splitAt⟩⟩ := by
  simp [Commands.push, VecDeque.push_back, evict n (s.list.items ++ [c]) s.list.splitAt (by simp; omega)]

open Commands.apply.closure_1.Insts

set_option maxHeartbeats 1600000 in
theorem applyMark (s : Commands) (n : Std.Usize) (m : SemanticPrompt)
    (exit : Option Std.I32) (pos : Std.U64) (fit : s.list.items.length < Std.Usize.max) :
    ∃ b t, s.apply m exit pos n = ok (b, t) ∧
      (b, records t) = V2.Command.apply n.val (records s) pos.val (markOf exit m) := by
  obtain ⟨⟨xs, splitAt⟩⟩ := s
  change xs.length < _ at fit
  induction xs using List.reverseRecOn
  case' append_singleton xs c ih =>
    clear ih
    obtain ⟨start, output, ended, status⟩ := c
    cases output <;> cases ended
  all_goals cases m
  all_goals try (rename_i k; have : PromptKind := k; cases k)
  all_goals
    simp (disch := simp at fit ⊢; omega) [Commands.apply, VecDeque.back_mut, VecDeque.back,
      VecDeque.pop_back, shell.core.option.Option.filter, shell.waiting,
      core.option.Option.is_none, core.option.Option.is_some_and,
      Commands.apply.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Mut0CommandBool.call_once,
      CoreOpsFunctionFnOnceTupleShared0CommandBool.call_once,
      Commands.apply.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1Mut0CommandBool.call_once,
      push, records, view, History.view, toHistory, V2.Command.apply, markOf, kind,
      V2.Command.newest, List.map_drop]

private theorem offsets (a b : Option Std.U64) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 a b =
      ok (decide (a.map (·.val) = b.map (·.val))) := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  scalar_tac

private theorem codes (a b : Option Std.I32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqI32 a b =
      ok (decide (a.map (·.val) = b.map (·.val))) := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  scalar_tac

theorem same (a b : Record) :
    proto.message.Command.Insts.CoreCmpPartialEqCommand.eq a b =
      ok (decide (view a = view b)) := by
  simp [proto.message.Command.Insts.CoreCmpPartialEqCommand.eq, offsets, codes, view,
    History.view, toHistory]
  split_ifs <;> simp_all

theorem changed (a b : Option Record) :
    core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption
        proto.message.Command.Insts.CoreCmpPartialEqCommand) a b =
      ok (decide (a.map view ≠ b.map view)) := by
  cases a <;> cases b <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      same]

theorem mark (s : Session) (m : SemanticPrompt) (exit : Option Std.I32) (pos : Std.U64)
    (fit : s.commands.list.items.length < Std.Usize.max) :
    ∃ t, s.mark m exit pos = ok (decide (V2.Command.current (records t) ≠
      V2.Command.current (records s.commands)), { s with commands := t }) ∧
      records t = (V2.Command.apply s.commands_limit.val (records s.commands)
        pos.val (markOf exit m)).2 := by
  obtain ⟨before, first, a⟩ := current s.commands
  obtain ⟨b, t, write, rule⟩ := applyMark s.commands s.commands_limit m exit pos fit
  obtain ⟨after, second, z⟩ := current t
  refine ⟨t, ?_, by rw [← rule]⟩
  cases b
  · have hold := V2.Command.stable s.commands_limit.val (records s.commands)
      pos.val (markOf exit m) (by rw [← rule])
    rw [← rule] at hold
    simp [Session.mark, first, write, show records t = _ from hold]
  · simp [Session.mark, first, write, second, changed, a, z]

open Session.prompt_started.closure.Insts

theorem retain (q : VecDeque Std.U64 alloc.alloc.Global) (start : Std.U64) :
    recent.alloc.collections.vec_deque.VecDeque.retain CoreOpsFunctionFnMutTupleShared1U64Bool q start =
      ok { q with items := q.items.filter (fun x => decide (start.val ≤ x.val)) } := by
  suffices recent.keep CoreOpsFunctionFnMutTupleShared1U64Bool q.items start =
      ok (q.items.filter (fun x => decide (start.val ≤ x.val))) by
    simp [recent.alloc.collections.vec_deque.VecDeque.retain, this]
  generalize q.items = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [recent.keep, CoreOpsFunctionFnMutTupleShared1U64Bool.call_mut, ih, List.filter_cons]

def prompts (l : Live) := l.prompts.items.map (·.val)

open V2.Command.Observed

theorem primary (s : Session) (l : Live) (live : s.body = .Live l) (pos : Std.U64)
    (fit : s.commands.list.items.length < Std.Usize.max)
    (bound : (prompts l).length ≤ 1024) :
    ∃ t l', s.prompt_started .Primary pos = ok (decide (V2.Command.current (records t) ≠
      V2.Command.current (records s.commands)), { s with commands := t, body := .Live l' }) ∧
      records t = (V2.Command.apply s.commands_limit.val (records s.commands)
        pos.val (.prompt .primary)).2 ∧ l'.stream = l.stream ∧
      prompts l' = prompt l.stream.start.val (prompts l) pos.val := by
  obtain ⟨t, run, rule⟩ := mark s (.PromptStart .Primary) none pos fit
  let xs := l.prompts.items.filter (fun x => decide (l.stream.start.val ≤ x.val))
  have le : xs.length ≤ 1024 := (List.length_filter_le ..).trans (by simpa [prompts] using bound)
  have len := count { l.prompts with items := xs } (by scalar_tac)
  have test : PromptKind.Insts.CoreCmpPartialEqPromptKind.eq .Primary .Primary = ok true := by
    simp [PromptKind.Insts.CoreCmpPartialEqPromptKind.eq]
  let ys := if 1024 ≤ xs.length then xs.tail else xs
  refine ⟨t, ⟨l.stream, ⟨ys ++ [pos], l.prompts.splitAt⟩⟩, ?_, rule, rfl, ?_⟩
  dsimp [xs] at len
  · simp [Session.prompt_started, run, test, live, Stream.retained_start, retain, len, PROMPTS,
      VecDeque.pop_front, VecDeque.push_back, ys, xs]
    split <;> simp [*]
  · have f : List.filter (fun x => decide (l.stream.start.val ≤ x)) (prompts l) =
        xs.map (·.val) := by simp [prompts, List.filter_map, xs, Function.comp_def]
    simp [prompt, f, V2.Command.newest]
    by_cases h : 1024 ≤ xs.length
    · have n : xs.length - 1023 = 1 := by omega
      simp [prompts, ys, h, n, List.drop_one]
      generalize xs = zs at h ⊢
      cases zs <;> simp_all
    · have n : xs.length - 1023 = 0 := by omega
      simp [prompts, ys, h, n]

def noticeMark : Notice → V2.Command.Mark
  | .PromptStart k => .prompt (kind k)
  | .CommandStarted => .output
  | .CommandEnded exit => .finish (exit.map (·.val))

def observe (m : Std.U64 × Notice) := (m.1.val, noticeMark m.2)

def event (id : String) (offset : Std.U64) : Notice → List proto.message.Event
  | .PromptStart _ => []
  | .CommandStarted => [.CommandStarted id offset]
  | .CommandEnded exit => [.CommandEnded id offset exit]

structure Input where
  offset : Std.U64
  mark : SemanticPrompt
  exit : Option Std.I32

def semantic (i : Input) := (i.offset.val, markOf i.exit i.mark)

def decode (i : Input) : List (Nat × V2.Command.Mark) :=
  match i.mark with
  | .InputStart => []
  | _ => [semantic i]

noncomputable def invoke (e : Effects) (m : SemanticPrompt) (exit : Option Std.I32) :
    Result Effects := do
  let t ← e.semantic_prompt m
  match m with
  | .CommandEnd => t.command_end exit
  | _ => ok t

noncomputable def deliver (e : Effects) : List Input → Result Effects
  | [] => ok e
  | i :: rest => do
    let t ← invoke { e with offset := i.offset } i.mark i.exit
    deliver t rest

theorem callbacks (e : Effects) (m : SemanticPrompt) (exit : Option Std.I32)
    (room : e.notices.val.length < Std.Usize.max) :
    ∃ e' : Effects, invoke e m exit = ok e' ∧ e'.offset = e.offset ∧
      e'.notices.val.map observe = e.notices.val.map observe ++ decode ⟨e.offset, m, exit⟩ := by
  cases m with
  | InputStart => exact ⟨e, by simp [invoke, Effects.semantic_prompt], rfl, by simp [decode]⟩
  | PromptStart k =>
    obtain ⟨v, push, result⟩ := specResult (e.notices.push_spec (e.offset, Notice.PromptStart k) room)
    exact ⟨{e with notices := v}, by simp [invoke, Effects.semantic_prompt, push], rfl, by simp [result]; rfl⟩
  | OutputStart =>
    obtain ⟨v, push, result⟩ := specResult (e.notices.push_spec (e.offset, Notice.CommandStarted) room)
    exact ⟨{e with notices := v}, by simp [invoke, Effects.semantic_prompt, push], rfl, by simp [result]; rfl⟩
  | CommandEnd =>
    obtain ⟨v, push, result⟩ := specResult (e.notices.push_spec (e.offset, Notice.CommandEnded exit) room)
    exact ⟨{e with notices := v}, by simp [invoke, Effects.semantic_prompt, Effects.command_end, push],
      rfl, by simp [result]; rfl⟩

theorem delivery (e : Effects) (inputs : List Input)
    (room : e.notices.val.length + inputs.length ≤ Std.Usize.max) :
    ∃ t, deliver e inputs = ok t ∧
      t.notices.val.map observe = e.notices.val.map observe ++ inputs.flatMap decode ∧
      t.notices.val.length ≤ e.notices.val.length + inputs.length := by
  induction inputs generalizing e with
  | nil => exact ⟨e, rfl, by simp, by simp⟩
  | cons i rest ih =>
    obtain ⟨t, step, _, notices⟩ := callbacks { e with offset := i.offset } i.mark i.exit
      (by simp at room ⊢; omega)
    change t.notices.val.map observe = e.notices.val.map observe ++ decode i at notices
    have count := congrArg List.length notices
    have one : (decode i).length ≤ 1 := by unfold decode; split <;> simp
    simp only [List.length_append, List.length_map] at count
    simp only [List.length_cons] at room ⊢
    obtain ⟨u, run, out, bound⟩ := ih t (by omega)
    exact ⟨u, by simp [deliver, step, run], by simp [out, notices], by omega⟩

structure Matches (s : Session) (l : Live) (b : Bool) (a : Batch) : Prop where
  live : s.body = .Live l
  commands : records s.commands = a.commands
  offsets : prompts l = a.prompts
  flag : b = a.changed

theorem flushTurn (s : Session) (l : Live) (b : Bool) (a : Batch) (related : Matches s l b a)
    (fit : s.commands.list.items.length < Std.Usize.max)
    (bound : a.prompts.length ≤ 1024) (space : s.events.val.length < Std.Usize.max)
    (offset : Std.U64) (notice : Notice) :
    ∃ c t l', s.flush_turn offset notice b = ok (c,t) ∧
      Matches t l' c (turn s.commands_limit.val l.stream.start.val a (observe (offset,notice))) ∧
      t.id = s.id ∧ t.commands_limit = s.commands_limit ∧ l'.stream = l.stream ∧
      t.events.val = s.events.val ++ event s.id offset notice := by
  obtain ⟨live, commands, offsets, flag⟩ := related
  obtain ⟨cs, ps, emitted, dirty⟩ := a
  simp only at commands offsets flag bound
  subst cs ps dirty
  cases notice with
  | PromptStart k =>
    by_cases h : k = .Primary
    · subst k
      obtain ⟨t, l', run, rule, stream, prompts⟩ := primary s l live offset fit bound
      simp [Session.flush_turn, alloc.string.String.Insts.CoreCloneClone.clone, run, event]
      exact ⟨l', ⟨rfl, rule,
        by simp only [turn, observe, noticeMark, kind, beq_self_eq_true, ite_true]; exact prompts,
        by simp [turn, observe, noticeMark, kind, rule]; rfl⟩, stream⟩
    obtain ⟨t, run, rule⟩ := mark s (.PromptStart k) none offset fit
    have test : PromptKind.Insts.CoreCmpPartialEqPromptKind.eq k .Primary = ok false := by
      cases k <;> simp_all [PromptKind.Insts.CoreCmpPartialEqPromptKind.eq, PromptKind.read_discriminant]
    simp [Session.flush_turn, alloc.string.String.Insts.CoreCloneClone.clone,
      Session.prompt_started, run, test, event]
    exact ⟨l, ⟨live, rule, by cases k <;> simp_all [turn, observe, noticeMark, kind],
      by simp [turn, observe, noticeMark, rule, markOf]; rfl⟩, rfl⟩
  | CommandStarted =>
    obtain ⟨t, run, rule⟩ := mark s .OutputStart none offset fit
    obtain ⟨v, push, result⟩ := specResult (s.events.push_spec (.CommandStarted s.id offset) space)
    simp [Session.flush_turn, alloc.string.String.Insts.CoreCloneClone.clone, run, event, push, result]
    exact ⟨l, ⟨live, rule, rfl, by simp [turn, observe, noticeMark, rule, markOf]; rfl⟩, rfl⟩
  | CommandEnded exit =>
    obtain ⟨t, run, rule⟩ := mark s .CommandEnd exit offset fit
    obtain ⟨v, push, result⟩ := specResult (s.events.push_spec (.CommandEnded s.id offset exit) space)
    simp [Session.flush_turn, alloc.string.String.Insts.CoreCloneClone.clone, run, event, push, result]
    exact ⟨l, ⟨live, rule, rfl, by simp [turn, observe, noticeMark, rule, markOf]; rfl⟩, rfl⟩

noncomputable def turns (s : Session) (b : Bool) :
    List (Std.U64 × Notice) → Result (Bool × Session)
  | [] => ok (b, s)
  | (offset, notice) :: ns => do
    let (c, t) ← s.flush_turn offset notice b
    turns t c ns

def project : proto.message.Event → Option V2.Command.Event
  | .CommandStarted _ offset => some (.started offset.val)
  | .CommandEnded _ offset exit => some (.ended offset.val (exit.map (·.val)))
  | _ => none

theorem batchAfterLoad (s : Session) (l : Live) (b : Bool) (a : Batch) (related : Matches s l b a)
    (bounded : a.commands.length < Std.Usize.max)
    (small : s.commands_limit.val < Std.Usize.max)
    (bound : a.prompts.length ≤ 1024) (ns : List (Std.U64 × Notice))
    (space : s.events.val.length + ns.length ≤ Std.Usize.max) :
    ∃ c t l', turns s b ns = ok (c,t) ∧
      Matches t l' c (flush s.commands_limit.val l.stream.start.val a (ns.map observe)) ∧
      t.id = s.id ∧ t.commands_limit = s.commands_limit ∧ l'.stream = l.stream ∧
      t.events.val = s.events.val ++ ns.flatMap (fun m => event s.id m.1 m.2) ∧
      a.emitted ++ (t.events.val.drop s.events.val.length).filterMap project =
        (flush s.commands_limit.val l.stream.start.val a (ns.map observe)).emitted := by
  induction ns generalizing s l b a with
  | nil => exact ⟨b,s,l,rfl,related,rfl,rfl,rfl,by simp,by simp [flush]⟩
  | cons m ns ih =>
    have fit : s.commands.list.items.length < Std.Usize.max := by
      simpa [← related.commands, records] using bounded
    obtain ⟨d,u,k,run,rel,sid,limit,stream,events⟩ :=
      flushTurn s l b a related fit bound (by simp at space; omega) m.1 m.2
    obtain ⟨hc,hp⟩ := V2.Command.Observed.flushCeiling s.commands_limit.val l.stream.start.val a [observe m]
      (Nat.le_pred_of_lt small) (Nat.le_pred_of_lt bounded) bound
    have length : (event s.id m.1 m.2).length ≤ 1 := by cases m.2 <;> simp [event]
    obtain ⟨c,t,l',tail,final,id,cap,start,out,_⟩ := ih u k d _ rel
      (hc.trans_lt (by rw [Nat.pred_eq_sub_one]; omega)) (by rwa [limit]) hp
      (by simp [events] at *; omega)
    rw [limit, stream] at final
    have results : t.events.val = s.events.val ++ (m :: ns).flatMap
        (fun v => event s.id v.1 v.2) := by simp [out, sid, events]
    refine ⟨c,t,l',by simp [turns, run, tail], final, id.trans sid, cap.trans limit,
      start.trans stream, results, ?_⟩
    rw [results, (ordered ..).1]
    simp only [List.drop_left, List.filterMap_flatMap, List.flatMap_map]
    congr 2
    funext m
    obtain ⟨_,n⟩ := m
    cases n <;> rfl

theorem persistedAfterLoad (s : Session) (l : Live) (b : Bool) (a : Batch) (related : Matches s l b a)
    (bounded : a.commands.length < Std.Usize.max)
    (small : s.commands_limit.val < Std.Usize.max)
    (bound : a.prompts.length ≤ 1024) (ns : List (Std.U64 × Notice))
    (space : s.events.val.length + ns.length ≤ Std.Usize.max) :
    let expected := (flush s.commands_limit.val l.stream.start.val a (ns.map observe)).commands
    ∃ c t v u, turns s b ns = ok (c,t) ∧ (saved t.commands).all = ok v ∧
      Saved.history.Commands.load v = ok u ∧ v.val.map History.view = expected ∧
      u.list.items.map History.view = expected ∧
      (do let current ← u.current; ok (current.map History.view)) = ok (V2.Command.current expected) := by
  obtain ⟨c,t,_,run,after,_⟩ := batchAfterLoad s l b a related bounded small bound ns space
  have contents : (saved t.commands).list.items.map History.view =
      (flush s.commands_limit.val l.stream.start.val a (ns.map observe)).commands := by
    simpa only [saved, records, List.map_map] using! after.commands
  have fit := (V2.Command.Observed.flushCeiling s.commands_limit.val l.stream.start.val a
    (ns.map observe) (Nat.le_pred_of_lt small) (Nat.le_pred_of_lt bounded) bound).1.trans (Nat.pred_le _)
  rw [← contents, List.length_map] at fit
  obtain ⟨v,u,write,load,stored,loaded,selected⟩ := History.persistV2 (saved t.commands) fit
  exact ⟨c,t,v,u,run,write,load,stored.trans contents,loaded.trans contents,by rw [selected, contents]⟩

private theorem inputLaw (limit retained : Nat) (a : Batch) (inputs : List Input) :
    flush limit retained a (inputs.flatMap decode) = flush limit retained a (inputs.map semantic) := by
  induction inputs generalizing a with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨offset,m,exit⟩ := i
    unfold flush at *
    cases m <;> simp [decode, semantic, ih]
    have ignored : turn limit retained a (offset.val, .input) = a := by
      simp [turn, V2.Command.apply, V2.Command.events]
    simp [markOf, ignored]

theorem callbackHistory (s : Session) (l : Live) (b : Bool) (a : Batch) (related : Matches s l b a)
    (bounded : a.commands.length < Std.Usize.max)
    (small : s.commands_limit.val < Std.Usize.max) (bound : a.prompts.length ≤ 1024)
    (e : Effects) (inputs : List Input)
    (space : s.events.val.length + e.notices.val.length + inputs.length ≤ Std.Usize.max) :
    let marks := e.notices.val.map observe ++ inputs.map semantic
    let expected := flush s.commands_limit.val l.stream.start.val a marks
    ∃ f c t l' v u, deliver e inputs = ok f ∧ turns s b f.notices.val = ok (c,t) ∧
      Matches t l' c expected ∧
      a.emitted ++ (t.events.val.drop s.events.val.length).filterMap project = expected.emitted ∧
      (saved t.commands).all = ok v ∧ Saved.history.Commands.load v = ok u ∧
      v.val.map History.view = expected.commands ∧ u.list.items.map History.view = expected.commands ∧
      (do let current ← u.current; ok (current.map History.view)) = ok (V2.Command.current expected.commands) := by
  obtain ⟨f, send, marks, count⟩ := delivery e inputs (by omega)
  have room : s.events.val.length + f.notices.val.length ≤ Std.Usize.max := by omega
  obtain ⟨c,t,l',run,after,_,_,_,_,events⟩ :=
    batchAfterLoad s l b a related bounded small bound f.notices.val room
  obtain ⟨d,r,v,u,same,write,load,stored,loaded,selected⟩ :=
    persistedAfterLoad s l b a related bounded small bound f.notices.val room
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective (run.symm.trans same))
  have rule : flush s.commands_limit.val l.stream.start.val a (e.notices.val.map observe ++ inputs.flatMap decode) =
      flush s.commands_limit.val l.stream.start.val a (e.notices.val.map observe ++ inputs.map semantic) := by
    unfold flush
    rw [List.foldl_append, List.foldl_append]
    exact inputLaw _ _ _ _
  rw [marks, rule] at after events stored loaded selected
  exact ⟨f,c,t,l',v,u,send,run,after,events,write,load,stored,loaded,selected⟩

namespace Example

def live : Live := ⟨⟨0#u64⟩, ⟨[],0⟩⟩
def start : Session :=
  { id := "s", body := .Live live, events := alloc.vec.Vec.new _, commands_limit := 2#usize,
    commands := ⟨⟨[], 0⟩⟩ }

def inputs : List Input :=
  [⟨8#u64, .PromptStart .Primary, none⟩, ⟨16#u64, .PromptStart .Primary, none⟩,
   ⟨20#u64, .InputStart, none⟩, ⟨24#u64, .OutputStart, none⟩,
   ⟨34#u64, .CommandEnd, some ((-1)#i32)⟩, ⟨42#u64, .CommandEnd, none⟩,
   ⟨50#u64, .PromptStart .Primary, none⟩]

def effects : Effects := ⟨0#u64, alloc.vec.Vec.new _⟩
def first : V2.Command := ⟨8, some 24, some 34, some (-1)⟩

theorem history :
    ∃ f t l v u, deliver effects inputs = ok f ∧ turns start false f.notices.val = ok (true,t) ∧
      t.body = .Live l ∧ records t.commands = [first, ⟨50, none, none, none⟩] ∧
      prompts l = [8,16,50] ∧ t.events.val.filterMap project =
        [.started 24, .ended 34 (some (-1)), .ended 42 none] ∧
      (saved t.commands).all = ok v ∧ Saved.history.Commands.load v = ok u ∧
      v.val.map History.view = records t.commands ∧ u.list.items.map History.view = records t.commands ∧
      (do let current ← u.current; ok (current.map History.view)) = ok (some first) := by
  obtain ⟨f,c,t,l,v,u,send,run,⟨body,cs,ps,flag⟩,es,write,load,stored,loaded,selected⟩ :=
    callbackHistory start live false ⟨[],[],[],false⟩ ⟨rfl,rfl,rfl,rfl⟩
      (by simp; scalar_tac) (by simp [start]; scalar_tac) (by simp) effects inputs
      (by simp [effects, inputs, start]; scalar_tac)
  have result : flush start.commands_limit.val live.stream.start.val
      ⟨[],[],[],false⟩ (effects.notices.val.map observe ++ inputs.map semantic) =
      ⟨[first, ⟨50, none, none, none⟩], [8,16,50],
        [.started 24, .ended 34 (some (-1)), .ended 42 none], true⟩ := by
    simp [start, live, effects, inputs, semantic, markOf, kind, first]
    decide
  rw [result] at cs ps flag es selected
  exact ⟨f,t,l,v,u,send,by rw [run, flag], body, cs, ps, by simpa [start] using es,
    write, load, stored.trans cs.symm, loaded.trans cs.symm, selected⟩

theorem reducedLimit :
    ∃ s v u, (saved s).all = ok v ∧ Saved.history.Commands.load v = ok u ∧
      v.val.length = 2 ∧ u.list.items.length = 2 ∧
      V2.Command.Within 2 (v.val.map History.view) ∧
      ¬ V2.Command.Within 1 (u.list.items.map History.view) := by
  obtain ⟨_,t,_,v,u,_,_,_,cs,_,_,write,load,stored,loaded,_⟩ := history
  refine ⟨t.commands,v,u,write,load,?_⟩
  have before := congrArg List.length (stored.trans cs)
  have after := congrArg List.length (loaded.trans cs)
  simp [V2.Command.Within] at before after ⊢
  omega

end Example
end Shell
