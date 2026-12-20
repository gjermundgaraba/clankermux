import V2.Pending
import Access

open Aeneas Aeneas.Std Result gate
namespace Ticket
open std.collections.hash.map

abbrev Entry := Std.I64 × Std.U64 × tokio.sync.oneshot.Sender Unit

def serial (rows : List Entry) (id : Int) : Option Nat :=
  (rows.find? fun e => e.1.val == id).map fun e => e.2.1.val

def state (p : PendingMap) : V2.Pending.State :=
  ⟨p.serial.val, serial p.by_id.entries⟩

def claim (c : Claim) : V2.Pending.Claim := ⟨c.id.val, c.serial.val⟩

private theorem key (x y : Std.I64) :
    (x == y) = (x.val == y.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => h ▸ rfl, IScalar.eq_of_val_eq⟩

private theorem lookup (rows : List Entry) (id : Std.I64) :
    serial rows id.val =
      (rows.find? fun e => e.1 == id).map fun e => e.2.1.val := by
  simp [serial, key]

private theorem filtered (rows : List Entry) (id : Std.I64) (i : Int) :
    serial (rows.filter fun e => e.1 != id) i =
      if i = id.val then none else serial rows i := by
  simp only [serial, List.find?_filter]
  split
  · rename_i h
    rw [h, List.find?_eq_none.mpr]
    · rfl
    · intro x _
      simp [bne, key]
  · rename_i h
    congr 1
    apply List.find?_congr
    intro e _
    by_cases eq : e.1.val = i <;> simp [bne, key, eq, h]

theorem initial :
    ∃ p, gate.fresh = ok p ∧ state p = V2.Pending.empty :=
  ⟨⟨⟨[]⟩, 0#u64⟩, by simp [fresh, PendingMap.Insts.CoreDefaultDefault.default,
    HashMapKVSGlobal.Insts.CoreDefaultDefault.default, core.default.DefaultU64.default]; apply UScalar.eq_of_val_eq; rfl, rfl⟩

theorem clear (p : PendingMap) :
    ∃ next, p.clear = ok next ∧ state next = V2.Pending.disconnect (state p) := by
  exact ⟨{ p with by_id := ⟨[]⟩ }, by simp [PendingMap.clear, HashMap.clear], rfl⟩

private theorem nextSerial (s : Std.U64) (room : s.val < Std.U64.max) :
    ∃ n, s + 1#u64 = ok n ∧ n.val = s.val + 1 := by
  change ∃ n, UScalar.tryMk .U64 (s.val + 1) = ok n ∧ _
  have lt : s.val + 1 < 18446744073709551616 := by scalar_tac
  simp [UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption, lt, UScalar.ofNatCore_val_eq]

theorem register (p : PendingMap) (id : Std.I64) (stop : Nat) (room : p.serial.val < Std.U64.max) :
    ∃ c next, gate.register p id stop stop = ok ((c, stop), next) ∧
      (next.by_id.entries.find? (fun e => e.1 == id)).map (·.2.2) = some stop ∧
      (claim c, state next) = V2.Pending.register (state p) id.val := by
  obtain ⟨n, add, value⟩ := nextSerial p.serial room
  simp only [gate.register, add, bind_ok, HashMap.insert]
  refine ⟨_, _, rfl, by simp, ?_⟩
  simp [state, claim, V2.Pending.register, value]
  funext i
  simp only [serial, List.find?_cons]
  by_cases eq : i = id.val
  · simp [eq, value]
  · rw [show (id.val == i) = false from beq_eq_false_iff_ne.mpr (Ne.symm eq), ite_eq_right eq]
    exact (filtered p.by_id.entries id i).trans (ite_eq_right eq)

abbrev Answer (T : Type) := core.result.Result T gate.proto.message.ErrorCode

def outcome {T : Type} : Answer T → Option V2.ErrorCode
  | .Ok _ => none
  | .Err e => some (Admission.error e)

def terminal {T : Type} : Option (Std.I64 × Answer T) → List V2.Pending.Terminal
  | none => []
  | some (id, .Ok _) => [.answer id.val]
  | some (id, .Err e) => [.reject id.val (Admission.error e)]

private theorem noTerminal {T : Type} {r : Option (Std.I64 × Answer T)} (h : terminal r = []) :
    r = none := by
  rcases r with (_ | ⟨_, answer⟩)
  · rfl
  · cases answer <;> contradiction

theorem resolve {T E : Type} (p : PendingMap) (c : Claim) (out : core.result.Result T E) :
    if (state p).active c.id.val = some c.serial.val then
      ∃ next, gate.finish_detail p c out = ok (some (c.id, out), next) ∧
        state next = V2.Pending.remove (state p) c.id.val
    else gate.finish_detail p c out = ok (none, p) := by
  simp only [gate.finish_detail, HashMap.get, bind_ok, HashMap.remove, state, lookup]
  cases found : p.by_id.entries.find? (fun e => e.1 == c.id) with
  | none => simp [core.option.Option.is_some_and]
  | some pair =>
    rcases pair with ⟨_, serial, _⟩
    simp only [core.option.Option.is_some_and, Option.map_some,
      gate.finish_detail.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairU64SenderTupleBool.call_once,
      Option.some.injEq]
    by_cases eq : serial = c.serial
    · subst serial
      cases out <;> simp [V2.Pending.remove, filtered, funext_iff]
    · have neq : serial.val ≠ c.serial.val := fun h => eq (UScalar.eq_of_val_eq h)
      simp [eq, neq]

theorem finish (p : PendingMap) (c : Claim) {T : Type} (out : Answer T) :
    ∃ result next, gate.finish p c out = ok (result, next) ∧
      (terminal result, state next) = V2.Pending.finish (state p) (claim c) (outcome out) ∧
      (∀ id answer, result = some (id, answer) → id = c.id ∧ answer = out) ∧ (result = none → next = p) := by
  have exactResult := resolve p c out
  unfold gate.finish
  split at exactResult
  · next live =>
    obtain ⟨next, ran, same⟩ := exactResult
    refine ⟨_, next, ran, ?_, ?_, ?_⟩
    · cases out <;> simp [terminal, outcome, V2.Pending.finish, claim, live, same]
    · simp
    · simp
  · next late =>
    exact ⟨_, p, exactResult, by simp [terminal, V2.Pending.finish, claim, late], by simp, fun _ => rfl⟩

def cancelResult (caller : Int) (reply : Option (Std.I64 × gate.proto.message.ErrorCode))
    (result : gate.proto.message.Cancelled) : List V2.Pending.Terminal :=
  (reply.toList.map fun pair => .reject pair.1.val (Admission.error pair.2)) ++
    [.cancelled caller result.cancelled]

theorem cancel (p : PendingMap) (caller : Std.I64) (q : gate.proto.message.CancelParams) :
    ∃ reply result next, gate.cancel p q = ok ((reply, result), next) ∧
      (cancelResult caller.val reply result, state next) =
        V2.Pending.cancel (state p) caller.val q.id.val := by
  simp only [gate.cancel, HashMap.remove, bind_ok, V2.Pending.cancel, state, lookup]
  cases found : p.by_id.entries.find? (fun e => e.1 == q.id) with
  | none =>
    simp [cancelResult, core.option.Option.is_some, funext_iff, filtered]
    rw [lookup, found]; rfl
  | some pair =>
    simp [cancelResult, core.option.Option.is_some, V2.Pending.remove, Admission.error, funext_iff, filtered]

theorem canceledCannotWin (p : PendingMap) (c : Claim) (caller : Std.I64)
    (q : gate.proto.message.CancelParams) (target : q.id = c.id)
    (issued : c.serial.val ≤ p.serial.val)
    (later : List V2.Pending.Action) {T : Type} (out : Answer T) :
    ∃ reply result after, gate.cancel p q = ok ((reply, result), after) ∧
      ∀ next : PendingMap, state next = later.foldl V2.Pending.step (state after) →
        gate.finish next c out = ok (none, next) := by
  obtain ⟨reply, result, after, canceled, agrees⟩ := cancel p caller q
  refine ⟨_, _, _, canceled, ?_⟩
  intro next run
  have advance : state after = (V2.Pending.cancel (state p) caller.val (claim c).id).2 := by
    simpa only [target, claim] using congrArg Prod.snd agrees
  rw [advance] at run
  have silent := V2.Pending.noLateReply (state p) (claim c) caller.val issued later (outcome out)
  rw [← run] at silent
  obtain ⟨reported, last, completion, refinement, _, same⟩ := finish next c out
  rw [silent] at refinement
  have nothing : terminal reported = [] := congrArg Prod.fst refinement
  have stop := noTerminal nothing
  simpa only [stop, same stop] using completion

theorem cancelling (p : PendingMap) (caller : Std.I64) (q : gate.proto.message.CancelParams) :
    ∃ reply result next, gate.cancelling p caller q = ok ((caller, reply, result), next) ∧
      (cancelResult caller.val reply result, state next) = V2.Pending.cancel (state p) caller.val q.id.val := by
  obtain ⟨reply, result, next, action, model⟩ := cancel p caller q
  exact ⟨reply, result, next, by simp [gate.cancelling, action], model⟩

theorem reuse {T U : Type} (p : PendingMap) (id caller : Std.I64) (first : Answer T) (last : U)
    (firstStop nextStop : Nat) (room : p.serial.val + 2 ≤ Std.U64.max) :
    ∃ old a reply result b fresh d final,
      gate.register p id firstStop firstStop = ok ((old, firstStop), a) ∧
      gate.cancelling a caller ⟨id⟩ = ok ((caller, reply, result), b) ∧
      cancelResult caller.val reply result =
        [.reject id.val .cancelled, .cancelled caller.val true] ∧
      gate.register b id nextStop nextStop = ok ((fresh, nextStop), d) ∧
      old.serial ≠ fresh.serial ∧
      gate.finish d old first = ok (none, d) ∧
      gate.finish d fresh (.Ok last) = ok (some (id, .Ok last), final) ∧
      (state final).active id.val = none := by
  obtain ⟨old, a, registered, _, spec⟩ := register p id firstStop (by omega)
  obtain ⟨reply, result, b, stopped, observed⟩ := cancelling a caller ⟨id⟩
  obtain ⟨c1, s1⟩ := Prod.mk.inj spec
  change (cancelResult caller.val reply result, state b) = V2.Pending.cancel (state a) caller.val id.val at observed
  rw [s1] at observed
  simp [V2.Pending.cancel] at observed
  obtain ⟨reported, s2⟩ := observed
  have serial : b.serial.val = p.serial.val + 1 := congrArg V2.Pending.State.serial s2
  obtain ⟨fresh, d, current, _, spec'⟩ := register b id nextStop (by omega)
  obtain ⟨c2, s3⟩ := Prod.mk.inj spec'
  have stamp : old.serial.val = p.serial.val + 1 := congrArg V2.Pending.Claim.generation c1
  have later : fresh.serial.val = b.serial.val + 1 := congrArg V2.Pending.Claim.generation c2
  have different : old.serial ≠ fresh.serial := by intro eq; rw [eq] at stamp; omega
  obtain ⟨r, n, rejected, prior, _, same⟩ := finish d old first
  have before : (state d).active (claim old).id ≠ some (claim old).generation := by
    rw [s3, c1]
    simp; exact ne_of_gt (show (state p).serial < (state b).serial by change p.serial.val < b.serial.val; omega)
  simp only [V2.Pending.finish, ite_eq_right before] at prior
  have silent : terminal r = [] := congrArg Prod.fst prior
  have empty := noTerminal silent
  rw [same empty, empty] at rejected
  obtain ⟨res, final, completed, agree, passed, _⟩ := finish d fresh (.Ok last)
  refine ⟨old, a, reply, result, b, fresh, d, final, registered, stopped, reported,
    current, different, rejected, ?_, ?_⟩
  · have matched : terminal res = [.answer id.val] := by
      rw [s3, c2] at agree
      simpa [V2.Pending.register, V2.Pending.finish, outcome] using congrArg Prod.fst agree
    cases res with
    | none => contradiction
    | some pair =>
      have freshId : fresh.id = id := IScalar.eq_of_val_eq (congrArg V2.Pending.Claim.id c2)
      rw [show pair = (fresh.id, .Ok last) from Prod.ext (passed pair.1 pair.2 rfl).1 (passed pair.1 pair.2 rfl).2, freshId] at completed
      exact completed
  · rw [s3, c2] at agree
    rw [show state final = _ from congrArg Prod.snd agree]
    simp [V2.Pending.finish, V2.Pending.remove]

theorem queue (id : Std.I64) {W : Type} (armed : Option W)
    (queued : core.result.Result Unit gate.proto.message.ErrorCode) :
    gate.after_queue id armed queued = ok (match queued with
      | .Err code => .Err code
      | .Ok _ => .Ok (if V2.Pending.cancellable .send armed.isSome then some id else none)) := by
  cases queued <;> cases armed <;>
    simp [gate.after_queue, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      gate.core.option.Option.as_ref, core.option.Option.map, V2.Pending.cancellable,
      gate.after_queue.closure.Insts.CoreOpsFunctionFnOnceTupleShared0TI64.call_once]

def progress {W T C : Type} : gate.Progress W T C → V2.Pending.Progress W T C
  | .Finish c e => .finish (claim c) (Admission.error e)
  | .Reject i e => .reject i.val (Admission.error e)
  | .Reply i cursor => .reply i.val cursor
  | .Spawn (c, _) w t cursor => .spawn (claim c) w t cursor

def initiate {W T : Type} (p : PendingMap) (id : Std.I64) (stop : Nat) (arm : Option (W × T)) :
    Result (Option (Claim × tokio.sync.oneshot.Receiver Unit) × PendingMap) := do
  let request ← gate.after_queue id arm (.Ok ())
  match request with
  | .Ok none => ok (none, p)
  | .Ok (some target) =>
    let (c, next) ← gate.register p target stop stop
    ok (some c, next)
  | .Err _ => fail .undef

theorem acknowledged {W T C : Type} (p : PendingMap) (id : Std.I64) (cursor : C)
    (stop : Nat) (armed : Option (W × T)) (fits : armed.isSome → p.serial.val < Std.U64.max) :
    let (send, after) := V2.Pending.queued (state p) id.val cursor armed
    ∃ token next, initiate p id stop armed = ok (token, next) ∧ state next = after ∧
      ∀ written : core.result.Result Unit Unit, ∃ out,
        gate.after_write id cursor armed token written = ok out ∧
        progress out = V2.Pending.acknowledge send (match written with | .Ok _ => true | .Err _ => false) := by
  cases armed with
  | none =>
    refine ⟨none, p, by simp [initiate, queue, V2.Pending.cancellable], rfl, ?_⟩
    intro written
    cases written <;> simp [gate.after_write, core.result.Result.is_err, progress,
      V2.Pending.acknowledge, Admission.error]
  | some pair =>
    rcases pair with ⟨w,t⟩
    obtain ⟨c, n, register, _, spec⟩ := register p id stop (fits rfl)
    simp only [V2.Pending.queued, ← spec]
    refine ⟨some (c, stop), n, ?_, rfl, ?_⟩
    · simp [initiate, queue, V2.Pending.cancellable, register]
    intro written
    cases written <;> simp [gate.after_write, core.result.Result.is_err, progress,
      V2.Pending.acknowledge, Admission.error]

theorem launch (p : PendingMap) (armed : Bool) (id : Std.I64) (stop : Nat) (room : p.serial.val < Std.U64.max) :
    ∃ c next, gate.wait_ticket p id stop stop = ok ((c, stop), next) ∧ gate.follow_ticket p id stop stop = ok ((c, stop), next) ∧
      (next.by_id.entries.find? (fun e => e.1 == id)).map (·.2.2) = some stop ∧
      V2.Pending.ticket (state p) id.val .wait armed = some (claim c, state next) ∧
      V2.Pending.ticket (state p) id.val .follow armed = some (claim c, state next) := by
  obtain ⟨c, next, act, token, eq⟩ := register p id stop room
  refine ⟨c, next, act, act, token, ?_⟩
  simp [V2.Pending.ticket, V2.Pending.cancellable, eq]

theorem arm {T : Type} (wait : Option (Required T)) :
    gate.arm_send wait = ok (match wait with
      | none => .Ok none
      | some w => match w.until with
        | .Ok value => .Ok (some (value, w.timeout_ms.map (fun ms => 1000000 * ms.val)))
        | .Err e => .Err e) := by
  cases wait with
  | none => simp [gate.arm_send, core.option.Option.map]
  | some w =>
    rcases w with ⟨out, timeout⟩
    cases out <;> cases timeout <;>
      simp [gate.arm_send, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.option.Option.map, core.time.Duration.from_millis,
        arm_send.closure.Insts.CoreOpsFunctionFnOnceTuplePairTOptionU64PairTOptionDuration.call_once,
        arm_send.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU64Duration.call_once]

theorem waited {T C : Type} (cursor : C) (out : Answer T) :
    gate.sent cursor out = ok (match out with
      | .Ok x => .Ok ⟨cursor, some x⟩
      | .Err e => .Err e) := by
  cases out <;> simp [sent, core.result.Result.map, sent.closure.Insts.CoreOpsFunctionFnOnceTupleTSent.call_once]

theorem sendReuse {W C Y T : Type} (p : PendingMap) (id caller : Std.I64) (w : W)
    (ms : Option Std.U64) (cursor : C) (answer : Answer Y) (last : T)
    (firstStop nextStop : Nat) (room : p.serial.val + 2 ≤ Std.U64.max) :
    ∃ armed old after reply found cleared fresh reused late final,
      gate.arm_send (some ⟨.Ok w, ms⟩) = ok (.Ok armed) ∧
      initiate p id firstStop armed = ok (some (old, firstStop), after) ∧
      gate.cancelling after caller ⟨id⟩ = ok ((caller, reply, found), cleared) ∧
      cancelResult caller.val reply found = [.reject id.val .cancelled, .cancelled caller.val true] ∧
      gate.wait_ticket cleared id nextStop nextStop = ok ((fresh, nextStop), reused) ∧
      old.serial ≠ fresh.serial ∧
      gate.after_write id cursor armed (some (old, firstStop)) (.Ok ()) =
        ok (.Spawn (old, firstStop) w (ms.map (fun n => 1000000 * n.val)) cursor) ∧
      gate.sent cursor answer = ok late ∧ gate.finish reused old late = ok (none, reused) ∧
      gate.finish reused fresh (.Ok last) = ok (some (id, .Ok last), final) ∧
      (state final).active id.val = none := by
  let late : Answer (gate.Sent C Y) := match answer with
    | .Ok x => .Ok ⟨cursor, some x⟩
    | .Err e => .Err e
  obtain ⟨old, a, reply, result, b, fresh, d, final, reg, cancel, reported, again, distinct,
      ignored, completed, done⟩ := reuse p id caller late last firstStop nextStop room
  refine ⟨some (w, ms.map (fun n => 1000000 * n.val)), old, a, reply, result, b, fresh, d, late,
    final, arm _, ?_, cancel, reported, again, distinct, ?_, waited cursor answer, ignored, completed, done⟩
  · simp [initiate, queue, V2.Pending.cancellable, reg]
  · simp [gate.after_write, core.result.Result.is_err]

theorem stopped {T : Type} (p : PendingMap) (c : Claim) (out : Answer T) :
    ∃ next, gate.disconnect p = ok next ∧ state next = V2.Pending.disconnect (state p) ∧ gate.finish next c out = ok (none, next) := by
  obtain ⟨next, cleared, spec⟩ := clear p
  obtain ⟨reply, after, actual, agrees, _, unchanged⟩ := finish next c out
  rw [spec] at agrees
  have silent : terminal reply = [] := by
    simpa [V2.Pending.finish, V2.Pending.disconnect] using congrArg Prod.fst agrees
  have lost := noTerminal silent
  exact ⟨next, cleared, spec, by simpa only [lost, unchanged lost] using actual⟩

theorem acknowledgedAfterCancel {T W C : Type} (p : PendingMap) (id caller : Std.I64)
    (w : W) (timeout : T) (cursor : C) (stop : Nat) (room : p.serial.val < Std.U64.max)
    {Y : Type} (answer : Answer Y) :
    ∃ c after r found cleared, initiate p id stop (some (w, timeout)) = ok (some (c, stop), after) ∧
      gate.cancelling after caller ⟨id⟩ = ok ((caller, r, found), cleared) ∧
      cancelResult caller.val r found = [.reject id.val .cancelled, .cancelled caller.val true] ∧
      gate.after_write id cursor (some (w, timeout)) (some (c, stop)) (.Err ()) =
        ok (.Finish c .Internal) ∧
      gate.finish cleared c (.Err .Internal : Answer Unit) = ok (none, cleared) ∧
      gate.after_write id cursor (some (w, timeout)) (some (c, stop)) (.Ok ()) =
        ok (.Spawn (c, stop) w timeout cursor) ∧
      gate.finish cleared c answer = ok (none, cleared) := by
  obtain ⟨c, after, reg, _, agrees⟩ := register p id stop room
  have fields : c.id = id ∧ c.serial.val = after.serial.val := by
    simp [claim, state, V2.Pending.register] at agrees
    exact ⟨IScalar.eq_of_val_eq agrees.1, agrees.2.1.trans agrees.2.2.1.symm⟩
  obtain ⟨r, result, next, cancel, spec⟩ := cancelling after caller ⟨id⟩
  have silent : ∀ {T : Type} (b : Answer T), gate.finish next c b = ok (none, next) := by
    intro T b
    obtain ⟨a, b', c', same, done⟩ :=
      canceledCannotWin after c caller ⟨id⟩ fields.1.symm (Nat.le_of_eq fields.2) [] b
    rw [gate.cancelling, same, bind_ok] at cancel
    change ok ((caller, a, b'), c') = ok _ at cancel
    rw [ok.injEq] at cancel
    have eq := congrArg Prod.snd cancel
    exact done _ (congrArg state eq.symm)
  refine ⟨c, after, r, result, next, ?_, cancel, ?_, ?_, silent _, ?_, silent _⟩
  · simp [initiate, queue, V2.Pending.cancellable, reg]
  · have afterEq := congrArg Prod.snd agrees
    simp only at afterEq
    rw [afterEq] at spec
    simpa [V2.Pending.register, V2.Pending.cancel] using congrArg Prod.fst spec
  · simp [gate.after_write, core.result.Result.is_err]
  · simp [gate.after_write, core.result.Result.is_err]

theorem schedule {T : Type} (chain : gate.Chain T) (task : T) :
    ∃ waiting next, gate.schedule chain task = ok (waiting, next) ∧
      (waiting, V2.Pending.Chain.mk next.send_chain) = V2.Pending.schedule ⟨chain.send_chain⟩ task := by
  rcases chain with ⟨_ | prev⟩ <;> simp [gate.schedule, core.option.Option.take, V2.Pending.schedule]

theorem chain {T : Type} (prior : gate.Chain T) (first second : T) (joined : T → Bool) :
    ∃ old next wait final, gate.schedule prior first = ok (old, next) ∧
      gate.schedule next second = ok (wait, final) ∧
      V2.Pending.permitted wait joined = joined first := by
  obtain ⟨old, next, one, shape⟩ := schedule prior first
  obtain ⟨wait, last, two, shape'⟩ := schedule next second
  refine ⟨old, next, wait, last, one, two, ?_⟩
  have step := congrArg Prod.snd shape
  have pred := congrArg Prod.fst shape'
  change wait = (V2.Pending.schedule ⟨next.send_chain⟩ second).1 at pred
  simp only at step
  rw [pred, step]
  exact V2.Pending.sameSession _ first second joined

theorem blocked {C T : Type} (p : PendingMap) (id inspect caller : Std.I64) (stop : Nat)
    (different : id.val ≠ inspect.val) (other : id.val ≠ caller.val)
    (cursor : C) (session : T) (free : (state p).active id.val = none) :
    ∃ inspectReply refusal r found next,
      initiate (W := Unit) (T := Unit) p id stop none = ok (none, p) ∧
      gate.inspected inspect session = ok inspectReply ∧
      gate.cancelling p caller ⟨id⟩ = ok ((caller, r, found), next) ∧
      cancelResult caller.val r found = [.cancelled caller.val false] ∧ state next = state p ∧
      gate.after_write (W := Unit) (T := Unit) id cursor none none (.Err ()) = ok refusal ∧
      progress refusal = .reject id.val .internal ∧
      (let seen := V2.Pending.settle [id.val, inspect.val] (.answer inspectReply.1.val)
       let asked := (cancelResult caller.val r found).foldl V2.Pending.settle (seen ++ [caller.val])
       seen = [id.val] ∧ asked = [id.val] ∧
         V2.Pending.settle asked (.reject id.val .internal) = []) := by
  obtain ⟨r, found, next, act, agrees⟩ := cancelling p caller ⟨id⟩
  simp [V2.Pending.cancel, free] at agrees
  refine ⟨(inspect, session), .Reject id .Internal, r, found, next, ?_, rfl, act, agrees.1, agrees.2, ?_, rfl, ?_⟩
  · simp [initiate, queue, V2.Pending.cancellable]
  · simp [gate.after_write, core.result.Result.is_err]
  · rw [agrees.1]
    exact V2.Pending.plainOutstanding _ _ _ different other
theorem exhausted (p : PendingMap) (id : Std.I64) (stop : Nat) (out : p.serial.val = Std.U64.max) :
    gate.register p id stop stop = fail .integerOverflow := by
  have plus : p.serial + 1#u64 = fail .integerOverflow := by
    change UScalar.tryMk .U64 (p.serial.val + 1) = _
    rw [out]
    simp [UScalar.tryMk, UScalar.tryMkOpt, U64.max_eq]
  simp [gate.register, plus]

theorem isolated {T : Type} (task : T) :
    ∃ s next, gate.first (T := T) = ok s ∧ gate.schedule s task = ok (none, next) ∧
      next.send_chain = some task := by
  simp [gate.first, gate.schedule, core.option.Option.take]


end Ticket
