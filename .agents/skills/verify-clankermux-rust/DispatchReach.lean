import DispatchPacket
open Aeneas Aeneas.Std Result
open V2.Dispatch
open V2.Writer

namespace Operation

variable {T Visible Local : Type}

def call : Path T → Option gate.proto.catalog.Call
  | .dispatched _ _ x _ _ => some x
  | _ => none

def effect : Path T → Option gate.proto.catalog.Call
  | .dispatched _ _ _ out _ => out.2.1.map (·.2.1)
  | _ => none

def after (before : State Visible Local) (apply : gate.proto.catalog.Call → State Visible Local) (p : Path T) :=
  ((effect p).map apply).getD before

def receipt : Action T → Option (Except Failure (Option T))
  | .reply v => some (.ok (some v))
  | .empty => some (.ok none)
  | .reject reason => some (.error reason)
  | _ => none

def value (x : Offer (T := T)) := (x.1.val, report x.2.1 x.2.2)

def returned (prior : Bool) (id : Std.I64) (p : Path T) : V2.Dispatch.Outcome T :=
  match p with
  | .denied key code => ⟨key.val, .reject ⟨.access, Admission.error code, deniedMessage⟩, prior⟩
  | .unknown _ e _ => ⟨id.val, .reject ⟨.parse, Admission.error e.1, e.2⟩, prior⟩
  | .dispatched _ _ _ out _ => read id out

theorem now (c : gate.Connection) (r : Admission.Request) (d : gate.Decoded)
    (handler : gate.proto.catalog.Call → gate.Answers T) (p : Path T) (allowed : reflects c r d handler p) :
    (immediate p).map value =
      (receipt (returned c.subscribed r.id p).action).map fun result => (r.id.val, result) := by
  cases p with
  | denied key code =>
    obtain ⟨same, _⟩ := allowed
    cases same; rfl
  | unknown raw issue sent =>
    obtain ⟨_, _, same, _⟩ := allowed
    cases same; rfl
  | dispatched raw key selected out sent =>
    obtain ⟨_, _, _, same, _, _, _, _, actual⟩ := allowed
    have id := congrArg V2.Dispatch.Outcome.id actual
    change (read r.id out).id = r.id.val at id
    cases same
    rcases out with ⟨step, seen, subscribed⟩
    rcases step with ((_ | _ | _ | _ | _ | _) | _)
    all_goals simp [immediate, attempted, value, receipt, returned, read, report] at id ⊢
    all_goals exact id

theorem visible (c : gate.Connection) (r : Admission.Request) (d : gate.Decoded)
    (handler : gate.proto.catalog.Call → gate.Answers T) (p : Path T) (allowed : reflects c r d handler p)
    (before : State Visible Local) (apply : gate.proto.catalog.Call → State Visible Local)
    (owner : ∀ x, effect p = some x → legal (method x) before (apply x)) :
    match call p with
    | none => effect p = none ∧ after before apply p = before
    | some x =>
      legal (method x) before (after before apply p) ∧
      ((method x).kind = .read →
        effect p = some x ∧ (returned c.subscribed r.id p).subscribed = c.subscribed) := by
  cases p with
  | denied | unknown => exact ⟨rfl, rfl⟩
  | dispatched raw key x out sent =>
    obtain ⟨_, _, _, _, _, _, _, same, routed⟩ := allowed
    have observed (readOnly : (method x).kind = .read) :
        effect (.dispatched raw key x out sent) = some x := by
      rw [effect, same]
      cases x <;> simp_all only [method, V2.Method.kind, reduceCtorEq, invoked, Option.map_some]
    constructor
    · intro readOnly
      rw [after, observed readOnly]
      exact owner x (observed readOnly) readOnly
    · intro readOnly
      refine ⟨observed readOnly, ?_⟩
      rw [returned, routed]
      generalize reports _ x = result
      cases x <;> cases result <;> first | rfl | contradiction

theorem complete (c : gate.Connection) (r : Admission.Request) (bound : Admission.bounded c r)
    (decode : Operand → gate.Decoded) (handler : gate.proto.catalog.Call → gate.Answers T)
    (w : writer.Writer) (rx : WriterProof.Outcome) (encode : T → V2.Json) (frames : Frames)
    {key : Nat} {start q : Queue} {calls : List (Delta TrafficItem)}
    (cap : gate.proto.limits.cap c.registry.config.limits.max_frame = ok w.max_frame)
    (prior : Traffic key w.max_frame.val Prod.snd start calls q)
    (allowed : q.allowsTx (core.result.Result.ok? rx)) (count : w.queued.val = q.queued)
    (capacity : highWater + 4 * w.max_frame.val ≤ Std.Usize.max) :
    let limit := V2.cap c.registry.config.limits.max_frame.val Std.Usize.max
    ∃ p, dispatch c r decode handler = ok p ∧ reflects c r (decode r.params) handler p ∧
      (immediate p).map value = (receipt (returned c.subscribed r.id p).action).map (fun result => (r.id.val, result)) ∧
      ∀ id source out, immediate p = some (id, source, out) →
        Encodings frames limit (payload encode) id.val (report source out) →
        w.queued.val + (frames.final limit (payload encode) id.val (report source out)).val.length ≤ Std.Usize.max →
        Sent (key := key) (start := start) (q := q) (calls := calls) w rx id source out (payload encode) frames := by
  simp only [← Budget.capped cap]
  obtain ⟨p, checked, reflects⟩ := path c r bound decode handler
  exact ⟨p, checked, reflects, now c r _ handler p reflects,
    fun id source out _ supplied room => offered w rx id source out _ frames supplied prior allowed count room capacity⟩
end Operation
