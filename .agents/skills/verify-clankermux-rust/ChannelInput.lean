import Channel
import InputProof

open Aeneas Aeneas.Std Result

namespace Receive

def row (v : gate.Updated) : V2.Channel.Entry :=
  ⟨v.id.val, v.last_input⟩

theorem predicate (v : gate.Updated) (id : Std.U64) :
    gate.selected v id = ok ((row v).id == id.val) := by
  by_cases h : v.id = id
  · simp [gate.selected, row, h]
  · have ne : v.id.val ≠ id.val := fun eq => h (UScalar.eq_of_val_eq eq)
    simp [gate.selected, row, h, ne]

abbrev Reply := core.result.Result Unit (gate.proto.message.ErrorCode × String)

def accepted : Reply → Bool
  | .Ok () => true
  | .Err _ => false

def failure (ch : Std.U32) : Reply → Option (Std.U32 × gate.proto.message.ErrorCode × String)
  | .Ok () => none
  | .Err (e, msg) => some (ch, e, msg)

theorem record (s : gate.Entries) (ch : Std.U32) (now : String) (result : Reply)
    (id : Std.U64) (rows : List V2.Channel.Entry)
    (selected : s.attached.map row = rows.find? (·.id == id.val)) :
    ∃ next, gate.after_input s ch now result = ok (failure ch result, next) ∧
      next.attached.map row = (V2.Channel.markFirst (accepted result) now id.val rows).find? (·.id == id.val) ∧
      (accepted result = false → next = s) := by
  rw [V2.Channel.first, ← selected]
  rcases s with ⟨_|_⟩ <;> rcases result with (_|⟨_,_⟩) <;>
    simp [gate.after_input, core.result.Result.is_ok, failure, accepted, V2.Channel.mark, row]

theorem forwarded (c : gate.Connection) (ch : Std.U32) (payload : Slice Std.U8)
    (n : Nat) (session : String)
    (allowed : V2.Access.channelWrite (Rendezvous.slot c ch) = .writable n session) :
    ∃ id sample bytes, c.input ch payload = ok (.Queue id sample bytes none) ∧
      id.val = n ∧ sample.id = session ∧ InputProof.data bytes none =
        ⟨payload.val.map (fun b => UInt8.ofBitVec b.bv), none⟩ := by
  obtain ⟨out, called, spec⟩ := input c ch payload
  simp only [V2.Channel.input, allowed] at spec
  cases out <;> simp [step] at spec
  rename_i id sample bytes ack
  cases ack with
  | none =>
    simp at spec
    refine ⟨id, sample, bytes, called, spec.1, spec.2.1, ?_⟩
    rw [← spec.2.2]
    rfl
  | some _ => simp at spec

def convert : InputProof.ResultCode → Option Reply
  | .Ok _ => some (.Ok ())
  | .Err (.NotRunning, message) => some (.Err (.NotRunning, message))
  | .Err (.InputOverflow, message) => some (.Err (.InputOverflow, message))
  | .Err _ => none

def errorCode : Reply → Option V2.ErrorCode
  | .Ok _ => none
  | .Err (e, _) => some (Admission.error e)

def effectCode : Except V2.ErrorCode Unit → Option V2.ErrorCode
  | .error e => some e
  | .ok _ => none

def diagnostic (on : Bool) (ch : Std.U32) (result : Except V2.ErrorCode Unit) :
    Option (Std.U32 × gate.proto.message.ErrorCode × String) :=
  match result with
  | .error .notRunning => some (ch, .NotRunning, V2.Input.notRunning on)
  | .error .inputOverflow => some (ch, .InputOverflow, V2.Input.overflow)
  | _ => none

theorem converted {on : Bool} (r : InputProof.ResultCode) (e : Except V2.ErrorCode Unit)
    (valid : InputProof.result on r = some e) :
    ∃ code, convert r = some code ∧ accepted code = e.isOk ∧ errorCode code = effectCode e ∧
      ∀ ch, failure ch code = diagnostic on ch e := by
  rcases r with (_|⟨v,msg⟩)
  · simp [InputProof.result] at valid
    subst e
    exact ⟨_, rfl, rfl, rfl, fun _ => rfl⟩
  · cases v <;> simp [InputProof.result] at valid
    all_goals
      obtain ⟨rfl,rfl⟩ := valid
      exact ⟨_, rfl, rfl, rfl, fun _ => rfl⟩

open InputProof

def liveEndpoint : V2.Input.Endpoint → Bool
  | .inactive => false
  | _ => true

def path (s : input.Session) : V2.Input.Endpoint × Nat :=
  match s.body, s.exited_at with
  | .Live l, none => (endpoint l, l.stream.offset.val)
  | _, _ => (.inactive, 0)

theorem livePath (live : input.Live) : liveEndpoint (endpoint live) = true := by
  unfold endpoint
  cases live.pty <;> rfl

def witness (s : input.Session) (accept : V2.Input.UnitData → Nat → Bool) : Prop :=
  ∀ live p, s.body = .Live live → s.exited_at = none → live.pty = some p →
    observed p.input.tx accept

theorem enqueue (s : input.Session) (bytes : Bytes) (done : Option Nat)
    (accept : V2.Input.UnitData → Nat → Bool) (sent : witness s accept) :
    ∃ r after, s.queue_input bytes done = ok (r, after) ∧
      (result (liveEndpoint (path s).1) r, seen after) = (V2.Input.enqueue (path s).1 (path s).2 (seen s)
        (data bytes done) accept).map some id ∧
      (∀ e, result (liveEndpoint (path s).1) r = some (.error e) → after = s) := by
  by_cases on : ∃ live, s.body = .Live live ∧ s.exited_at = none
  · obtain ⟨live, running, active⟩ := on
    simpa only [path, running, active, livePath] using queue s live running active bytes done accept
      (fun p => sent live p running active)
  · have idle : ∀ l, s.body = .Live l → s.exited_at ≠ none := fun l a b => on ⟨l, a, b⟩
    obtain ⟨r, raw, effect⟩ := inactive s idle bytes done accept 0
    refine ⟨r, s, raw, ?_, fun _ _ => rfl⟩
    have off : path s = (.inactive, 0) := by
      unfold path
      split
      · exact False.elim (on ⟨_, by assumption, by assumption⟩)
      · rfl
    rw [off]; exact effect

def selectedRow (rows : List gate.Updated) (id : Std.U64) : gate.Entries :=
  ⟨rows.find? (fun a => a.id.val == id.val)⟩

def lookup (rows : List gate.Updated) (id : Std.U64) :=
  rows.findM? (fun a => gate.selected a id)

theorem selectedAt (rows : List gate.Updated) (id : Std.U64) :
    lookup rows id = ok (selectedRow rows id).attached ∧
    (selectedRow rows id).attached.map row = (rows.map row).find? (·.id == id.val) := by
  constructor
  · induction rows with
    | nil => rfl
    | cons a rest ih =>
      unfold lookup selectedRow at *
      rw [List.findM?, predicate, List.find?_cons]
      simp only [row]
      cases h : (a.id.val == id.val)
      · exact (bind_ok _ _).trans ih
      · exact bind_ok _ _
  · rw [List.find?_map]
    rfl

theorem deliveryAttempt (c : gate.Connection) (ch : Std.U32) (payload : Slice Std.U8)
    (n : Nat) (session : String)
    (allowed : V2.Access.channelWrite (Rendezvous.slot c ch) = .writable n session)
    (sample : gate.Session → input.Session) (rows : gate.Session → List gate.Updated)
    (now : String) (accept : V2.Input.UnitData → Nat → Bool)
    (sent : witness (sample ⟨session⟩) accept) :
    let current := sample ⟨session⟩
    let unit : V2.Input.UnitData := ⟨payload.val.map (fun b => UInt8.ofBitVec b.bv), none⟩
    let attempt := V2.Input.enqueue (path current).1 (path current).2 (seen current) unit accept
    ∃ id selected bytes r after code next,
      c.input ch payload = ok (.Queue id selected bytes none) ∧
      id.val = n ∧ selected.id = session ∧ data bytes none = unit ∧
      (sample selected).queue_input bytes none = ok (r, after) ∧
      result (liveEndpoint (path current).1) r = some attempt.1 ∧ seen after = attempt.2 ∧
      convert r = some code ∧ errorCode code = effectCode attempt.1 ∧
      (attempt.1.isOk → lookup (rows selected) id = ok (selectedRow (rows selected) id).attached) ∧
      gate.after_input (selectedRow (rows selected) id) ch now code = ok (failure ch code, next) ∧
      failure ch code = diagnostic (liveEndpoint (path current).1) ch attempt.1 ∧
      next.attached.map row =
        (V2.Channel.markFirst attempt.1.isOk now n ((rows selected).map row)).find? (·.id == n) ∧
      (∀ e, attempt.1 = .error e → after = current ∧ next = selectedRow (rows selected) id) := by
  intro current unit attempt
  obtain ⟨id, ⟨sid⟩, bytes, raw, number, same, body⟩ := forwarded c ch payload n session allowed
  change sid = session at same
  subst sid
  obtain ⟨r, after, queued, projected, unchanged⟩ := enqueue current bytes none accept sent
  rw [body] at projected
  have pair : result (liveEndpoint (path current).1) r = some attempt.1 ∧ seen after = attempt.2 := Prod.mk.inj projected
  obtain ⟨code, conversion, success, codeSpec, detail⟩ := converted r attempt.1 pair.1
  obtain ⟨next, completed, updated, stable⟩ :=
    record _ ch now code id _ (selectedAt (rows ⟨session⟩) id).2
  refine ⟨_, _, _, _, _, _, _, raw, number, rfl, body, queued, pair.1, pair.2, conversion, codeSpec,
    fun _ => (selectedAt _ _).1, completed, detail ch, ?_, ?_⟩
  · rw [success, number] at updated
    exact updated
  · intro e denied
    exact ⟨unchanged e (pair.1.trans (congrArg some denied)), stable (by rw [success, denied]; rfl)⟩

end Receive
