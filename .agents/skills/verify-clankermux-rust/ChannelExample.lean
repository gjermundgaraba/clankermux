import ChannelReport
import Budget

open Aeneas Aeneas.Std Result

open InputProof
namespace Receive.Example

def sessionId := "3f42c980-8cae-4451-abe5-712c1d32bdec"

def channel (registry : gate.Registry) (engine : String) : gate.Connection :=
  ⟨registry, some {Rendezvous.Example.peer with engine := some engine}, false, .Interact (some sessionId),
    ⟨[(7#u32, ⟨13#u64, false, some ⟨sessionId⟩, 29#u64, false, false⟩)]⟩⟩

def sampled (free : Nat) (output : Std.U64) (prior : Option Std.U64) : input.Session :=
  ⟨.Live ⟨⟨output⟩, some ⟨⟨fun _ => true, some free⟩⟩⟩, none, prior, false⟩

private theorem ready (free : Nat) (output : Std.U64) (prior : Option Std.U64) : witness (sampled free output prior) (fun _ _ => true) := by
  intro l p live _ present
  cases live
  cases present
  intro u
  rfl

def entries : List gate.Updated :=
  [⟨3#u64, some "early"⟩, ⟨13#u64, some "old"⟩]

def body : Slice Std.U8 := Slice.from [0#u8, 255#u8] (by simp; scalar_tac)

def marked (next : gate.Entries) (stamp : String) : Prop :=
  next.attached.map row = some ⟨13, some stamp⟩

def wire : Slice Std.U8 :=
  .from [17#u8, 0#u8, 7#u8, 0#u8, 0#u8, 0#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 255#u8] (by scalar_tac)

theorem twoBytes (registry : gate.Registry) (engine : String) (room : 2 ≤ registry.config.limits.max_frame.val) (free : Nat) (prior : Option Std.U64)
    {s c l xs ms} (history : Reachable c l xs ms s) (fits : UScalar.inBounds .U64 xs.length) :
    ∃ h g output id selected bytes r after code next,
      _root_.proto.frame.parse_frame wire registry.config.limits.max_frame = ok (.Ok (h, body)) ∧
      Rendezvous.header g = headerView h ∧
      (channel registry engine).route g body = ok (.Ok (.Input (7#u32) body)) ∧
      s.offset = ok output ∧ output.val = xs.length ∧
      (channel registry engine).input (7#u32) body = ok (.Queue id selected bytes none) ∧
      id.val = 13 ∧ selected.id = sessionId ∧ data bytes none = ⟨[0, 255], none⟩ ∧
      (sampled free output prior).queue_input bytes none = ok (r, after) ∧
      convert r = some code ∧ gate.after_input (selectedRow entries id) (7#u32) "now" code =
        ok (failure (7#u32) code, next) ∧
      (if 2 ≤ free then
        result true r = some (.ok ()) ∧ seen after = ⟨some xs.length, true⟩ ∧
        failure (7#u32) code = none ∧ marked next "now"
       else
        result true r = some (.error .inputOverflow) ∧ after = sampled free output prior ∧
        failure (7#u32) code = some (7#u32, .InputOverflow, V2.Input.overflow) ∧ marked next "old") := by
  obtain ⟨h, g, parsed, _, converted, routed⟩ :=
    encoded (channel registry engine) rfl false (7#u32) (2#u32) (by decide) wire body rfl rfl room (by simp)
  let output := UScalar.ofNatCore xs.length fits
  have stamp : output.val = xs.length := UScalar.ofNatCore_val_eq fits
  have cursor : s.offset = ok output := by rw [(byteCursors history).2.2, checkedMk fits]
  obtain ⟨id, who, bytes, r, after, code, next, initial, number, selected, exactBytes, actual,
    res, changed, conv, error, _, finished, detail, update, stable⟩ :=
    deliveryAttempt (channel registry engine) (7#u32) body 13 sessionId (by
      simp [channel, Rendezvous.slot, Admission.handle, V2.Access.channelWrite])
      (fun _ => sampled free output prior) (fun _ => entries) "now" (fun _ _ => true) (ready free output prior)
  refine ⟨h, g, output, _, _, _, _, _, _, _, parsed, converted, routed, cursor, stamp, initial, number, selected, exactBytes, actual, conv, finished, ?_⟩
  by_cases enough : 2 ≤ free
  · simp [enough, sampled, path, endpoint, V2.Input.enqueue, V2.Input.attempt, V2.Input.push,
      V2.Input.reserve, V2.Input.note, body, seen] at res changed error detail update
    rw [ite_eq_left enough]
    exact ⟨res, by rw [← stamp]; simpa [seen] using changed, detail, update⟩
  · simp [enough, sampled, path, endpoint, V2.Input.enqueue, V2.Input.attempt, V2.Input.push,
      V2.Input.reserve, body] at res error stable detail update
    rw [ite_eq_right enough]
    exact ⟨res, stable.1, detail, update⟩

def closed (active hasPty : Bool) : input.Session :=
  let pty := if hasPty then some ⟨⟨fun _ => false, some 2⟩⟩ else none
  ⟨.Live ⟨⟨17#u64⟩, pty⟩, if active then none else some "earlier", some 9#u64, false⟩

theorem rejected (registry : gate.Registry) (engine : String) (active hasPty : Bool) :
    let sample := closed active hasPty
    let message := V2.Input.notRunning active
    let initial := V2.Payload.errorObject none .notRunning message
    ∃ id selected bytes r code,
      (channel registry engine).input (7#u32) body = ok (.Queue id selected bytes none) ∧
      id.val = 13 ∧ selected.id = sessionId ∧ InputProof.data bytes none = ⟨[0, 255], none⟩ ∧
      sample.queue_input bytes none = ok (r, sample) ∧
      convert r = some code ∧
      gate.after_input (selectedRow entries id) (7#u32) "now" code =
        ok (some (7#u32, .NotRunning, message), selectedRow entries id) ∧
      ∀ w : gate.Writer, Budget.Encoded w.error initial.bytes →
        gate.Writer.impl.error w 7#u32 .NotRunning message =
          ok (false, .Error, 7#u32, ⟨none, .NotRunning, Budget.details w initial.bytes message⟩) := by
  intro sample message initial
  have sent : witness sample (fun _ _ => false) := by
    intro l p run _ hp u
    cases hasPty <;> simp [sample, closed] at run <;> subst l <;> simp at hp
    subst p; rfl
  obtain ⟨id, who, bytes, r, after, code, next, first, number, selected, exactBytes, queued,
    _, _, conv, _, _, written, detail, _, stable⟩ :=
    deliveryAttempt (channel registry engine) (7#u32) body 13 sessionId (by
      simp [channel, Rendezvous.slot, Admission.handle, V2.Access.channelWrite])
      (fun _ => sample) (fun _ => entries) "now" (fun _ _ => false) sent
  have refused : (V2.Input.enqueue (path sample).1 (path sample).2 (InputProof.seen sample)
      ⟨[0, 255], none⟩ (fun _ _ => false)).1 = .error .notRunning := by
    cases active <;> cases hasPty <;> rfl
  have status : liveEndpoint (path sample).1 = active := by
    cases active <;> cases hasPty <;> rfl
  have actual : failure 7#u32 code = some (7#u32, .NotRunning, message) := by
    rw [detail]
    change diagnostic (liveEndpoint (path sample).1) 7#u32
      (V2.Input.enqueue (path sample).1 (path sample).2 (InputProof.seen sample)
        ⟨[0, 255], none⟩ (fun _ _ => false)).1 = _
    rw [refused, status]; rfl
  obtain ⟨same, unchanged⟩ := stable .notRunning refused
  rw [same] at queued
  rw [actual, unchanged] at written
  exact ⟨_, _, _, _, _, first, number, selected, exactBytes, queued, conv, written,
    fun w valid => (Budget.contexts w 7#u32 0#i64 .NotRunning message valid).2.2⟩

def viewport : entry.proto.message.Viewport := ⟨⟨42#u16, 13#u16, none, none⟩, none, none⟩

def json : Slice Std.U8 :=
  .from [123#u8, 34#u8, 99#u8, 111#u8, 108#u8, 115#u8, 34#u8, 58#u8, 52#u8, 50#u8, 44#u8, 34#u8, 114#u8, 111#u8, 119#u8, 115#u8, 34#u8, 58#u8, 49#u8, 51#u8, 125#u8] (by scalar_tac)

def packet : Slice Std.U8 :=
  .from ([18#u8, 0#u8, 7#u8, 0#u8, 0#u8, 0#u8, 21#u8, 0#u8, 0#u8, 0#u8] ++ json.val) (by
    simp [json]
    scalar_tac)

def locked (armed : Bool) : entry.size.Session :=
  ⟨⟨⟨80#u16, 24#u16, none, none⟩, none, none, false, false⟩, none,
    .Live ⟨if armed then some ⟨⟨⟨90#u16, 20#u16, some 10#u32, none⟩, none, none⟩, 3#u64, true⟩ else none, armed⟩,
    .from [⟨3#u64, if armed then some ⟨90#u16, 20#u16⟩ else none, false⟩, ⟨13#u64, none, false⟩]
      (by scalar_tac), .Latest, none⟩

theorem resized (registry : gate.Registry) (engine : String) (room : 21 ≤ registry.config.limits.max_frame.val)
    (control : 21 ≤ registry.config.limits.control_body.val)
    (decodeBytes : Slice Std.U8 → Decoded) (decoded : decodeBytes json = .Ok viewport)
    (armed : Bool) :
    let c := channel registry engine
    ∃ h g session id selected updated next p,
      _root_.proto.frame.parse_frame packet registry.config.limits.max_frame = ok (.Ok (h, json)) ∧
      Rendezvous.header g = headerView h ∧
      c.route g json = ok (.Ok (.Viewport (7#u32) json)) ∧
      view c c (7#u32) (decodeBytes json) true = ok (.Report session id viewport) ∧
      id.val = 13 ∧ session.id = sessionId ∧
      Submission.find (locked armed).attached.val id = ok selected ∧
      entry.size.submit (locked armed) selected id viewport false = ok (false, next, updated, !armed) ∧
      updated.map Sizing.viewer = some ⟨13, some ⟨42, 13⟩⟩ ∧
      next.body = .Live ⟨some p, true⟩ ∧
      Sizing.pending p = ⟨13, ⟨⟨42, 13⟩, (if armed then some 10 else none), none, none⟩, true⟩ := by
  intro c
  obtain ⟨h, g, parsed, _, converted, routed⟩ :=
    encoded c rfl true (7#u32) (21#u32) (by decide) packet json rfl rfl room (fun _ => control)
  obtain ⟨_, out, _, _, checked, applied⟩ :=
    delivery c c (7#u32) viewport (by decide) rfl 13 sessionId (by
      simp [c, channel, Rendezvous.slot, Admission.handle, V2.Access.channelWrite])
      (fun _ => sampled 2 (41#u64) (some 38#u64)) (fun _ => locked armed)
      (by simp [Submission.clean, locked])
  rw [decoded]
  change ∃ id session, out = .Report session id viewport ∧ id.val = 13 ∧ session.id = sessionId ∧
      Submission.applied (locked armed) id viewport at applied
  obtain ⟨id, session, eq, number, sid, selected, _, _, updated, next, schedule, found, _,
    submitted, changed, _, p, after, final⟩ := applied
  have exactId : id = 13#u64 := UScalar.eq_of_val_eq number
  subst id out
  have pending := congrArg (fun x => x.1.pending) final
  have scheduled := congrArg (fun x => x.2.1) final
  change (!armed) = schedule at scheduled
  subst schedule
  refine ⟨_, _, _, _, selected, updated, next, p, parsed, converted, routed, checked, number, sid, found,
    submitted, ?_, by rw [after], ?_⟩
  have selectedEq : selected = some ⟨13#u64, none, false⟩ := by
    simp [Submission.find, locked, List.findM?, entry.size.selected] at found
    change ok (some (entry.size.Attachment.mk 13#u64 none false)) = ok selected at found
    rw [ok.injEq] at found
    exact found.symm
  · rw [changed, selectedEq]
    rfl
  · cases armed <;> exact Option.some.inj pending.symm

end Receive.Example
