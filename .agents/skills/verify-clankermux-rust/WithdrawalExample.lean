import LastViewer
import CloseEvents
import Registration
import PagesExample

open Aeneas Aeneas.Std Result entry V2.Withdrawal

namespace Withdrawal.Example

def screen (s : stream.Stream) : pages.Live := ⟨none, ⟨80#u16, 24#u16, "", "/"⟩, s⟩

def session (s : stream.Stream) : pages.Session :=
  {Pages.Example.parked "a" with body := .Live (screen s)}

def registry : activation.Registry := ⟨⟨Pages.Example.standard.config.limits⟩⟩

theorem single :
    let p : proto.message.Open := ⟨"a", false, none, none, none⟩
    let peer : proto.message.ClientPeer := ⟨"x","2"⟩
    ∃ s t u d v,
      stream.Stream.new 16#usize 8#usize = ok s ∧
      opening.register (session s) 1#u64 p peer "now" 29#u64 false = ok ((1#u64, 29#u64, false), u) ∧
      activation.begin registry 1#u64 77#u32 none = ok (t, none) ∧
      u.attached.val.map pages.Attachment.id = [t.id] ∧ t.channel = 77#u32 ∧
      t.withdraw (project u false) = ok ((true, .Release), d) ∧ d.trace.target = none ∧
      activation.fields u t.id = ok v ∧ (Pages.full v).attachments = [] ∧
      activation.last (observe v) = ok true ∧ later ⟨v.id, 48⟩ ∧
      ∀ head mailbox pending events, recorded v t.id head mailbox pending events := by
  intro p peer
  obtain ⟨s, init⟩ := constructSuccess 16#usize 8#usize
  obtain ⟨u, row, _, inserted, _, rows, id, _, _⟩ := OpenProof.inserted (session s) p peer
    (.start RegistryIds.initialized) "now" 29#u64 (by change 0 < Std.Usize.max; scalar_tac)
    (by change 1 ≤ Std.U32.max; scalar_tac) (by change 1 ≤ Std.U32.max; scalar_tac)
  have history := Reachable.start init
  have before : Pages.Valid (session s) := by
    constructor
    · change 0 ≤ Std.U32.max; exact Nat.zero_le _
    · change 1 ≤ Std.U32.max; scalar_tac
    · intro l hl
      change pages.Body.Live (screen s) = .Live l at hl
      cases hl
      change s.ring.items.length ≤ _
      simp [(historyBytes history).2.2]
    · rw [show (session s).body = .Live (screen s) from rfl, Pages.history (l := screen s) history]
      exact Nat.zero_le _
  obtain ⟨body, active, _, valid⟩ := OpenProof.registered before inserted
  obtain ⟨limit, beginTask, _⟩ := ActivationProof.initial registry 1#u64 77#u32 none
  let t : activation.Task := ⟨1#u64,77#u32,false,false,limit,⟨0#u64,0#u64⟩,none,none,false,.new _⟩
  have ask : requestPark (Pages.full u) t.id.val = true := by
    simp [requestPark, retain, Pages.full, rows, session, Pages.Example.parked, V2.Activation.parkCandidate,
      t, id, body, active, V2.Status.ofObservation]
  obtain ⟨d, v, call, target, fields, full, _, last, closed⟩ := settled u t valid (noResize ask)
  obtain ⟨_, v', _, fields', _, _, _, force⟩ := handoff u t 48 false
  cases ok_injective (fields.symm.trans fields')
  rw [ask] at last
  refine ⟨s, t, u, d, v, init, inserted, beginTask, ?_, rfl, call, target, fields, ?_, last,
    (force ask).2.1, closed⟩
  · simp [rows, session, Pages.Example.parked, id, t]
  · rw [full]
    simp [Pages.full, retain, rows, session, Pages.Example.parked, id, t]

def pair (s : stream.Stream) : pages.Session :=
  {session s with
    size_policy := .Smallest
    attached := .from
      [⟨23#u64, ⟨"p-23","2"⟩, false, some ⟨80#u16,24#u16⟩, "", none⟩,
       ⟨77#u64, ⟨"p-77","2"⟩, false, some ⟨99#u16,42#u16⟩, "", none⟩] (by simp; scalar_tac)}

def engine (s : stream.Stream) : resize.Live :=
  ⟨⟨⟨80#u16,24#u16,none,none⟩, 80#u16,24#u16,false,none⟩,s,none⟩

theorem smallerLeaves :
    ∃ s t d u result next,
      stream.Stream.new 16#usize 8#usize = ok s ∧
      activation.begin registry 23#u64 77#u32 none = ok (t, none) ∧
      (sizing (Pages.full (pair s))).owned ∧
      t.withdraw (project (pair s) true) = ok ((true, .Release), d) ∧
      activation.fields (pair s) t.id = ok u ∧
      (Pages.full u).attachments.map V2.AttachmentInfo.channel = [77] ∧
      activation.last (observe u) = ok false ∧
      (resize.Session.mk (.Live (engine s)) () 17#u64).resize_to 99#u16 42#u16 none none = ok (true, result) ∧
      result.revision.val = 18 ∧ result.body = .Live next ∧
      Reachable 16#usize 8#usize [] [⟨1, 0, .Resized 99#u16 42#u16⟩] next.stream ∧
      ∃ after : pages.Session,
        Pages.Valid after ∧ observed u after next.stream ⟨99,42⟩ ∧
        (Pages.full after).cursor = ⟨0,1⟩ ∧
        (Pages.full after).cols = 99 ∧ (Pages.full after).rows = 42 ∧
        ∀ head mailbox pending events, recorded after t.id head mailbox pending events := by
  obtain ⟨s, init⟩ := constructSuccess 16#usize 8#usize
  obtain ⟨limit, beginTask, _⟩ := ActivationProof.initial registry 23#u64 77#u32 none
  let t : activation.Task := ⟨23#u64,77#u32,false,false,limit,⟨0#u64,0#u64⟩,none,none,false,.new _⟩
  let machine : resize.Session := ⟨.Live (engine s), (), 17#u64⟩
  obtain ⟨d, u, req, result, next, call, fields, full, _, target, last, step, rev, live, marked, continuation⟩ :=
    resized (pair s) t (goal := ⟨99,42⟩) rfl (screen := screen s) rfl
      (engine := machine) (l := engine s) rfl rfl rfl (.start init)
      (by simp [UScalar.inBounds]) (by scalar_tac) (by change UScalar.inBounds .Usize 1; scalar_tac)
      (by change UScalar.inBounds .U64 (17+1); scalar_tac)
  obtain ⟨cols, rows⟩ := V2.Size.Dimensions.mk.inj target
  have width : req.cols = 99#u16 := UScalar.eq_of_val_eq cols
  have height : req.rows = 42#u16 := UScalar.eq_of_val_eq rows
  rw [width, height] at step marked
  refine ⟨s, t, d, u, result, next, init, beginTask, ?_, call, fields, ?_, last,
    step, rev, live, marked, ?_⟩
  · intro id h; contradiction
  · rw [full]; rfl
  let l : pages.Live := ⟨none,⟨99#u16, 42#u16, "", "/"⟩, next.stream⟩
  let after := {u with body := pages.Body.Live l}
  have fit : Pages.Valid after := by
    refine ⟨by change 0 ≤ Std.U32.max; exact Nat.zero_le _, by change 1 ≤ Std.U32.max; scalar_tac, ?_, ?_⟩
    · intro live eq
      cases pages.Body.Live.inj eq
      change next.stream.ring.items.length ≤ _
      simp [(historyBytes marked).2.2]
    · change (Pages.coords (.Live l)).offset ≤ _
      rw [Pages.history (l := l) marked]
      exact Nat.zero_le _
  have agrees : observed u after next.stream ⟨99,42⟩ :=
    ⟨rfl,rfl,rfl,rfl,rfl,l,rfl,rfl,rfl⟩
  exact ⟨after, fit, agrees, Pages.history (l := l) marked, rfl, rfl, (continuation after fit agrees).2.2⟩

end Withdrawal.Example
