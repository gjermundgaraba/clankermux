import Locked
import ChannelSend
import V2.Paste

open Aeneas Aeneas.Std Result direct direct.keyboard
open InputProof (octets)

namespace SendProof

theorem offered (p : direct.proto.message.SendParams) (a : Answers)
    (text : ∀ s, p.text = some s → s.toByteArray.size ≤ Std.U32.max)
    (keys : ∀ k, p.keys = some k → ∀ n ∈ k.val, n.toByteArray.size ≤ Std.U32.max)
    (data : ∀ d, p.data = some d → d.toByteArray.size ≤ Std.U32.max ∧
      (a.decodeData d).map bytes = V2.Base64.decode? d)
    (live : Live) (model : V2.Send.Payload KeyPress) (out : List UInt8)
    (selected : V2.Send.select (lookup a) (request p) = some model)
    (encoded : V2.Send.encode (environment live.term) p.paste model = some out)
    (capacity : ∀ ks, model = .keys ks → fits live.term 0 0 ks)
    (s : _root_.input.Session) (state : _root_.input.Live) (running : s.body = .Live state)
    (active : s.exited_at = none) (key : Nat) (accept : V2.Input.UnitData → Nat → Bool)
    (sent : ∀ pty, state.pty = some pty → InputProof.observed pty.input.tx accept) :
    let after : direct.proto.message.SendParams := taken p
    ∃ raw v unit r later, direct.payload p a = ok (.Ok raw, after) ∧ requested raw = model ∧
      direct.prepare after live raw = ok (.Ok v) ∧ octets v = out ∧
      gate.handoff v (key, key) = ok (unit, key) ∧ unit = (v, some key) ∧
      s.queue_input unit.1 unit.2 = ok (r, later) ∧
      (InputProof.result true r, InputProof.seen later) =
        (V2.Input.enqueue (InputProof.endpoint state) state.stream.offset.val
          (InputProof.seen s) ⟨out, some key⟩ accept).map some id ∧
      (∀ e, InputProof.result true r = some (.error e) → later = s) := by
  intro after
  obtain ⟨raw, v, read, chosen, run, same⟩ := ready p a text keys data live model out selected encoded capacity
  obtain ⟨r, later, route, equal, stable⟩ := InputProof.queue s state running active v (some key) accept sent
  exact ⟨raw, v, _, r, later, read, chosen, run, same, Offer.endpoints v key key, rfl, route,
    by rw [← same]; exact equal, stable⟩

theorem pasted (live : Live) (p : Params) (paste : p.paste = true) (v : Encoded)
    (ffi : let mode := (live.term.mode 2004#u16).getD false
           (live.term.paste (bytes v) mode).map bytes = some (V2.Send.pasted (bytes v) mode)) :
    ∃ out, direct.prepare p live (.Bytes v) = ok (.Ok out) ∧
      bytes out = V2.Send.pasted (bytes v) ((live.term.mode 2004#u16).getD false) := by
  obtain ⟨r, run, same⟩ := encode p live (.Bytes v) trivial
  have expected := (V2.Send.bytesMode (environment live.term) (bytes v)
    (by simpa [environment, funext bytesExact] using ffi)).2
  rw [paste, requested, ← bytesExact, expected] at same
  cases r with
  | Err e => simp [result] at same
  | Ok out => exact ⟨out, run, (bytesExact out).trans (Option.some.inj same).symm⟩

def twice : Params :=
  ⟨"session", none, some (.from ["a", "a"] (by scalar_tac)), none, false, some 3⟩

def letter : KeyPress := ⟨A, 0#u16, "a", some 'a', false⟩

def letterAnswer : Answers := ⟨fun n => if n == "a" then some letter else none, fun _ => none⟩

def keyLive (second : Bool) : Live :=
  ⟨⟨fun _ => none, fun _ _ => none, true, fun i k =>
    if k.key.val == A.val && k.text == "a" && (i == 0 || second) then
      some (.from [97#u8] (by scalar_tac)) else none⟩⟩

def queueLive : _root_.input.Live :=
  ⟨⟨41#u64⟩, some ⟨⟨fun _ => true, some 2⟩⟩⟩

def session : _root_.input.Session := ⟨.Live queueLive, none, some 38#u64, false⟩

theorem twoPresses :
    KeyPress.character A 0#u16 'a' 'a' = ok letter ∧
    ∃ raw v r later message,
      direct.payload twice letterAnswer = ok (.Ok raw, taken twice) ∧
      direct.prepare (taken twice) (keyLive true) raw = ok (.Ok v) ∧
      octets v = [97, 97] ∧ gate.handoff v (13, 13) = ok ((v, some 13), 13) ∧
      session.queue_input v (some 13) = ok (r, later) ∧
      InputProof.result true r = some (.ok ()) ∧ InputProof.seen later = ⟨some 41, true⟩ ∧
      direct.prepare (taken twice) (keyLive false) raw = ok (.Err (.Internal, message)) := by
  refine ⟨?_, ?_⟩
  · simpa [letter] using character A 0#u16 'a' 'a'
  obtain ⟨raw, v, unit, r, later, read, chosen, run, same, handoff, pair, route, equal, _⟩ :=
    offered twice letterAnswer (by simp [twice])
      (by simp [twice, alloc.vec.Vec.val, alloc.vec.Vec.from, Std.U32.max_eq]; decide +kernel)
      (by simp [twice]) (keyLive true) (.keys [letter, letter]) [97, 97]
      (by rfl)
      (by simp [V2.Send.encode, V2.Send.batch, environment, keyLive, letter]; rfl)
      (by intro ks h; cases h; simp [fits, keyLive, letter, alloc.vec.Vec.val, alloc.vec.Vec.from]; scalar_tac)
      session queueLive rfl rfl 13 (fun _ _ => true) (by
        intro pty present
        cases present
        exact fun _ => rfl)
  subst unit
  rcases raw with raw | ks
  · cases chosen
  · have pair : ks.val = [letter, letter] := by simpa [requested] using chosen
    obtain ⟨err, failed, internal⟩ := encode (taken twice) (keyLive false) (.Keys ks)
      (by rw [room, pair]; simp [fits, keyLive, letter, alloc.vec.Vec.val, alloc.vec.Vec.from]; scalar_tac)
    have stop : V2.Send.encode (environment (keyLive false).term) (taken twice).paste
        (requested (.Keys ks)) = none := by
      rw [requested, pair]
      simp [V2.Send.encode, V2.Send.batch, environment, keyLive, letter]
    rw [stop] at internal
    rcases err with _ | ⟨e, msg⟩
    · simp [result] at internal
    · have code : e = .Internal := internal.1
      subst e
      exact ⟨_, _, _, _, msg, read, run, same, handoff, route, congrArg Prod.fst equal,
        congrArg Prod.snd equal, failed⟩

end SendProof
