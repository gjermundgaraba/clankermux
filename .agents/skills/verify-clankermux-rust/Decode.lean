import Decoder
import Output
import V2.Decoder

open Aeneas Aeneas.Std Result proto.frame
open V2.Decoder

namespace Decode

def Related (d : FrameDecoder) (xs : V2.WireBytes) : Prop :=
  ∃ us, Buffered d us ∧ us.map U8.bv = xs

theorem initial : ∃ d, FrameDecoder.Insts.CoreDefaultDefault.default = ok d ∧
    d.pos.val = 0 ∧ Related d [] := by
  simp [FrameDecoder.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    Related, Buffered, unread, alloc.vec.Vec.new, core.default.DefaultUsize.default]
  rfl

def observe : core.result.Result (Option (Header × alloc.vec.Vec Std.U8)) FrameError → Observation
  | .Err e => .failed (errorView e)
  | .Ok none => .pending
  | .Ok (some (h, body)) => .frame (headerView h) (body.val.map U8.bv)

def nextPos (p : Nat) : Observation → Nat
  | .pending => 0
  | .failed _ => p
  | .frame _ body => p + 10 + body.length

def FitsPoll (p : Nat) (xs : V2.WireBytes) (m : Nat) : Prop :=
  UScalar.inBounds .Usize (p + 10) ∧
  match V2.parseHeader xs m with
  | .ok h => UScalar.inBounds .Usize (p + 10 + h.length.toNat)
  | .error _ => True

theorem pollStep {d xs} (b : Related d xs) (m : Std.U64)
    (fits : FitsPoll d.pos.val xs m.val) :
    ∃ r e, d.next_frame m = ok (r, e) ∧
      observe r = poll xs m.val ∧
      e.pos.val = nextPos d.pos.val (observe r) ∧ Related e (remaining xs (observe r)) := by
  obtain ⟨us, buf, rfl⟩ := b
  by_cases short : us.length < 10
  · obtain ⟨e, step, zero, rest⟩ := needHeader buf m fits.1 short
    exact ⟨_, e, step, (V2.Decoder.short _ _ (by simpa [V2.headerLen])).symm, zero, us,
      by simp [Buffered, unread, zero, rest], rfl⟩
  let a := Std.Array.from (n := 10#usize) (us.take 10)
    (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_not_lt short)])
  let tail := us.drop 10
  have split : us = a.val ++ tail := by simp [a, tail]
  rw [split] at buf fits ⊢
  have meaning := headerMeaning a (tail.map U8.bv) m
  rw [List.map_append] at fits ⊢
  rw [poll, ← meaning]
  cases h : expectedHeader a m with
  | Err err =>
    refine ⟨_, _, headerError a tail buf m h, ?_, rfl, _, buf, List.map_append⟩
    cases err <;> try rfl
    simp only [expectedHeader] at h
    split at h
    · cases h
    · split at h <;> cases h
  | Ok header =>
    have room := fits.2
    rw [← meaning, h] at room
    have step := nextBody a tail buf m h room
    have alen : (a.val.map U8.bv).length = 10 := by simp
    have drop := List.drop_left (l₁ := a.val.map U8.bv) (l₂ := tail.map U8.bv)
    rw [alen] at drop
    have eq : (headerView header).length.toNat = header.length.val := rfl
    simp only [view, V2.headerLen, drop, List.length_map, eq]
    split at step
    · rename_i partialBody
      obtain ⟨e, call, zero, rest⟩ := step
      refine ⟨_, _, call, ?_, zero, _, ?_, List.map_append⟩
      · rw [ite_eq_left partialBody]
        rfl
      · simp [Buffered, unread, zero, rest]
    · rename_i complete
      obtain ⟨v, e, call, body, _, pos, left⟩ := step
      refine ⟨_, _, call, ?_, ?_, _, left, ?_⟩
      · rw [ite_eq_right complete]
        simp [observe, body]
      · simp [nextPos, observe, body, pos]
      · simp [remaining, V2.headerLen, observe, body, ← List.drop_drop, drop, Nat.le_of_not_lt complete]

inductive Call where
  | push (bytes : Slice Std.U8)
  | poll (limit : Std.U64)

def project : Call → Action
  | .push bytes => .push (bytes.val.map U8.bv)
  | .poll m => .poll m.val

def Fits (p : Nat) (xs : V2.WireBytes) : List Action → Prop
  | [] => True
  | .push bytes :: more =>
    UScalar.inBounds .Usize (p + xs.length + bytes.length) ∧ Fits p (xs ++ bytes) more
  | .poll m :: more =>
    FitsPoll p xs m ∧
    match poll xs m with
    | .failed _ => True
    | o => Fits (nextPos p o) (remaining xs o) more

def calls (d : FrameDecoder) : List Call → Result (List Observation × FrameDecoder)
  | [] => ok ([], d)
  | .push bytes :: more => do
    let e ← d.push bytes
    calls e more
  | .poll m :: more => do
    let result ← d.next_frame m
    match observe result.1 with
    | .failed err => ok ([.failed err], result.2)
    | o =>
      let rest ← calls result.2 more
      ok (o :: rest.1, rest.2)

theorem trace (steps : List Call) {d xs} (b : Related d xs)
    (fits : Fits d.pos.val xs (steps.map project)) :
    ∃ events e, calls d steps = ok (events, e) ∧
      events = (run xs (steps.map project)).1 ∧ Related e (run xs (steps.map project)).2 := by
  induction steps generalizing d xs with
  | nil => exact ⟨[], d, rfl, rfl, b⟩
  | cons s more ih =>
    cases s with
    | push bytes =>
      obtain ⟨us, buf, rfl⟩ := b
      simp only [List.map_cons, project, Fits, List.length_map] at fits
      have len : d.pos.val + us.length = d.buf.val.length := by
        rw [← buf.2, unread, List.length_drop]
        exact Nat.add_sub_of_le buf.1
      obtain ⟨e, pushed, pos, _, ready⟩ := pushBytes buf bytes (by rw [← len]; exact fits.1)
      rw [calls, pushed, bind_ok]
      exact ih ⟨_, ready, List.map_append⟩ (by rw [pos]; exact fits.2)
    | poll m =>
      simp only [List.map_cons, project, Fits] at fits
      obtain ⟨r, e, call, obs, pos, rel⟩ := pollStep b m fits.1
      have rest := fits.2
      rw [← obs] at rest
      simp only [List.map_cons, project, run, ← obs, calls, call, bind_ok]
      generalize observe r = o at *
      cases o with
      | failed err => exact ⟨_, e, rfl, rfl, rel⟩
      | pending | frame =>
        obtain ⟨events, f, ran, same, final⟩ := ih rel (by rw [pos]; exact rest)
        simp only [ran, bind_ok]
        exact ⟨_, f, rfl, congrArg (_ :: ·) same, final⟩

theorem fromDefault (steps : List Call) (fits : Fits 0 [] (steps.map project)) :
    ∃ events e, (do
      let d ← FrameDecoder.Insts.CoreDefaultDefault.default
      calls d steps) = ok (events, e) ∧ events = (run [] (steps.map project)).1 ∧
        Related e (run [] (steps.map project)).2 := by
  obtain ⟨d, init, zero, b⟩ := initial
  rw [init, bind_ok]
  exact trace steps b (by rw [zero]; exact fits)

theorem splitOutput :
    let body := Slice.from [255#u8] (by scalar_tac)
    let chunk := Slice.from [0x94#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 9#u8, 0#u8, 0#u8, 0#u8,
      1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8] (by scalar_tac)
    let bad := [0x98#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]
    let more := Slice.from (255#u8 :: bad) (by simp [bad]; scalar_tac)
    let steps := [Call.push chunk, .poll (9#u64), .push more, .poll (9#u64),
      .poll (9#u64), .push body]
    ∃ v e, encode_output (0x0807060504030201#u64) body = ok v ∧
      parse_output v.slice = ok (some (0x0807060504030201#u64, body)) ∧
      (do
        let d ← FrameDecoder.Insts.CoreDefaultDefault.default
        calls d steps) = ok ([.pending, .frame ⟨.output, 1, 9⟩ (v.val.map U8.bv),
          .failed (.unknownType 0x98)], e) ∧ Related e (bad.map U8.bv) := by
  intro body chunk bad more steps
  have fit : 8 + body.length ≤ Std.Usize.max := by simp [body]; scalar_tac
  obtain ⟨v, wrote, bytes, parsed⟩ := outputRoundTrip (0x0807060504030201#u64) body fit
  have h : Fits 0 [] (steps.map project) := by
    have small (n : Nat) (bound : n ≤ 29 := by decide) : UScalar.inBounds .Usize n := by scalar_tac
    exact ⟨small 18, ⟨small 10, small 19⟩, small 29, ⟨small 10, small 19⟩, ⟨small 29, trivial⟩, trivial⟩
  obtain ⟨events, e, go, same, final⟩ := fromDefault steps h
  refine ⟨v, e, wrote, parsed, ?_, final⟩
  rw [go, same, bytes]
  rfl

end Decode
