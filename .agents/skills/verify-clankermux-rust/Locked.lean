import DirectOrder
import InputProof

open Aeneas Aeneas.Std Result direct direct.keyboard
open InputProof (octets)

namespace SendProof

def environment (t : Locked) : V2.Send.Encoder KeyPress :=
  ⟨t.mode 2004#u16, fun xs b => (t.paste xs b).map octets, t.init,
   fun i k => (t.stroke i k).map octets⟩

def fits (t : Locked) (prior i : Nat) : List KeyPress → Prop
  | [] => True
  | k :: ks =>
    match t.stroke i k with
    | none => True
    | some piece =>
      let n := prior + piece.val.length
      n ≤ Std.Usize.max ∧ fits t n (i + 1) ks

abbrev Outcome := core.result.Result Encoded (direct.proto.message.ErrorCode × String)

def result : Outcome → Option (List UInt8) → Prop
  | .Ok v, out => out = some (octets v)
  | .Err e, out => e.1 = .Internal ∧ out = none

theorem batch (t : Locked) (s : Slice KeyPress) (i : Nat) (prev : Encoded)
    (bound : fits t prev.val.length i (s.val.drop i)) :
    ∃ r, prepare_loop ⟨s, i⟩ t i prev = ok r ∧
      result r ((V2.Send.batch (environment t) i (s.val.drop i)).map (octets prev ++ ·)) := by
  rw [prepare_loop]
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i h
    rw [List.drop_eq_getElem_cons h] at bound ⊢
    rw [fits] at bound
    rw [V2.Send.batch]
    have elem : s[i] = s.val[i] := rfl
    cases slot : t.stroke i s.val[i] with
    | none =>
      simp [KeyEncoder.encode, elem, slot, core.result.Result.map_err,
        prepare.closure_2.Insts.CoreOpsFunctionFnOnceTupleStringPairErrorCodeString.call_once,
        internal, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        environment, result]
    | some piece =>
      simp only [slot] at bound
      let combined : Encoded := ⟨.from (prev.val ++ piece.val) (by simpa using bound.1)⟩
      have len : combined.val.length = prev.val.length + piece.val.length := by
        simp [combined, alloc.vec.Vec.val]
      have room : fits t combined.val.length (i + 1) (s.val.drop (i + 1)) := by
        rw [len]
        exact bound.2
      obtain ⟨r, run, res⟩ := batch t s (i + 1) combined room
      refine ⟨r, ?_, ?_⟩
      · simp [KeyEncoder.encode, elem, slot, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
          direct.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend,
          lifecycle.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend, bound.1]
        exact run
      · have first : (environment t).key i s.val[i] = some (octets piece) := by
          simp [environment, slot]
        rw [first]
        cases remaining : V2.Send.batch (environment t) (i + 1) (s.val.drop (i + 1)) <;>
          simp [remaining, octets, combined, alloc.vec.Vec.val] at res ⊢ <;> exact res
  · rename_i h
    simp [List.drop_eq_nil_of_le (Nat.le_of_not_gt h), result, V2.Send.batch]
termination_by s.val.length - i
decreasing_by
  have : i < s.val.length := by assumption
  omega

def requested : direct.Payload → V2.Send.Payload KeyPress
  | .Bytes v => .bytes (octets v)
  | .Keys ks => .keys ks.val

def room (t : Locked) : direct.Payload → Prop
  | .Bytes _ => True
  | .Keys ks => t.init = true → fits t 0 0 ks.val

theorem encode (p : direct.proto.message.SendParams) (live : Live) (raw : direct.Payload)
    (bound : room live.term raw) :
    ∃ r, direct.prepare p live raw = ok r ∧
      result r (V2.Send.encode (environment live.term) p.paste (requested raw)) := by
  unfold direct.prepare
  cases raw with
  | Bytes v =>
    cases paste : p.paste
    · exact ⟨_, rfl, by simp [result, requested, V2.Send.encode]⟩
    · cases mode : live.term.mode 2004#u16 <;>
        cases code : live.term.paste (octets v) (Option.getD (live.term.mode 2004#u16) false) <;>
        simp [mode] at code <;>
        simp [requested, V2.Send.encode, environment, mode, EngineKeyPress.mode, encode_paste,
          core.result.Result.unwrap_or, core.result.Result.map_err,
          prepare.closure.Insts.CoreOpsFunctionFnOnceTupleStringPairErrorCodeString.call_once,
          internal, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, result,
          alloc.vec.Vec.deref, lift, octets] at code ⊢ <;>
        simp [code]
  | Keys ks =>
    cases h : live.term.init with
    | false =>
      simp [requested, V2.Send.encode, environment, h, KeyEncoder.new, core.result.Result.map_err,
        prepare.closure_1.Insts.CoreOpsFunctionFnOnceTupleStringPairErrorCodeString.call_once,
        internal, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, result]
    | true =>
      have dv : alloc.vec.Vec.deref ks = ks.slice := by
        apply Slice.ext
        simp [alloc.vec.Vec.deref]
        rfl
      obtain ⟨r, run, res⟩ := batch live.term ks.slice 0 (alloc.vec.Vec.new Std.U8)
        (by simpa [alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.val] using bound h)
      refine ⟨r, ?_, ?_⟩
      · simp [KeyEncoder.new, h, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
          SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, dv, run]
      · simpa [requested, V2.Send.encode, h, environment, octets, alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.val] using res

theorem bytesExact (v : Encoded) : bytes v = octets v := by
  apply List.map_congr_left
  intro x _
  apply UInt8.toBitVec_inj.mp
  change BitVec.ofNat 8 x.bv.toNat = x.bv
  rw [BitVec.ofNat_toNat]; rfl

theorem ready (p : direct.proto.message.SendParams) (a : Answers)
    (text : ∀ s, p.text = some s → s.toByteArray.size ≤ Std.U32.max)
    (keys : ∀ k, p.keys = some k → ∀ n ∈ k.val, n.toByteArray.size ≤ Std.U32.max)
    (data : ∀ d, p.data = some d → d.toByteArray.size ≤ Std.U32.max ∧
      (a.decodeData d).map bytes = V2.Base64.decode? d)
    (live : Live) (model : V2.Send.Payload KeyPress) (out : List UInt8)
    (selected : V2.Send.select (lookup a) (request p) = some model)
    (encoded : V2.Send.encode (environment live.term) p.paste model = some out)
    (capacity : ∀ ks, model = .keys ks → fits live.term 0 0 ks) :
    let after : direct.proto.message.SendParams := taken p
    ∃ raw v, direct.payload p a = ok (.Ok raw, after) ∧ requested raw = model ∧
      direct.prepare after live raw = ok (.Ok v) ∧ octets v = out := by
  intro after
  obtain ⟨choice, read, matched⟩ := input p a text keys data
  rw [selected] at matched
  cases choice with
  | Err e => simp [predicts] at matched
  | Ok raw =>
    have same : model = requested raw := by
      cases raw <;> simpa [predicts, requested, bytesExact] using matched
    have bound : room live.term raw := by
      cases raw with
      | Bytes _ => trivial
      | Keys ks => exact fun _ => capacity ks.val same
    obtain ⟨r, run, code⟩ := encode after live raw bound
    rw [same] at encoded
    change V2.Send.encode (environment live.term) after.paste (requested raw) = _ at encoded
    rw [encoded] at code
    cases r with
    | Err e => simp [result] at code
    | Ok v => exact ⟨raw, v, read, same.symm, run, (Option.some.inj code).symm⟩

theorem encoderFields (t : Locked) (xs : List UInt8) (b : Bool) (i : Nat) (k : KeyPress) :
    (environment t).mode2004 = t.mode 2004#u16 ∧
    (environment t).paste xs b = (t.paste xs b).map bytes ∧
    (environment t).new = t.init ∧
    (environment t).key i k = (t.stroke i k).map bytes := by
  simp [environment, funext bytesExact]

theorem requestedFields (v : Encoded) (ks : alloc.vec.Vec KeyPress) :
    requested (.Bytes v) = .bytes (bytes v) ∧ requested (.Keys ks) = .keys ks.val := by
  simp [requested, bytesExact]

theorem resultFields (v : Encoded) (code : direct.proto.message.ErrorCode) (msg : String)
    (out : Option (List UInt8)) :
    (result (.Ok v) out ↔ out = some (bytes v)) ∧
    (result (.Err (code, msg)) out ↔ code = .Internal ∧ out = none) := by
  simp [result, bytesExact]

end SendProof
