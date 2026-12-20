import Direct.Funs
import Conn
import V2.Send
import V2.SendKeys

open Aeneas Aeneas.Std Result
open direct direct.keyboard

namespace SendProof

abbrev mapKeys := direct.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (core.iter.traits.iterator.IteratorSliceIter String)
  direct.payload.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0StringResultKeyPressPairErrorCodeString

def context (a : Answers) : direct.payload.closure_1 := (a, ())

def lookup (a : Answers) (n : String) : Option KeyPress :=
  a.parseKey n

theorem parse (a : Answers) (n : String) (bound : n.toByteArray.size ≤ Std.U32.max) :
    direct.payload.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0StringResultKeyPressPairErrorCodeString.call_mut (context a) n =
    ok ((match lookup a n with
      | some k => .Ok k
      | none => .Err (.InvalidRequest, n)), context a) := by
  simp at bound
  cases k : a.parseKey n <;> simp [lookup, context, k, Answers.parse,
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str,
      bound, Rendezvous.bytesRoundtrip,
      direct.payload.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0StringResultKeyPressPairErrorCodeString.call_mut,
      core.option.Option.ok_or_else,
      direct.payload.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairErrorCodeString.call_once,
      direct.payload.closure.Insts.CoreOpsFunctionFnTupleStringPairErrorCodeString.call,
      alloc.string.String.Insts.CoreCloneClone.clone]

def missing (a : Answers) (names : List String) :=
  names.find? fun n => (lookup a n).isNone

theorem each (a : Answers) (s : Slice String) (bound : ∀ n ∈ s.val, n.toByteArray.size ≤ Std.U32.max) (i : Nat) (acc : List KeyPress) :
    checkedItems mapKeys ⟨⟨s, i⟩, context a⟩ acc =
      ok (match (s.val.drop i).mapM (lookup a) with
          | some xs => .Ok (acc.reverse ++ xs)
          | none => .Err (.InvalidRequest, (missing a (s.val.drop i)).getD "")) := by
  rw [checkedItems]
  simp only [mapKeys, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i h
    rw [List.drop_eq_getElem_cons h]
    simp [parse a s[i] (bound _ (List.getElem_mem h))]
    cases hk : lookup a s.val[i] with
    | none => simp [missing, hk]; rfl
    | some k =>
      simp [each a s bound (i + 1)]
      cases (s.val.drop (i + 1)).mapM (lookup a) <;> simp [missing, hk]
  · rename_i h
    simp [List.drop_eq_nil_of_le (Nat.le_of_not_gt h)]
termination_by s.val.length - i
decreasing_by
  have : i < s.val.length := by assumption
  omega

theorem collected (xs acc : List KeyPress) :
    alloc.vec.FromIteratorVec.iterToList
        (entry.alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT KeyPress)
        xs acc = ok (acc.reverse ++ xs) := by
  induction xs generalizing acc <;>
    rw [alloc.vec.FromIteratorVec.iterToList] <;>
    simp [alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next, *]

theorem parse_length (a : Answers) (ns : List String) (xs : List KeyPress) (h : ns.mapM (lookup a) = some xs) :
    xs.length = ns.length := by
  induction ns generalizing xs with
  | nil => simp at h; simp [← h]
  | cons n ns ih =>
    cases o : lookup a n <;> cases b : ns.mapM (lookup a) <;> simp [o, b] at h
    simp [← h, ih _ b]

theorem chooseKeys (a : Answers) (keys : alloc.vec.Vec String) (bound : ∀ n ∈ keys.val, n.toByteArray.size ≤ Std.U32.max) :
    ∃ parsed, direct.core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter
      (core.iter.traits.collect.FromIteratorVec KeyPress)
      (core.iter.traits.collect.IntoIterator.Blanket mapKeys)
      ⟨⟨keys.deref, 0⟩, context a⟩ = ok parsed ∧
      match parsed with
      | .Ok ks => keys.val.mapM (lookup a) = some ks.val
      | .Err e => e.1 = .InvalidRequest ∧ keys.val.mapM (lookup a) = none ∧
                  e.2 = (missing a keys.val).getD "" := by
  have eq : keys.deref.val = keys.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  simp only [direct.core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter]
  cases hx : keys.val.mapM (lookup a) with
  | none =>
    refine ⟨.Err (.InvalidRequest, (missing a keys.val).getD ""), ?_, ⟨rfl, rfl, rfl⟩⟩
    simp [each a _ (eq.symm ▸ bound), eq, hx]
  | some xs =>
    have h : xs.length ≤ Std.Usize.max := by rw [parse_length a _ _ hx]; exact keys.property
    refine ⟨.Ok (.from xs h), ?_, by simp⟩
    simp [each a _ (eq.symm ▸ bound), eq, hx, alloc.vec.FromIteratorVec.from_iter, collected, h]

theorem unknown (a : Answers) (keys : alloc.vec.Vec String) (badName : String)
    (bound : ∀ n ∈ keys.val, n.toByteArray.size ≤ Std.U32.max)
    (first : missing a keys.val = some badName) (session : String) (wait : Option direct.proto.message.SendWait) :
    direct.payload ⟨session, none, some keys, none, false, wait⟩ a =
      ok (.Err (.InvalidRequest, badName), ⟨session, none, none, none, false, wait⟩) := by
  have bad (ns : List String) (h : missing a ns = some badName) : ns.mapM (lookup a) = none := by
    induction ns with
    | nil => simp [missing] at h
    | cons n ns ih =>
      cases k : lookup a n <;> simp [missing, k] at h
      · simp [List.mapM_cons, k]
      · have tail := ih h
        simp [List.mapM_cons, tail]
  obtain ⟨r, eq, same⟩ := chooseKeys a keys bound
  unfold context at eq
  cases r with
  | Ok ks => simp [bad _ first] at same
  | Err e =>
    simp [first] at same
    simp [direct.payload, core.option.Option.take, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.map.default, core.iter.traits.iterator.Iterator.collect.default,
      eq, core.result.Result.map, ← same.1, ← same.2.2]

def bytes (xs : alloc.vec.Vec Std.U8) : List UInt8 :=
  xs.val.map (fun b => UInt8.ofNat b.val)

def predicts (r : core.result.Result direct.Payload (direct.proto.message.ErrorCode × String))
    (out : Option (V2.Send.Payload KeyPress)) : Prop :=
  match r with
  | .Ok (.Bytes v) => out = some (.bytes (bytes v))
  | .Ok (.Keys v) => out = some (.keys v.val)
  | .Err e => e.1 = .InvalidRequest ∧ out = none

abbrev Params := direct.proto.message.SendParams

def request (p : Params) : V2.Send.Request :=
  ⟨p.text, p.keys.map alloc.vec.Vec.val, p.data, p.paste⟩

def taken (p : Params) : Params :=
  ⟨p.session, none, none, none, p.paste, p.wait⟩

theorem fields (p : Params) (a : Answers) (keyName : String) :
    (request p).text = p.text ∧ (request p).keys = p.keys.map alloc.vec.Vec.val ∧
    (request p).data = p.data ∧ (request p).paste = p.paste ∧
    (taken p).session = p.session ∧ (taken p).wait = p.wait ∧ (taken p).paste = p.paste ∧
    (taken p).text = none ∧ (taken p).keys = none ∧ (taken p).data = none ∧
    lookup a keyName = a.parseKey keyName := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem input (p : direct.proto.message.SendParams) (a : Answers)
    (text : ∀ s, p.text = some s → s.toByteArray.size ≤ Std.U32.max)
    (keys : ∀ k, p.keys = some k → ∀ n ∈ k.val, n.toByteArray.size ≤ Std.U32.max)
    (data : ∀ d, p.data = some d → d.toByteArray.size ≤ Std.U32.max ∧
      (a.decodeData d).map bytes = V2.Base64.decode? d) :
    ∃ r, direct.payload p a = ok (r, taken p) ∧
    predicts r (V2.Send.select (lookup a) (request p)) := by
  unfold request taken
  rcases p with ⟨session, t, k, d, paste, w⟩
  cases t <;> cases k <;> cases d <;>
    simp [direct.payload, core.option.Option.take, V2.Send.select, predicts,
      core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from,
      direct.payload.closure.Insts.CoreOpsFunctionFnTupleStringPairErrorCodeString.call] at *
  · rename_i d
    rw [← data.2]
    cases h : a.decodeData d <;>
      simp [Answers.decode, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, alloc.string.String.as_str,
        data.1, h, Rendezvous.bytesRoundtrip, core.result.Result.map, core.result.Result.map_err,
        P.Insts.CoreOpsFunctionFnOnceTupleVecU8Payload.call_once, Payload.Bytes.constructor,
        direct.payload.closure_2.Insts.CoreOpsFunctionFnOnceTupleStringPairErrorCodeString.call_once,
        direct.payload.closure.Insts.CoreOpsFunctionFnTupleStringPairErrorCodeString.call,
        core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format,
        direct.core.hint.must_use, core.fmt.rt.Argument, core.fmt.Arguments]
  · rename_i k
    cases paste with
    | true => simp
    | false =>
      obtain ⟨r, eq, same⟩ := chooseKeys a k (by simpa using keys)
      unfold context at eq
      cases r <;> simp [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default,
        core.iter.traits.iterator.Iterator.collect.default, eq,
        core.result.Result.map, P.Insts.CoreOpsFunctionFnOnceTupleVecKeyPressPayload.call_once,
        Payload.Keys.constructor] at *
      · exact same
      · exact ⟨same.1, same.2.1⟩
  · rename_i s
    simp [direct.alloc.string.String.into_bytes, entry.alloc.string.String.into_bytes, text,
      bytes, alloc.vec.Vec.val, toStr, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse,
      List.map_map, Function.comp_def]
    change _ = List.map (fun x : UInt8 => UInt8.ofNat x.toNat) _
    simp

theorem shift (m : Mods) : Mods.shift m = ok (m.val % 2 != 0) := by
  simp [Mods.shift, ghostty_vt_sys.bindings.GHOSTTY_MODS_SHIFT, lift]
  apply Bool.eq_iff_iff.mpr
  simp

theorem textless (key : Std.I32) (m : Mods) :
    KeyPress.textless key m = ok
      { key, mods := m, text := "", unshifted := none, shift_consumed := false } := by
  simp [KeyPress.textless, alloc.string.String.new]

theorem character (key : Std.I32) (m : Mods) (text base : Char) :
    KeyPress.character key m text base = ok
      { key, mods := m, text := String.singleton text, unshifted := some base,
        shift_consumed := m.val % 2 != 0 && text != base } := by
  simp [KeyPress.character, direct.alloc.string.ToString.Blanket.to_string, shift]
  split <;> simp_all

def witness (n : String) : KeyPress := ⟨0#i32, 0#u16, n, none, false⟩
def echoes : Answers := ⟨fun n => some (witness n), fun _ => none⟩

theorem order (names : alloc.vec.Vec String) (bound : ∀ n ∈ names.val, n.toByteArray.size ≤ Std.U32.max) :
    ∃ keys, direct.payload ⟨"session", none, some names, none, false, none⟩ echoes =
      ok (.Ok (.Keys keys), ⟨"session", none, none, none, false, none⟩) ∧
      keys.val.map KeyPress.text = names.val := by
  have all (ns : List String) : ns.mapM (lookup echoes) = some (ns.map witness) := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [List.mapM_cons, ih]
      simp [lookup, echoes]
  obtain ⟨r, step, h⟩ := input ⟨"session", none, some names, none, false, none⟩ echoes
      (by simp) (by simpa using bound) (by simp)
  rcases r with (_ | _)|_ <;> simp [predicts, request, V2.Send.select, all] at h
  exact ⟨_, step, by simp [← h, List.map_map, Function.comp_def, witness]⟩

theorem modifier (s : String) (m : Mods)
    (bound : s.toByteArray.size ≤ Std.U32.max)
    (lower : s.toLower.toByteArray.size ≤ Std.U32.max) :
    ∃ out, KeyPress.modifier (toStr s bound) m = ok out ∧
      out.map UScalar.val = V2.Send.addModifier m.val s := by
  simp at lower
  simp [KeyPress.modifier, direct.alloc.str.Str.to_ascii_lowercase, gate.alloc.str.Str.to_ascii_lowercase,
    gate.text, Rendezvous.bytesRoundtrip, alloc.string.String.as_str, lower, Str.Insts.CoreCmpPartialEqStr.eq,
    RustString.toStr_inj, V2.Send.addModifier, V2.Send.modifierBit,
    ghostty_vt_sys.bindings.GHOSTTY_MODS_CTRL, ghostty_vt_sys.bindings.GHOSTTY_MODS_SHIFT,
    ghostty_vt_sys.bindings.GHOSTTY_MODS_ALT, ghostty_vt_sys.bindings.GHOSTTY_MODS_SUPER, lift]
  split_ifs <;> simp_all

end SendProof
