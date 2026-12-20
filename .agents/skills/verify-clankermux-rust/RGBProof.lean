import Rgb.Funs
import ProfileTurn
open Aeneas Aeneas.Std Result rgb
namespace RGBProof

def raw (x : Rgb) : UInt8 × UInt8 × UInt8 := (toByte x.r,toByte x.g,toByte x.b)

def byte (n : UInt8) : Std.U8 := ⟨n.toBitVec⟩

theorem fields (c : Rgb) (x : Std.U8) :
    (raw c).1.toBitVec = c.r.bv ∧ (raw c).2.1.toBitVec = c.g.bv ∧
    (raw c).2.2.toBitVec = c.b.bv ∧ (toByte x).toBitVec = x.bv := by
  exact ⟨rfl,rfl,rfl,rfl⟩

abbrev channel := parse_rgb.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU8.call

private theorem single (s : Str) (a b : Std.U8) (pos : Std.Usize)
    (fits : pos.val + 2 ≤ s.val.length) (yes : ascii s.val = true)
    (part : (s.val.take (pos.val + 2)).drop pos.val = [a,b]) :
    channel s pos = ok ((V2.Hex.byte true (toByte a) (toByte b)).map byte) := by
  have bound : s.val.length ≤ Std.Usize.max := by
    rw [show s.val.length = s.leng from Data.ListN.ListN_length s.list]
    exact s.bound
  obtain ⟨i,add,hlen⟩ := specResult (UScalar.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
  have eq : i.val = pos.val + 2 := by simpa using hlen
  simp [channel,parse_rgb.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU8.call,add,
    slice,yes,eq,fits,part,core.num.U8.from_str_radix]
  simp [Str,Slice.val,Slice.from,Data.ListN.ListN.from_to_inverse]
  cases V2.Hex.byte true (toByte a) (toByte b) <;> simp [core.result.Result.ok,byte]


def convert (v : Rgb) : query.Rgb := ⟨v.r,v.g,v.b⟩

private theorem checked (s : Str) :
    ∃ value, strip s '#' = ok value ∧
      match value with
      | none => (s.val.map toByte).head? ≠ some 35
      | some rest => s.val.map toByte = 35 :: rest.val.map toByte := by
  unfold strip
  simp only [ne_eq,not_true_eq_false,↓reduceIte]
  split
  · next h => simp [h]
  · next x xs h =>
    split
    · next hx =>
      refine ⟨_,rfl,?_⟩
      simp [Slice.val,Slice.from,Data.ListN.ListN.from_to_inverse] at h ⊢
      simp_all
    · next hx => simpa [h] using hx

private theorem valid (s rest : Str) (hash : strip s '#' = ok (some rest))
    (head : s.val.map toByte = 35 :: rest.val.map toByte)
    (a b c d e f : Std.U8) (bytes : rest.val = [a,b,c,d,e,f]) (yes : ascii rest.val = true) :
    ∃ y, parse_rgb s = ok y ∧ y.map raw = V2.Hex.parse true (s.val.map toByte) := by
  have first := single rest a b 0#usize (by simp [bytes]) yes (by simp [bytes])
  have second := single rest c d 2#usize (by simp [bytes]) yes (by simp [bytes])
  have last := single rest e f 4#usize (by simp [bytes]) yes (by simp [bytes])
  have len : rest.val.length = 6 := by simp [bytes]
  simp [parse_rgb,hash,rgb.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.str.Str.len,len,rgb.core.str.Str.is_ascii,yes,first,second,last]

  have same : (rest.val.map toByte).all (· < 128) = true := by simpa [List.all_map,ascii] using yes
  rw [head,bytes]
  rw [bytes] at same
  simp only [List.map_cons,List.map_nil] at same ⊢
  rw [V2.Hex.parse]
  simp only [same]
  cases V2.Hex.byte true (toByte a) (toByte b) <;>
    cases V2.Hex.byte true (toByte c) (toByte d) <;>
    cases V2.Hex.byte true (toByte e) (toByte f) <;>
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      guard]

  rfl

theorem parse (s : Str) :
    ∃ y, parse_rgb s = ok y ∧ y.map raw = V2.Hex.parse true (s.val.map toByte) := by
  obtain ⟨v,p,head⟩ := checked s
  cases v with
  | none =>
    refine ⟨none,?_,?_⟩
    · simp [parse_rgb,p,rgb.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    · unfold V2.Hex.parse
      split
      · next h _ _ _ _ _ _ e =>
        simp [e] at head
        simp [head,guard]
      · rfl
  | some rest =>
    change s.val.map toByte = 35 :: rest.val.map toByte at head
    by_cases len : rest.val.length = 6
    · obtain ⟨a,b,c,d,e,f,eq⟩ : ∃ a b c d e f, rest.val = [a,b,c,d,e,f] := by
        generalize h : rest.val = data at len ⊢
        simp only [List.length_eq_succ_iff] at len
        grind
      by_cases yes : ascii rest.val = true
      · exact valid s rest p head a b c d e f eq yes
      · refine ⟨none,?_,?_⟩
        · simp [parse_rgb,p,rgb.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
            entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,core.str.Str.len,len,
            rgb.core.str.Str.is_ascii,yes]
        · have same : (rest.val.map toByte).all (· < 128) ≠ true := by simpa [List.all_map,ascii] using yes
          rw [head,eq]
          rw [eq] at same
          simp only [List.map_cons,List.map_nil] at same ⊢
          rw [V2.Hex.parse]
          simp only [Bool.and_eq_true, same]
          rfl
    · refine ⟨none,?_,?_⟩
      · simp [parse_rgb,p,rgb.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          entry.core.option.Option.Insts.CoreOpsTry_traitTry.branch,core.str.Str.len,len]
      · rw [head]
        unfold V2.Hex.parse
        split
        · next h _ _ _ _ _ _ e => have := congrArg List.length e; simp [len] at this
        · rfl

noncomputable def decode (s : Str) := (parse s).choose.map convert

theorem matched (s : Str) :
    ∃ output, parse_rgb s = ok output ∧ output.map convert = decode s ∧
      (decode s).map (fun c => (toByte c.r,toByte c.g,toByte c.b)) =
        V2.Hex.parse true (s.val.map toByte) := by
  obtain ⟨same,result⟩ := (parse s).choose_spec
  refine ⟨_,same,rfl,?_⟩
  simp only [decode,Option.map_map]
  exact result

theorem strict (s : Str) (r g b : UInt8) (shape : V2.Hex.parse false (s.val.map toByte) = some (r,g,b)) :
    decode s = some ⟨byte r,byte g,byte b⟩ := by
  obtain ⟨_,_,_,same⟩ := matched s
  rw [V2.Hex.accepted _ _ _ _ shape] at same
  cases h : decode s with
  | none => rw [h] at same; cases same
  | some c =>
    rw [h] at same
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at same
    rw [← same.1,← same.2.1,← same.2.2]
    rfl

open PaletteProof in
def channelValue (x : Key) : Option V2.Queries.Color :=
  (deref x).bind fun s =>
    (V2.Hex.parse true (s.val.map toByte)).map (fun (r,g,b) => ⟨r,g,b⟩)

private theorem equal (x : PaletteProof.Key) :
    (PaletteProof.read decode x).map QueryProof.rgb = channelValue x := by
  unfold PaletteProof.read channelValue
  cases PaletteProof.deref x with
  | none => rfl
  | some s =>
    obtain ⟨_,_,_,same⟩ := matched s
    simp only [Option.bind_some]
    rw [← same]
    simp only [Option.map_map]
    rfl

def colors (p : entry.proto.message.Profile) : V2.Queries.Profile :=
  ⟨channelValue p.fg,channelValue p.bg,channelValue p.cursor,
   p.scheme.map fun s => match s with | .Light => .light | .Dark => .dark⟩

theorem values (p : entry.proto.message.Profile) :
    PaletteProof.profile (PaletteProof.convert p) decode = colors p := by
  obtain ⟨_,_,_,a,b,c,d⟩ := PaletteProof.fields p decode
  rw [equal] at a b c
  unfold colors
  rw [← a,← b,← c]
  cases e : PaletteProof.profile (PaletteProof.convert p) decode with
  | mk fg bg cursor scheme =>
    rw [e] at d
    simp only [V2.Queries.Profile.mk.injEq,true_and]
    rcases eq : p.scheme with _ | (_|_) <;> simpa [eq] using d

theorem turn (l : palette.Live) (p : entry.proto.message.Profile) (o : palette.Seen) (r r' : Std.U64)
    (valid : PaletteProof.Valid (PaletteProof.convert p))
    (room : r + 1#u64 = ok r') (shade : PaletteProof.observed l.term.effects) :
    let paint := colors p
    let next := PaletteProof.applied l (PaletteProof.convert p) decode
    ∃ request,
      PaletteProof.choices next.term.driver = PaletteProof.choices l.term.driver ++ paint.defaults ∧
      PaletteProof.answer next.term.effects = paint.selected ∧
      PaletteProof.selected request = PaletteProof.Observed.notify
        (PaletteProof.answer l.term.effects) paint.selected (PaletteProof.modes l.term) ∧
      palette.Session.set_profile ⟨.Live l,r⟩ (PaletteProof.convert p) decode o =
        PaletteProof.afterCall ⟨.Live next,r'⟩ next o request :=
  by rw [← values];exact PaletteProof.live l p decode o r r' valid room shade

end RGBProof
