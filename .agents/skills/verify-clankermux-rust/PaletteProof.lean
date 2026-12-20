import Palette.Funs
import QueryProof
import V2.Palette

open Aeneas Aeneas.Std Result palette
namespace PaletteProof

namespace Observed
open V2.Size (Scheme)

def notify (before after : Option Scheme) (reads : Nat → Bool) : Option Scheme :=
  if after ≠ before ∧ reads 2031 then after else none

theorem changed (before after : Option Scheme) (reads : Nat → Bool) (s : Scheme) :
    notify before after reads = some s ↔
    after = some s ∧ V2.Queries.reportKnown before s reads := by
  unfold notify V2.Queries.reportKnown
  split <;> simp_all
  all_goals grind

theorem cleared (before : Option Scheme) (reads : Nat → Bool) :
    notify before none reads = none := by simp [notify]

end Observed

abbrev Key := Option String
abbrev Fits (x : Key) := ∀ s, x = some s → s.toByteArray.size ≤ Std.U32.max

def deref (x : Key) : Option Str :=
  x.bind fun s => if h : s.toByteArray.size ≤ Std.U32.max then some (toStr s h) else none

def read (parse : Parse) (x : Key) := (deref x).bind parse

private theorem view (x : Key) (okx : Fits x) :
    palette.core.option.Option.as_deref palette.alloc.string.String.Insts.CoreOpsDerefDerefStr x =
      ok (deref x) := by
  cases x with
  | none => rfl
  | some s =>
    have h : s.utf8ByteSize ≤ Std.U32.max := okx s rfl
    simp [palette.core.option.Option.as_deref,logcheck.core.option.Option.as_deref,deref,
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,alloc.string.String.as_str,h]

def defaultRgb : ColorKind → query.Rgb
  | .Foreground | .Cursor => ⟨255#u8,255#u8,255#u8⟩
  | .Background => ⟨40#u8,44#u8,52#u8⟩

theorem fallback (k : ColorKind) :
    default_color k = ok (defaultRgb k) ∧
    QueryProof.rgb (defaultRgb k) = V2.Queries.fallback (QueryProof.kind (color k)) := by
  cases k <;> exact ⟨rfl,rfl⟩

def result (parse : Parse) (k : ColorKind) (v : Key) :=
  (read parse v).getD (defaultRgb k)

def append (d : Driver) (k : query.ColorKind) (v : query.Rgb) :=
  {d with applied := d.applied ++ [(k,some v,d.sets d.applied.length k (some v))]}

private theorem step (t : Terminal) (k : ColorKind) (v : Key) (parse : Parse)
    (vs : List (ColorKind × Key)) (valid : Fits v) :
    Session.set_profile_loop ((k,v)::vs) parse t =
      Session.set_profile_loop vs parse { t with driver := append t.driver (color k) (result parse k v) } := by
  rw [Session.set_profile_loop]
  simp [palette.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    entry.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    view v valid,(fallback k).1]
  unfold result read
  cases deref v <;> simp [palette.core.option.Option.and_then,
    Session.set_profile.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0StrOptionRgb.call_once,
    parse_rgb,Terminal.set_color,append,lift,core.option.Option.unwrap_or]
  case some s => cases parse s <;> rfl

abbrev Profile := palette.proto.message.Profile

def picture (d : Driver) (p : Profile) (parse : Parse) : Driver :=
  let start := append d .Foreground (result parse .Foreground p.fg)
  let mid := append start .Background (result parse .Background p.bg)
  append mid .Cursor (result parse .Cursor p.cursor)

abbrev Valid (p : Profile) := Fits p.fg ∧ Fits p.bg ∧ Fits p.cursor

theorem three (t : Terminal) (p : Profile) (parse : Parse) (valid : Valid p) :
    Session.set_profile_loop [(.Foreground,p.fg),(.Background,p.bg),(.Cursor,p.cursor)] parse t =
      ok {t with driver := picture t.driver p parse} := by
  rw [step _ _ _ _ _ valid.1,step _ _ _ _ _ valid.2.1,step _ _ _ _ _ valid.2.2,Session.set_profile_loop]
  simp [palette.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    entry.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,picture,color]

def decode : palette.proto.message.Scheme → ColorScheme
  | .Light => .Light
  | .Dark => .Dark

def change (t : Terminal) (p : Profile) (parse : Parse) : Terminal :=
  ⟨{t.effects with scheme := p.scheme.map decode,bg := read parse p.bg},picture t.driver p parse⟩

def selected (x : Option ColorScheme) := x.map (QueryProof.scheme ∘ tone)

private theorem changed (a b : Option ColorScheme) :
    core.cmp.PartialEq.ne.trait_default
      (palette.core.option.Option.Insts.CoreCmpPartialEqOption ColorScheme.Insts.CoreCmpPartialEqColorScheme) a b =
      ok (decide (selected a ≠ selected b)) := by
  rcases a with _ | (_|_) <;> rcases b with _ | (_|_) <;>
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    ColorScheme.Insts.CoreCmpPartialEqColorScheme.eq,selected,tone,QueryProof.scheme] <;> simp [ColorScheme.read_discriminant]

def observed (e : Effects) := ∀ c : query.Rgb,
  e.keep.2 c.r c.g c.b = V2.Queries.belowHalf (QueryProof.rgb c)

def answer (e : Effects) :=
  V2.Queries.choose V2.Queries.belowHalf (selected e.scheme) (e.bg.map QueryProof.rgb)

theorem current (e : Effects) (shade : observed e) :
    ∃ s, e.scheme_answer = ok s ∧ selected s = answer e := by
  obtain ⟨s,run,eq⟩ := QueryProof.selected e.project e.keep.2 shade
  refine ⟨s.map fromTone,?_,?_⟩
  · cases h : e.project.scheme_answer e.keep.2 <;> simp [query.Effects.color_scheme,h] at run
    simp [Effects.scheme_answer,h,run]
  · suffices selected (s.map fromTone) = s.map QueryProof.scheme by
      rw [this];simpa [Effects.project,answer,selected] using eq
    rcases s with _ | (_|_) <;> rfl


def readMode (t : Terminal) : Bool := match t.driver.read 2031#u16 with
  | .Ok b => b
  | .Err _ => false

def report (before after : Option ColorScheme) (mode : Bool) :=
  if selected after ≠ selected before ∧ mode then after else none

def afterCall (s : Session) (l : Live) (o : Seen) (change : Option ColorScheme) :
    Result (Session × Seen) := do
  match change with
  | none => ok (s,o)
  | some tone =>
    let (bytes,start) ← color_scheme_report tone o
    let (r,finish) ← l.push_input bytes none start
    match r with
    | .Ok _ => ok (s,finish)
    | .Err pair => let (_,m) := pair; ok (s,{finish with dropped := some m})

private theorem loadBG (p : Profile) (parse : Parse) :
    palette.core.option.Option.and_then
      Session.set_profile.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0StrOptionRgb
      (deref p.bg) parse = ok (read parse p.bg) := by
  unfold read
  cases deref p.bg <;> simp [palette.core.option.Option.and_then,parse_rgb,
    Session.set_profile.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0StrOptionRgb.call_once]

private theorem loadScheme (p : Profile) :
    core.option.Option.map
      Session.set_profile.closure.Insts.CoreOpsFunctionFnOnceTupleSchemeColorScheme p.scheme () =
      ok (p.scheme.map decode) := by
  rcases h : p.scheme with _ | (_|_) <;> simp [core.option.Option.map,
    Session.set_profile.closure.Insts.CoreOpsFunctionFnOnceTupleSchemeColorScheme.call_once,decode]

def applied (l : Live) (p : Profile) (parse : Parse) := {l with term := change l.term p parse}

theorem updates (l : Live) (p : Profile) (parse : Parse) (o : Seen) (r r' : Std.U64)
    (valid : Valid p) (room : r + 1#u64 = ok r') (shade : observed l.term.effects) :
    ∃ a b,
      selected a = answer l.term.effects ∧
      selected b = answer (applied l p parse).term.effects ∧
      Session.set_profile ⟨.Live l,r⟩ p parse o =
        afterCall ⟨.Live (applied l p parse),r'⟩ (applied l p parse) o (report a b (readMode l.term)) := by
  obtain ⟨a,h1,ack⟩ := current l.term.effects shade
  obtain ⟨b,h2,bck⟩ := current (applied l p parse).term.effects shade
  refine ⟨a,b,ack,bck,?_⟩
  have bg := loadBG p parse
  have tone := loadScheme p
  have single (t : Terminal) : Session.set_profile_loop
      [(.Foreground,p.fg),(.Background,p.bg),(.Cursor,p.cursor)] parse t =
      ok {t with driver := picture t.driver p parse} := three t p parse valid
  change Effects.scheme_answer ⟨p.scheme.map decode,read parse p.bg,l.term.effects.keep⟩ = ok b at h2
  simp [Session.set_profile,room,single,bg,tone,h2,changed,Terminal.handler,h1,Terminal.handler_mut,view _ valid.2.1,
    palette.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    entry.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter]
  have mode : ∃ res, l.term.driver.read 2031#u16 = res := ⟨_,rfl⟩
  obtain ⟨res,hm⟩ := mode
  by_cases eq : selected b = selected a
  · simp [eq,report,afterCall,applied,change]
  · rcases b with _ | b
    · simp [report,afterCall,applied,change]
    rcases res with (_|_)|_
    all_goals simp [eq,report,afterCall,applied,change,Terminal.mode,picture,append,hm,readMode,
      core.result.Result.unwrap_or,lift]
    rfl

end PaletteProof
