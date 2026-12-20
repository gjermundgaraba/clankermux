import Size
import RGBProof

open Aeneas Aeneas.Std Result palette
namespace PaletteProof

abbrev Payload := entry.proto.message.Profile

noncomputable def next (l : Live) (p : Option Payload) :=
  match p with
  | none => l
  | some x => applied l (convert x) RGBProof.decode

noncomputable def calls (l : Live) (p : Option Payload) (o : Seen) (r : Std.U64) :=
  match p with
  | none => ok (Session.mk (.Live l) r,o)
  | some x => Session.set_profile ⟨.Live l,r⟩ (convert x) RGBProof.decode o

def ready (p : Option Payload) (r r' : Std.U64) : Prop :=
  match p with
  | none => r' = r
  | some x => Valid (convert x) ∧ r + 1#u64 = ok r'

def direct (l : Live) (a : Option V2.Size.Scheme) : Prop :=
  let e := l.term.effects
  ∃ s, e.project.color_scheme e.keep.2 = ok (s,e.project) ∧ s.map QueryProof.scheme = a

theorem queried (e : Effects) (shade : observed e) :
    ∃ s, e.project.color_scheme e.keep.2 = ok (s,e.project) ∧ s.map QueryProof.scheme = answer e := by
  obtain ⟨s,run,same⟩ := QueryProof.selected e.project e.keep.2 shade
  exact ⟨s,run,by simpa [Effects.project,answer,selected] using same⟩

theorem reportCall (l : Live) (p : Option Payload) (o : Seen) (r r' : Std.U64)
    (valid : ready p r r') (shade : observed l.term.effects) :
    let live := next l p
    let paint := p.map RGBProof.colors
    let before := answer l.term.effects
    let after := V2.Queries.latest before paint
    observed live.term.effects ∧ answer live.term.effects = after ∧ direct live after ∧
    choices live.term.driver = choices l.term.driver ++ (paint.toList.flatMap V2.Queries.Profile.defaults) ∧
    ∃ request,
      selected request = Observed.notify before after (modes l.term) ∧
      calls l p o r = afterCall ⟨.Live live,r'⟩ live o request := by
  cases p with
  | none =>
    change r' = r at valid
    subst r'
    exact ⟨shade,rfl,queried _ shade,by simp [next],none,by simp [Observed.notify,V2.Queries.latest,selected],rfl⟩
  | some x =>
    obtain ⟨request,set,same,notify,run⟩ := RGBProof.turn l x o r r' valid.1 valid.2 shade
    have final := queried (next l (some x)).term.effects shade
    refine ⟨shade,same,?_,?_,request,notify,run⟩
    · change direct _ (RGBProof.colors x).selected
      rw [← same]
      exact final
    · simpa only [next,Option.map_some,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] using set

theorem viewport (s : entry.size.Session) (body : entry.size.Live)
    (v : entry.proto.message.Viewport) (src : entry.size.Source)
    (live : s.body = .Live body) (active : s.exited_at = none)
    (fresh : s.trace.target = none) (empty : s.trace.profile = none)
    (l : Live) (o : Seen) (r r' : Std.U64)
    (valid : ready v.profile r r') (shade : observed l.term.effects) :
    let after := V2.Queries.latest (answer l.term.effects) (v.profile.map RGBProof.colors)
    ∃ changed out request,
      s.apply_report v src = ok (changed,out) ∧ out.trace.profile = v.profile ∧
      let live := next l out.trace.profile
      calls l out.trace.profile o r = afterCall ⟨.Live live,r'⟩ live o request ∧
      selected request = Observed.notify (answer l.term.effects) after (modes l.term) ∧
      direct live after := by
  obtain ⟨changed,out,_,run,_,_,profile,_⟩ := Sizing.applyReport s body v src live active fresh
  have recorded : out.trace.profile = v.profile := by rw [profile,empty]; cases v.profile <;> rfl
  obtain ⟨_,_,direct,_,request,notify,set⟩ := reportCall l v.profile o r r' valid shade
  refine ⟨changed,out,request,run,recorded,?_⟩
  rw [recorded]
  exact ⟨set,notify,direct⟩

def bounded (o : Seen) :=
  ∀ k, (QueryProof.output o.channels.encoder k).2.val ≤ 32

def sender (l : Live) (accept : V2.Input.UnitData → Nat → Bool) :=
  ∀ pty, l.port.pty = some pty → InputProof.observed pty.input.tx accept

def submission (l : Live) (o out : Seen) (accept : V2.Input.UnitData → Nat → Bool) :
    Option ColorScheme → Prop
  | none => out = o
  | some k =>
    let (buf,n) := QueryProof.output o.channels.encoder (QueryProof.scheme (tone k))
    ∃ v r, out = effects o l (tone k) v r ∧ v.val = buf.val.take n.val ∧
      InputProof.result true r = some
        (V2.Input.attempt (InputProof.endpoint l.port) accept ⟨InputProof.octets v,none⟩)

private theorem submit (s : Session) (l : Live) (o : Seen) (k : Option ColorScheme)
    (accept : V2.Input.UnitData → Nat → Bool) (sent : sender l accept) (room : bounded o) :
    ∃ out, afterCall s l o k = ok (s,out) ∧ submission l o out accept k ∧ bounded out := by
  cases k with
  | none => exact ⟨o,rfl,rfl,room⟩
  | some k =>
    obtain ⟨v,r,call,bytes,answer⟩ := pushed s l o k accept sent (room _)
    exact ⟨_,call,⟨v,r,rfl,bytes,answer⟩,room⟩

private theorem retained (l : Live) (p : Option Payload) (accept : V2.Input.UnitData → Nat → Bool)
    (sent : sender l accept) : sender (next l p) accept := by
  cases p <;> exact sent

theorem consecutive (l : Live) (p q : Option Payload) (o : Seen) (r r' r'' : Std.U64)
    (first : ready p r r') (second : ready q r' r'') (shade : observed l.term.effects)
    (room : bounded o) (accept : V2.Input.UnitData → Nat → Bool)
    (sent : sender l accept) :
    let middle := next l p
    let final := next middle q
    let a := V2.Queries.latest (answer l.term.effects) (p.map RGBProof.colors)
    let b := V2.Queries.latest (answer l.term.effects) ((q.or p).map RGBProof.colors)
    ∃ x y o' o'', calls l p o r = ok (⟨.Live middle,r'⟩,o') ∧
      calls middle q o' r' = ok (⟨.Live final,r''⟩,o'') ∧
      direct middle a ∧ direct final b ∧
      selected x = Observed.notify (answer l.term.effects) a (modes l.term) ∧
      selected y = Observed.notify a b (modes middle.term) ∧
      submission middle o o' accept x ∧ submission final o' o'' accept y := by
  have middle := retained l p accept sent
  obtain ⟨shade',same,one,_,x,n1,a1⟩ := reportCall l p o r r' first shade
  obtain ⟨o',call,posted,room'⟩ := submit ⟨.Live (next l p),r'⟩ _ o x accept middle room
  obtain ⟨_,_,two,_,y,n2,a2⟩ := reportCall (next l p) q o' r' r'' second shade'
  obtain ⟨o'',call',posted',_⟩ := submit ⟨.Live (next (next l p) q),r''⟩ _ o' y accept (retained _ q _ middle) room'
  rw [same,V2.Queries.replace] at n2
  rw [same,V2.Queries.replace] at two
  exact ⟨x,y,o',o'',a1.trans call,a2.trans call',one,two,n1,n2,posted,posted'⟩

end PaletteProof
