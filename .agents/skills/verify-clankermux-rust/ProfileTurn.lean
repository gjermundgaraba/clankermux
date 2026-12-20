import PaletteProof

open Aeneas Aeneas.Std Result palette
namespace PaletteProof

def profile (p : Profile) (parse : Parse) : V2.Queries.Profile :=
  ⟨(read parse p.fg).map QueryProof.rgb,(read parse p.bg).map QueryProof.rgb,
    (read parse p.cursor).map QueryProof.rgb, selected (p.scheme.map decode)⟩

def convert (p : entry.proto.message.Profile) : Profile :=
  ⟨p.fg,p.bg,p.cursor,p.scheme.map fun s => match s with | .Dark => .Dark | .Light => .Light⟩

theorem raw (k : ColorKind) (s : ColorScheme) :
    (color k).ctorIdx = k.ctorIdx ∧ (tone s).ctorIdx = s.ctorIdx ∧ fromTone (tone s) = s := by
  cases k <;> cases s <;> exact ⟨rfl,rfl,rfl⟩

theorem fields (input : entry.proto.message.Profile) (parse : Parse) :
    let p := convert input
    let m := profile p parse
    p.fg = input.fg ∧ p.bg = input.bg ∧ p.cursor = input.cursor ∧
    m.foreground = (read parse input.fg).map QueryProof.rgb ∧
    m.background = (read parse input.bg).map QueryProof.rgb ∧
    m.cursor = (read parse input.cursor).map QueryProof.rgb ∧
    m.scheme = input.scheme.map (fun s => match s with | .Light => .light | .Dark => .dark) := by
  rcases input with ⟨_,_,_,_|(_|_)⟩ <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def choices (d : Driver) :=
  d.applied.filterMap fun (k,v,_) => v.map (fun x => (QueryProof.kind k,QueryProof.rgb x))

private theorem expected (parse : Parse) (k : ColorKind) (v : Key) :
    QueryProof.rgb (result parse k v) =
      ((read parse v).map QueryProof.rgb).getD (V2.Queries.fallback (QueryProof.kind (color k))) := by
  unfold result
  cases read parse v with
  | some _ => rfl
  | none => exact (fallback k).2

theorem defaults (t : Terminal) (p : Profile) (parse : Parse) :
    choices (change t p parse).driver = choices t.driver ++ (profile p parse).defaults ∧
    answer (change t p parse).effects = (profile p parse).selected := by
  constructor
  · simp [choices,change,picture,append,expected,profile,V2.Queries.Profile.defaults,V2.Queries.Profile.color,color,QueryProof.kind]
  · rfl

def modes (t : Terminal) (n : Nat) :=
  match t.driver.read (if h : n ≤ UScalar.cMax UScalarTy.U16 then Std.U16.ofNat n h else 0#u16) with
  | .Ok value => value
  | .Err _ => false

theorem attempted (a b : Option ColorScheme) (t : Terminal) :
    selected (report a b (readMode t)) =
    PaletteProof.Observed.notify (selected a) (selected b) (modes t) := by
  have same : modes t 2031 = readMode t := by rfl
  unfold PaletteProof.Observed.notify
  rw [same]
  unfold report
  split <;> rfl

theorem parked (r : Std.U64) (p : Profile) (parse : Parse) (o : Seen) :
    Session.set_profile ⟨.Parked,r⟩ p parse o = ok (⟨.Parked,r⟩,o) := by rfl

theorem live (l : Live) (p : entry.proto.message.Profile) (parse : Parse) (o : Seen) (r r' : Std.U64)
    (valid : Valid (convert p)) (room : r + 1#u64 = ok r') (shade : observed l.term.effects) :
    let paint := profile (convert p) parse
    let next := applied l (convert p) parse
    ∃ request,
      choices next.term.driver = choices l.term.driver ++ paint.defaults ∧
      answer next.term.effects = paint.selected ∧
      selected request = PaletteProof.Observed.notify (answer l.term.effects) paint.selected (modes l.term) ∧
      Session.set_profile ⟨.Live l,r⟩ (convert p) parse o =
        afterCall ⟨.Live next,r'⟩ next o request := by
  intro paint next
  obtain ⟨a,b,before,after,same⟩ := updates l (convert p) parse o r r' valid room shade
  obtain ⟨set,final⟩ := defaults l.term (convert p) parse
  refine ⟨report a b (readMode l.term),set,final,?_,same⟩
  rw [attempted,before,after];rfl

theorem idle (s : Session) (l : Live) (o : Seen) :
    afterCall s l o none = ok (s,o) := by rfl

def effects (o : Seen) (l : Live) (q : query.ColorScheme)
    (bytes : InputProof.Bytes) (r : query.Posted) : Seen :=
  ⟨{o.channels with
      encoded := o.channels.encoded ++ [(q,bytes)]
      sent := o.channels.sent ++ [(l.port,bytes,none,r)]},
   match r with | .Ok _ => o.dropped | .Err (_,msg) => some msg⟩

theorem pushed (s : Session) (l : Live) (o : Seen) (k : ColorScheme)
    (accept : V2.Input.UnitData → Nat → Bool)
    (sent : ∀ pty, l.port.pty = some pty → InputProof.observed pty.input.tx accept)
    (room : (QueryProof.output o.channels.encoder (QueryProof.scheme (tone k))).2.val ≤ 32) :
    let (buf,n) := QueryProof.output o.channels.encoder (QueryProof.scheme (tone k))
    ∃ bytes r, afterCall s l o (some k) = ok (s,effects o l (tone k) bytes r) ∧
      bytes.val = buf.val.take n.val ∧ InputProof.result true r = some
        (V2.Input.attempt (InputProof.endpoint l.port) accept ⟨InputProof.octets bytes,none⟩) := by
  obtain ⟨bytes,write,contents⟩ := QueryProof.encoded (tone k) o.channels.encoder room
  obtain ⟨r,act,same⟩ := InputProof.bridge l.port bytes none accept sent
  refine ⟨bytes,r,?_,contents,same⟩
  rcases r with _ | ⟨_,_⟩ <;>
    simp [afterCall,color_scheme_report,write,Live.push_input,query.Live.push_input,effects] at act ⊢
  all_goals simp [act]

end PaletteProof
