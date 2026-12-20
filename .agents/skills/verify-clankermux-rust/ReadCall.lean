import ReadProof
open Aeneas Aeneas.Std Result inspect inspect.proto.message ReadIndex ReadDispatch

namespace ReadProof
noncomputable section

abbrev Codec := V2.Read.Reply → core.result.Result Raw String

def encode (codec : Codec) : Except V2.ErrorCode V2.Read.Reply → Except V2.ErrorCode Raw
  | .error e => .error e
  | .ok v => match codec v with
    | .Ok raw => .ok raw
    | .Err _ => .error .internal

def Checked (codec : Codec) (out : Result Reply) (model : Except V2.ErrorCode V2.Read.Reply) : Prop :=
  ∃ result, out = ok result ∧ value id result = encode codec model

structure Encoding (d : Calls) (codec : Codec) (room : Nat) : Prop where
  raw (v : Read) : d.encode v = codec (reply v)
  bound (v : Read) (raw : Raw) : V2.Json.textBytes v.text ≤ room →
    d.encode v = .Ok raw → raw.raw.utf8ByteSize ≤ Std.U32.max

structure Locked (cache : Cache) : Prop where
  before : RecentProof.Fits cache.fetched
  after : RecentProof.Fits cache.saved
  returns : ∀ k rev v n q, cache.watch k rev v n q = v

theorem charge (raw : Raw) (bound : raw.raw.utf8ByteSize ≤ Std.U32.max) :
    ∃ str n, alloc.string.String.as_str raw.raw = ok str ∧ inspect.core.str.Str.len str = ok n ∧
      n.val = raw.raw.utf8ByteSize := by
  have fits : UScalar.inBounds .Usize raw.raw.utf8ByteSize := by scalar_tac
  refine ⟨toStr raw.raw bound,UScalar.ofNatCore _ fits,?_,?_,UScalar.ofNatCore_val_eq fits⟩
  · simp [alloc.string.String.as_str,bound]
  · simp [inspect.core.str.Str.len,toStr,RustString.bytes,checkedMk fits]

theorem miss {room : Nat} (d : Calls) (r : Registry) (s : Session) (i : Inputs)
    (h : Helpers d i s) (codec : Codec) (code : Encoding d codec room) (locked : Locked r.reads)
    (k : ReadKey) (content : Answer Text)
    (bounded : ∀ t, content = .Ok t → V2.Json.textBytes t.text ≤ room) :
    Checked codec (finish d r s k content) (do
      let t ← value rendered content
      return (i.snapshot s).reply t) := by
  cases content with
  | Err e => cases e; exact ⟨.Err _,rfl,rfl⟩
  | Ok t =>
    simp only [value, Bind.bind, Except.bind, pure, Except.pure, finish, Checked, encode, ← metadata d i s h,
      ← code.raw]
    cases call : d.encode (response s t) with
    | Err _ => exact ⟨.Err (.Internal,""),rfl,rfl⟩
    | Ok raw =>
      obtain ⟨str,n,got,charged,_⟩ := charge raw (code.bound _ _ (bounded t rfl) call)
      obtain ⟨q,_,_,insert,_⟩ := publish r.reads k s.revision raw n locked.after
      exact ⟨.Ok raw,by simp [got,charged,insert,locked.returns],rfl⟩

abbrev Table := V2.Read.Key → Nat → Option V2.Read.Snapshot

def Populated (q : Queue) (table : Table) (engine : V2.Last.Engine)
    (scroll budget : Nat) (codec : Codec) : Prop :=
  ∀ e ∈ q.items.map item, ∃ v,
    V2.Read.Produced table engine scroll budget ⟨e.key,e.revision,v,e.bytes⟩ ∧
      codec v = .Ok e.value ∧ e.bytes = e.value.raw.utf8ByteSize

theorem serveCorrect (d : Calls) (r : Registry) (s : Session) (i : Inputs)
    (h : Helpers d i s) (codec : Codec) (locked : Locked r.reads)
    (k : ReadKey) (content : Answer Text) (table : Table) (scroll budget : Nat)
    (code : Encoding d codec budget)
    (made : Populated r.reads.fetched table i.engine scroll budget codec)
    (stable : table (key k) s.revision.val = some (i.snapshot s))
    (body : value rendered content =
      (i.snapshot s).render (key k).rows (key k).format i.engine scroll budget) :
    Checked codec (serve d r s k content) (do
      let t ← value rendered content
      return (i.snapshot s).reply t) := by
  obtain ⟨v,q,_,_,call,model⟩ := query r.reads k s.revision locked.before
  unfold serve
  rw [call,bind_ok]
  cases v with
  | none =>
    apply miss d r s i h codec code locked k content
    intro t eq
    rw [eq] at body
    exact V2.Read.rendered (t := rendered t) body.symm
  | some raw =>
    obtain ⟨_,e,mem,ek,er,ev⟩ := V2.Recent.hit _ _ _ raw (congrArg Prod.fst model)
    obtain ⟨reply,done,encoded,_⟩ := made e mem
    obtain ⟨snapshot,t,old,rendered,replied⟩ := done
    simp only [ek,er,stable,Option.some.injEq] at old
    subst snapshot
    dsimp only at rendered
    rw [← ek, rendered] at body
    change (i.snapshot s).reply t = reply at replied
    rw [ev] at encoded
    refine ⟨.Ok raw,rfl,?_⟩
    rw [body]
    simp [Bind.bind,Except.bind,pure,Except.pure,encode,replied,encoded,value]

def scrollback (r : Registry) := V2.cap r.config.limits.scrollback.val Std.Usize.max
def budget (r : Registry) := V2.cap r.config.limits.max_frame.val Std.Usize.max - 4096

theorem caps (n : Std.U64) :
    ∃ size, proto.limits.cap n = ok size ∧ size.val = V2.cap n.val Std.Usize.max := capV2 n

theorem format (p : ReadParams) :
    V2.Read.format (request p).format = kind (p.format.getD .Text) := by
  rcases p with ⟨_,_,f,_⟩; cases f <;> rfl

def Stable (table : Table) (p : ReadParams) (view : V2.Read.Snapshot) : Prop :=
  ∀ rows k, V2.Read.select (request p).scope (request p).scrollback = .ok rows →
    V2.Read.cacheKey p.session rows (V2.Read.format (request p).format) view.body = .ok k →
    table k view.revision = some view

theorem read (d : Calls) (r : Registry) (p : ReadParams) (i : Inputs) (codec : Codec) (table : Table)
    (short : p.session.utf8ByteSize ≤ Std.U32.max) (id : r.id = p.session)
    (helpers : ∀ s, r.observed = some s → Helpers d i s)
    (code : Encoding d codec (budget r)) (locked : Locked r.reads)
    (made : Populated r.reads.fetched table i.engine (scrollback r) (budget r) codec)
    (stable : ∀ s, r.observed = some s → Stable table p (i.snapshot s)) :
    Checked codec (call d r p)
      (V2.Read.read (request p) (r.observed.map i.snapshot) i.engine (scrollback r) (budget r)) := by
  obtain ⟨frame,limit,frameVal⟩ := caps r.config.limits.max_frame
  obtain ⟨scroll,lines,scrollVal⟩ := caps r.config.limits.scrollback
  let room := core.num.Usize.saturating_sub frame REPLY_MARGIN
  have roomVal : budget r = room.val := by
    have margin : REPLY_MARGIN.val = 4096 := by rw [REPLY_MARGIN]; scalar_tac
    unfold room core.num.Usize.saturating_sub budget
    rw [satVal,frameVal,margin]
  have allowed : scrollback r = scroll.val := scrollVal.symm
  rcases selected p with ⟨bad,scope⟩ | ⟨rows,okRows,scope⟩
  · rw [V2.Read.invalidFirst _ _ _ _ _ scope]
    exact ⟨_,invalid d r p bad,rfl⟩
  have scope' : V2.Read.select (request p).scope (request p).scrollback = .ok (region rows) := scope
  cases found : r.observed with
  | none =>
    refine ⟨_,missing d r p rows short id found okRows frame limit,?_⟩
    simp only [V2.Read.read,scope',Bind.bind,Except.bind,Option.map_none]
    rfl
  | some s =>
    have h := helpers s found
    have same := stable s found
    rw [dispatch d r p s short id found frame scroll limit lines rows okRows]
    have routed := route d r p s i h rows scroll room
    simp only [Route,start] at routed
    simp only [V2.Read.read,scope',Bind.bind,Except.bind,Option.map_some,format,allowed,roomVal,
      show (request p).session = p.session from rfl]
    rw [allowed,roomVal] at made
    cases stamp : V2.Read.cacheKey p.session (region rows) (kind (p.format.getD .Text)) (i.snapshot s).body with
    | error e =>
      rw [stamp] at routed
      obtain ⟨rfl,call⟩ := routed
      exact ⟨_,call,rfl⟩
    | ok expected =>
      rw [stamp] at routed
      obtain ⟨k,t,rfl,call,content⟩ := routed
      have bound := same _ _ scope' (by rw [format]; exact stamp)
      obtain ⟨a,b⟩ := V2.Read.keyFields stamp
      have answer := serveCorrect d r s i h codec locked k t table _ _ (roomVal ▸ code) made bound
        (by rw [a,b]; exact content)
      unfold start
      rw [call]
      rw [content] at answer
      exact answer

theorem afterQuery (c : Cache) (k : ReadKey) (rev : Std.U64)
    {table engine scroll room codec} (pop : Populated c.fetched table engine scroll room codec)
    (bound : RecentProof.Fits c.fetched) :
    ∃ v next, recent.get keyEq c.fetched k rev = ok (v,next) ∧
      Populated next table engine scroll room codec := by
  obtain ⟨v,next,call,sub,_⟩ := RecentProof.query law c.fetched k rev bound
  exact ⟨v,next,call,fun e mem => pop e ((sub.map item).subset mem)⟩

theorem inserted (d : Calls) (r : Registry) (s : Session) (i : Inputs)
    (h : Helpers d i s) (codec : Codec)
    (k : ReadKey) (t : Text) (raw : Raw) (table : Table) (scroll room : Nat)
    (code : Encoding d codec room)
    (fit : RecentProof.Fits r.reads.saved)
    (pop : Populated r.reads.saved table i.engine scroll room codec)
    (stable : table (key k) s.revision.val = some (i.snapshot s))
    (render : (i.snapshot s).render (key k).rows (key k).format i.engine scroll room = .ok (rendered t))
    (encoded : d.encode (response s t) = .Ok raw) :
    ∃ bytes next, bytes.val = raw.raw.utf8ByteSize ∧
      recent.insert keyEq r.reads.saved k s.revision raw bytes = ok (raw,next) ∧
      RecentProof.Fits next ∧ Populated next table i.engine scroll room codec ∧
      finish d r s k (.Ok t) = ok (.Ok (r.reads.watch k s.revision raw bytes next)) := by
  obtain ⟨str,n,got,charged,size⟩ := charge raw (code.bound _ _ (V2.Read.rendered render) encoded)
  obtain ⟨next,call,valid,sub,_⟩ := RecentProof.publish law r.reads.saved k s.revision raw n fit
  refine ⟨n,next,size,call,valid,?_,?_⟩
  · intro e mem
    obtain ⟨entry,inNext,rfl⟩ := List.mem_map.mp mem
    cases List.mem_append.mp (sub inNext) with
    | inl old => exact pop _ (List.mem_map.mpr ⟨entry,old,rfl⟩)
    | inr fresh =>
      cases List.mem_singleton.mp fresh
      rw [code.raw, metadata d i s h] at encoded
      exact ⟨_,⟨_,_,stable,render,rfl⟩,encoded,size⟩
  · simp [finish,encoded,got,charged,Recent.insert,call]

end
end ReadProof
