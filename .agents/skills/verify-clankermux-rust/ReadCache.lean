import ReadCall

open Aeneas Aeneas.Std Result inspect ReadIndex ReadDispatch
namespace ReadProof

def remember (table : Table) (k : ReadKey) (s : V2.Read.Snapshot) (bytes : Std.Usize) : Table :=
  fun x rev => if bytes.val ≤ 8388608 ∧ x = key k ∧ rev = s.revision then some s else table x rev

inductive CacheTrace (engine : V2.Last.Engine) (scroll room : Nat) (codec : Codec) :
    Queue → Table → Prop
  | fresh {q} (opened : recent.Recent.new Raw keyEq = ok q) :
      CacheTrace engine scroll room codec q (fun _ _ => none)
  | get {q table k rev raw next} (before : CacheTrace engine scroll room codec q table)
      (call : recent.get keyEq q k rev = ok (raw,next)) : CacheTrace engine scroll room codec next table
  | put {q table k rev raw bytes next} (before : CacheTrace engine scroll room codec q table)
      (s : V2.Read.Snapshot) (t : V2.Read.Text)
      (revision : rev.val = s.revision)
      (render : s.render (key k).rows (key k).format engine scroll room = .ok t)
      (encoded : codec (s.reply t) = .Ok raw) (charged : bytes.val = raw.raw.utf8ByteSize)
      (call : recent.insert keyEq q k rev raw bytes = ok (raw,next)) :
      CacheTrace engine scroll room codec next (remember table k s bytes)

theorem CacheTrace.built {engine scroll room codec q table}
    (trace : CacheTrace engine scroll room codec q table) :
    RecentProof.Fits q ∧ Populated q table engine scroll room codec := by
  induction trace with
  | fresh opened =>
    obtain ⟨ctor,ok⟩ := RecentProof.initial Raw keyEq
    cases ok_injective (opened.symm.trans ctor)
    exact ⟨ok, by simp [Populated]⟩
  | @get q table k rev raw next _ call ih =>
    obtain ⟨_,_,run,sub,_⟩ := RecentProof.query law q k rev ih.1
    cases ok_injective (run.symm.trans call)
    exact ⟨RecentProof.sub ih.1 sub, fun e mem => ih.2 e ((sub.map item).subset mem)⟩
  | @put q table k rev raw bytes next _ s t revision render encoded charged call ih =>
    obtain ⟨after,run,fit,_,model⟩ := RecentProof.publish law q k rev raw bytes ih.1
    have eq := (Prod.mk.inj (ok_injective (run.symm.trans call))).2
    subst next
    refine ⟨fit,?_⟩
    intro e mem
    rw [liftList,model,V2.Recent.insert] at mem
    obtain ⟨x,kept,rfl⟩ := List.mem_map.mp mem
    by_cases large : 8388608 < bytes.val
    · rw [ite_eq_left large] at kept
      have same : remember table k s bytes = table := by
        funext _ _; simp [remember, Nat.not_le_of_lt large]
      rw [same]
      exact ih.2 _ (by rw [liftList]; exact List.mem_map.mpr ⟨x,kept,rfl⟩)
    rw [ite_eq_right large] at kept
    rcases List.mem_append.mp kept with prefixMem | fresh
    · obtain ⟨old,ne⟩ := List.mem_filter.mp ((V2.Recent.newest _ _).1.subset prefixMem)
      obtain ⟨v,⟨prior,z,obs,out,reply⟩,code,size⟩ :=
        ih.2 (liftKey x) (by rw [liftList]; exact List.mem_map.mpr ⟨x,old,rfl⟩)
      refine ⟨v,⟨prior,z,?_,out,reply⟩,code,size⟩
      simpa only [remember,liftKey,injective,show x.key ≠ k by simpa using ne,
        false_and,and_false,ite_false] using obs
    · cases List.mem_singleton.mp fresh
      refine ⟨_,⟨s,t,?_,render,rfl⟩,encoded,charged⟩
      simp [remember,liftKey,revision,Nat.le_of_not_gt large]

theorem CacheTrace.saved (d : Calls) (r : Registry) (s : Session) (i : Inputs) (h : Helpers d i s)
    (k : ReadKey) (t : Text) (raw : Raw) {table scroll room codec}
    (trace : CacheTrace i.engine scroll room codec r.reads.saved table) (code : Encoding d codec room)
    (render : (i.snapshot s).render (key k).rows (key k).format i.engine scroll room = .ok (rendered t))
    (encoded : d.encode (response s t) = .Ok raw) :
    ∃ bytes next, bytes.val = raw.raw.utf8ByteSize ∧
      recent.insert keyEq r.reads.saved k s.revision raw bytes = ok (raw,next) ∧
      CacheTrace i.engine scroll room codec next (remember table k (i.snapshot s) bytes) ∧
      finish d r s k (.Ok t) = ok (.Ok (r.reads.watch k s.revision raw bytes next)) := by
  obtain ⟨str,n,got,charged,size⟩ := charge raw (code.bound _ _ (V2.Read.rendered render) encoded)
  obtain ⟨next,call,_,saved,_⟩ := ReadIndex.publish r.reads k s.revision raw n trace.built.1
  refine ⟨n,next,size,call,?_,?_⟩
  · rw [code.raw,metadata d i s h] at encoded
    exact trace.put (i.snapshot s) (rendered t) rfl render encoded size call
  · simp [finish,encoded,got,charged,saved]

def Target (p : proto.message.ReadParams) (view : V2.Read.Snapshot) (k : V2.Read.Key)
    (rev : Nat) : Prop :=
  rev = view.revision ∧ ∃ rows, V2.Read.select (request p).scope (request p).scrollback = .ok rows ∧
    V2.Read.cacheKey p.session rows (V2.Read.format (request p).format) view.body = .ok k

def Reusable (q : Queue) (table : Table) (engine : V2.Last.Engine) (scroll room : Nat)
    (p : proto.message.ReadParams) (view : V2.Read.Snapshot) : Prop :=
  ∀ e ∈ q.items.map item, Target p view e.key e.revision →
    ∀ prior, table e.key e.revision = some prior →
    ∀ t, prior.render e.key.rows e.key.format engine scroll room = .ok t →
      view.render e.key.rows e.key.format engine scroll room = .ok t ∧ view.reply t = prior.reply t

theorem CacheTrace.forRead {scroll room codec q table} (i : Inputs)
    (trace : CacheTrace i.engine scroll room codec q table) (p : proto.message.ReadParams)
    (found : Option Session)
    (reuse : ∀ s, found = some s → Reusable q table i.engine scroll room p (i.snapshot s)) :
    ∃ table', Populated q table' i.engine scroll room codec ∧
      ∀ s, found = some s → Stable table' p (i.snapshot s) := by
  classical
  cases found with
  | none => exact ⟨table,trace.built.2,by simp⟩
  | some session =>
    let view := i.snapshot session
    let observed : Table := fun k rev => if Target p view k rev then some view else table k rev
    refine ⟨observed,?_,?_⟩
    · intro e mem
      obtain ⟨v,⟨prior,t,seen,render,reply⟩,code,size⟩ := trace.built.2 e mem
      refine ⟨v,?_,code,size⟩
      by_cases hit : Target p view e.key e.revision
      · obtain ⟨out,eq⟩ := reuse session rfl e mem hit prior seen t render
        exact ⟨view,t,ite_eq_left hit,out,eq.trans reply⟩
      · exact ⟨prior,t,(ite_eq_right hit).trans seen,render,reply⟩
    · intro v eq
      cases eq
      intro rows k select key
      exact ite_eq_left ⟨rfl,rows,select,key⟩

theorem CacheTrace.resident {engine scroll room codec} (s : V2.Read.Snapshot)
    (k : ReadKey) (rev stale : Std.U64) (t : V2.Read.Text) (raw : Raw) (bytes : Std.Usize)
    (revision : rev.val = s.revision) (changed : stale.val ≠ rev.val)
    (render : s.render (key k).rows (key k).format engine scroll room = .ok t)
    (encoded : codec (s.reply t) = .Ok raw) (charged : bytes.val = raw.raw.utf8ByteSize)
    (fits : bytes.val ≤ 8388608) :
    ∃ q table, recent.insert keyEq ⟨[],0⟩ k rev raw bytes = ok (raw,q) ∧
      CacheTrace engine scroll room codec q table ∧ table (key k) rev.val = some s ∧
      (∀ p, Reusable q table engine scroll room p s) ∧
      recent.get keyEq q k rev = ok (some raw,q) ∧
      ∃ next, recent.get keyEq q k stale = ok (none,next) ∧ next.items = [] := by
  obtain ⟨init,empty⟩ := RecentProof.initial Raw keyEq
  obtain ⟨q,insert,bound,_,model⟩ := RecentProof.publish law _ k rev raw bytes empty
  have start : CacheTrace engine scroll room codec _ _ := CacheTrace.fresh init
  refine ⟨q,_,insert,start.put s t revision render encoded charged insert,?_,?_,?_,?_⟩
  · simp [remember,fits,revision]
  · intro p e _ _ prior observed text rendered
    unfold remember at observed
    split at observed
    · cases observed; exact ⟨rendered,rfl⟩
    · contradiction
  · obtain ⟨v,next,called,_,found,same⟩ := RecentProof.query law q k rev bound
    have hit := congrArg Prod.fst found
    simp [model,V2.Recent.insert, Nat.not_lt_of_ge fits,V2.Recent.suffix,V2.Recent.get] at hit
    cases hit
    rw [called,(same _ rfl).1]
  · obtain ⟨v,next,called,_,found,_⟩ := RecentProof.query law q k stale bound
    simp [model,V2.Recent.insert,Nat.not_lt_of_ge fits,V2.Recent.suffix,V2.Recent.get,Ne.symm changed] at found
    exact ⟨next,by rw [called,← found.1],found.2⟩

end ReadProof
