import Tail
import TextFilter
import Search
import StreamProof
import V2.Tail

open Aeneas Aeneas.Std Result entry entry.read V2.Tail
namespace Tail

theorem sameByte : StreamProof.byte = Wait.byte := by
  funext b
  exact UInt8.toNat_inj.mp (by rw [Wait.byteValue]; rfl)

def scan (prev : Option Std.U8) (cut : Bool) (first second : Slice Std.U8)
    (limit budget : Nat) (ended : Bool) : Ran :=
  let left := (first.val.map StreamProof.byte).foldl (step limit budget)
    (initial (prev.map StreamProof.byte) cut)
  settle limit budget ended ((second.val.map StreamProof.byte).foldl (step limit budget) left)

theorem chunks {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (after : Std.U64)
    (valid : after.val ≤ xs.length) (limit budget : Nat) (ended : Bool) :
    let ring := withSplit s cut
    let start := core.cmp.impls.OrdU64.max after s.start
    ∃ stop first second prev, ring.retained_start = ok s.start ∧ ring.offset = ok stop ∧
      stop.val = xs.length ∧ ring.read_slices start stop = ok (some (first, second)) ∧
      ring.byte_before start = ok prev ∧
      first.val ++ second.val = xs.drop start.val ∧
      live (StreamProof.history xs ms) c.val after.val limit budget ended =
        reply after.val start.val stop.val
          (scan prev (start.val > after.val) first second limit budget ended) := by
  obtain ⟨_, st, stop⟩ := byteCursors r
  rw [checkedMk fits] at stop
  let e := UScalar.ofNatCore xs.length fits
  have ev : e.val = xs.length := UScalar.ofNatCore_val_eq fits
  let start := core.cmp.impls.OrdU64.max after s.start
  have sv : start.val = max after.val (xs.length - c.val) := by simp [start, st]
  have read := readSlices r fits cut start e
  rw [ite_eq_right (by omega)] at read
  obtain ⟨a, b, read, join, _⟩ := read
  rw [List.take_of_length_le (by rw [List.length_drop]; omega)] at join
  have before := byteBefore r cut start (by omega) (by omega)
  have whole : (a.val.map StreamProof.byte ++ b.val.map StreamProof.byte) =
      (xs.map StreamProof.byte).drop start.val := by rw [← List.map_append, join, List.map_drop]
  refine ⟨e, a, b, _, rfl, stop, ev, read, before, join, ?_⟩
  simp only [live, StreamProof.history, List.length_map, ite_eq_right (Nat.not_lt_of_ge valid),
    ← sv, ← whole, V2.Tail.split, scan, previous, List.getElem?_map, ev]
  split <;> rfl

theorem filtered {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (p : text_filter.proto.message.TailParams)
    (valid : p.after.val ≤ xs.length) (frame : Std.U64) (ended : Bool)
    (positive : 0 < (p.max_bytes.map UScalar.val).getD V2.tailMaxBytes)
    (width : (p.max_bytes.map UScalar.val).getD V2.tailMaxBytes ≤ Std.Usize.max) :
    let ring := withSplit s cut
    let start := core.cmp.impls.OrdU64.max p.after s.start
    ∃ limit budget maxBytes stop first second prev,
      text_filter.limit p frame = ok (.Ok (limit, budget)) ∧
      entry.proto.limits.cap limit = ok maxBytes ∧
      ring.retained_start = ok s.start ∧ ring.offset = ok stop ∧
      ring.read_slices start stop = ok (some (first, second)) ∧ ring.byte_before start = ok prev ∧
      let observed := scan prev (start.val > p.after.val) first second maxBytes.val budget.val ended
      ∃ count : Std.Usize, count.val = observed.consumed ∧ ∀ f : text_filter.Filter,
        TailCaller.View (text_filter.live p stop s.start { f with out := observed.text }
          ⟨count, observed.unfinished⟩)
          (page p.after.val (p.max_bytes.map UScalar.val) (V2.cap frame.val Std.Usize.max - 4096)
            (.inr (StreamProof.history xs ms, c.val, ended))) := by
  have request := TailCaller.requested p frame
  dsimp only at request
  rw [ite_eq_right (Nat.ne_of_gt positive)] at request
  obtain ⟨limit, budget, requested, chosen, paid⟩ := request
  obtain ⟨maxBytes, cap, raw⟩ := markerCap limit
  rw [chosen, min_eq_left width] at raw
  obtain ⟨stop, a, b, prev, retained, total, size, read, before, input, view⟩ :=
    chunks r fits cut p.after valid maxBytes.val budget.val ended
  let start := core.cmp.impls.OrdU64.max p.after s.start
  let observed := scan prev (start.val > p.after.val) a b maxBytes.val budget.val ended
  have consumed : observed.consumed ≤ xs.length - start.val := by
    have count := (bounds (prev.map StreamProof.byte) (start.val > p.after.val)
      (a.val.map StreamProof.byte ++ b.val.map StreamProof.byte) maxBytes.val budget.val ended).2.1
    rw [V2.Tail.split, ← List.map_append, input, List.length_map, List.length_drop] at count
    exact count
  have st : start.val = max p.after.val s.start.val := by simp [start]
  have first := (byteCursors r).2.1
  have capacity : c.val ≤ Std.Usize.max := by scalar_tac
  have narrow : UScalar.inBounds .Usize observed.consumed := by scalar_tac
  let count := UScalar.ofNatCore _ narrow
  have nv : count.val = observed.consumed := UScalar.ofNatCore_val_eq narrow
  have room : UScalar.inBounds .U64 (max p.after.val s.start.val + count.val) := by
    unfold UScalar.inBounds at fits ⊢
    omega
  refine ⟨limit,budget,maxBytes,stop,a,b,prev,requested,cap,retained,total,read,before,count,nv,?_⟩
  intro f
  have result := TailCaller.livePage p stop s.start { f with out := observed.text }
    ⟨count, observed.unfinished⟩ room
  dsimp only [page]
  rw [ite_eq_right (Nat.ne_of_gt positive), ← raw, ← paid, view]
  rw [ite_eq_right (by omega)] at result
  simpa only [nv, ← st] using result

theorem scanByte (v : vt.Vt) (b : Std.U8) :
    ∃ feed state, v.feed b = ok (feed, state) ∧
      (Wait.phase v).step (Wait.byte b) = (Wait.text feed, Wait.phase state) ∧
      (feed = .Escape ↔ v = .Ground ∧ b.val = 27) := by
  refine ⟨_, _, Wait.vtFeed v b, Wait.phaseStep v b, ?_⟩
  cases v <;> simp [Wait.afterEscape, Wait.afterIntermediate] <;>
    split_ifs <;> simp_all

private def ascii (xs : List Std.U8) := String.ofList (xs.map (fun b => Char.ofNat b.val))

private theorem oneByte (b : Std.U8) (hb : safe b) :
    V2.Json.charBytes (Char.ofNat b.val) = 1 := by
  have small : ∀ i : Fin 127, 32 ≤ i.val → i.val ≠ 34 → i.val ≠ 92 →
      V2.Json.charBytes (Char.ofNat i.val) = 1 := by decide +kernel
  simp [safe] at hb
  exact small ⟨b.val, by omega⟩ hb.1 hb.2.2.1 hb.2.2.2

private theorem plainFold (xs : List Std.U8) (good : xs.all safe)
    (previous : Option UInt8) (n : Nat) (value : String) (saved : Point)
    (limit budget : Nat)
    (room : n + xs.length ≤ limit) (fits : V2.Json.textBytes value + xs.length ≤ budget) :
    ∃ last, (xs.map Wait.byte).foldl (step limit budget)
      (.more ⟨⟨value, previous, false, []⟩, n, .ground, saved, none⟩) =
        .more ⟨⟨value ++ ascii xs, ((xs.getLast?).map Wait.byte).or previous, false, []⟩,
          n + xs.length, .ground, last, none⟩ := by
  induction xs generalizing previous n value saved with
  | nil => exact ⟨saved,by simp [ascii]⟩
  | cons b xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at good
    simp only [List.length_cons] at fits room
    obtain ⟨hb, rest⟩ := good
    have cost := oneByte b hb
    simp [safe] at hb
    have charge : V2.Json.textBytes (value.push (Char.ofNat b.val)) + xs.length ≤ budget := by
      simp only [String.push_eq_append, V2.Json.appendText]
      have size : V2.Json.textBytes (String.singleton (Char.ofNat b.val)) = 1 := by
        simp [V2.Json.textBytes, cost]
      omega
    have ne (m : Nat) (h : m < 32) : (Wait.byte b).toNat ≠ m := by rw [Wait.byteValue]; omega
    have lower : ¬ Wait.byte b < 32 := by simp [UInt8.lt_iff_toNat_lt, Wait.byteValue]; omega
    have upper : Wait.byte b < 127 := by simp [UInt8.lt_iff_toNat_lt, Wait.byteValue]; omega
    have diff (m : UInt8) (h : m.toNat < 32) : Wait.byte b ≠ m := mt (congrArg UInt8.toNat) (ne _ h)
    simp only [List.map_cons, List.foldl_cons]
    obtain ⟨last,next⟩ := ih rest (some (Wait.byte b)) (n + 1) _ ⟨value, n⟩ (by omega) charge
    simp [step, Scan.openGroup, V2.EscapeState.step, Wait.byteValue, show b.val ≠ 27 by omega,
      show ¬limit ≤ n by omega, Text.input, Text.start, diff 10 (by decide), diff 13 (by decide),
      diff 9 (by decide), lower, upper, show Wait.byte b ≠ 127 by intro h; rw [h] at upper; contradiction, Text.emit, offer,
      show V2.Json.textBytes (value.push (Char.ofNat b.val)) ≤ budget by omega,
      Scan.point]
    refine ⟨last,?_⟩
    rw [next]
    have output : ((List.getLast? (b :: xs)).map Wait.byte).or previous =
        (xs.getLast?.map Wait.byte).or (some (Wait.byte b)) := by
      cases xs with
      | nil => rfl
      | cons a tail =>
        cases h : (a :: tail).getLast? <;> simp [h]
        exact absurd (List.getLast?_eq_none_iff.mp h) (by simp)
    simp [ascii,output, String.ofList_cons, String.push_eq_append, String.append_assoc,
      -String.append_singleton, Nat.add_assoc, Nat.add_comm 1]

private theorem admitted (p : Filter) (bytes : Slice Std.U8) (used limit budget : Std.Usize)
    (good : bytes.val.all safe) (more : used.val < limit.val)
    (room : used.val + bytes.val.length ≤ limit.val)
    (fits : p.json.val + bytes.val.length ≤ budget.val) :
    ∃ n q, p.plain_window bytes used limit budget = ok (n,q) ∧ n.val = bytes.val.length ∧
      appended p q bytes.val := by
  have accepted : bytes.val.takeWhile safe = bytes.val := by
    suffices h : ∀ xs : List Std.U8, xs.all safe → xs.takeWhile safe = xs from h _ good
    intro xs h
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [h.1, ih h.2]
  have take : bytes.val.take (min (limit.val - used.val) (budget.val - p.json.val)) = bytes.val :=
    List.take_of_length_le (by omega)
  obtain ⟨n,q,call,len,changed,_⟩ := window p bytes used limit budget more (by omega)
  simp only [take, accepted] at len changed
  exact ⟨n,q,call,len,changed⟩

private theorem price (xs : List Std.U8) (good : xs.all safe) :
    V2.Json.textBytes (ascii xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at good
    have paid := ih good.2
    simp [V2.Json.textBytes, ascii, oneByte b good.1] at paid ⊢
    omega

theorem plainRun (prev : Option Std.U8) (bytes : Slice Std.U8) (good : bytes.val.all safe)
    (limit budget : Std.Usize) (ended : Bool) (pos : 0 < limit.val) (room : bytes.val.length ≤ limit.val)
    (fits : bytes.val.length ≤ budget.val) :
    ∃ p n q, Filter.new prev false = ok p ∧ p.plain_window bytes 0#usize limit budget = ok (n,q) ∧
      run (prev.map Wait.byte) false (bytes.val.map Wait.byte) limit.val budget.val ended =
        ⟨q.out, n.val, false⟩ ∧ n.val = bytes.val.length ∧ V2.Json.textBytes q.out = q.json.val := by
  obtain ⟨p, init, out, _, _, _, _, cost⟩ := fresh prev false
  obtain ⟨n,q,call,len,changed⟩ :=
    admitted p bytes 0#usize limit budget good (by simpa) (by simpa) (by omega)
  simp only [appended, out, String.empty_append, cost, Nat.zero_add] at changed
  obtain ⟨last,fold⟩ := plainFold bytes.val good (prev.map Wait.byte) 0 "" ⟨"", 0⟩ limit.val budget.val
    (by omega) (by simpa [V2.Json.textBytes])
  have projection : run (prev.map Wait.byte) false (bytes.val.map Wait.byte) limit.val budget.val ended =
      ⟨q.out, n.val, false⟩ := by
    unfold run initial
    rw [fold]
    simp [changed.1,len,ascii,settle,Scan.openGroup,Scan.point,Point.report]
  refine ⟨p,n,q,init,call,projection,len,?_⟩
  rw [changed.1, changed.2.1]
  exact price _ good

def Ready (p : Filter) : Prop := p.vt = .Ground ∧ p.utf8.val = [] ∧ p.skip_cut = false

def fast (p : Filter) (bytes : Slice Std.U8) (used limit budget : Std.Usize) :
    Result (Std.Usize × Filter) := do
  if bytes.val.isEmpty then ok (used,p)
  else
    let (n,q) ← p.plain_window bytes used limit budget
    let total ← used + n
    ok (total,q)

private theorem plainChunk (p : Filter) (bytes : Slice Std.U8) (used limit budget : Std.Usize)
    (good : bytes.val.all safe) (room : used.val + bytes.val.length ≤ limit.val)
    (fits : p.json.val + bytes.val.length ≤ budget.val) :
    ∃ n q, fast p bytes used limit budget = ok (n,q) ∧ n.val = used.val + bytes.val.length ∧
      q.out = p.out ++ ascii bytes.val ∧ q.json.val = p.json.val + bytes.val.length ∧
        (Ready p → Ready q) := by
  by_cases empty : bytes.val = []
  · simp [fast, empty, ascii]
  have pos : 0 < bytes.val.length := List.length_pos_iff.mpr empty
  obtain ⟨k,q,step,count,changed⟩ := admitted p bytes used limit budget good (by omega) room fits
  obtain ⟨n,plus,len⟩ := checkedSum used k (show UScalar.inBounds .Usize (used.val + k.val) by scalar_tac) rfl
  refine ⟨n,q,?_,by omega, changed.1,changed.2.1,?_⟩
  · simp [fast, empty, step, plus]
  · obtain ⟨_,_,_,vt,utf8,skip⟩ := changed
    simp [Ready,vt,utf8,skip]

theorem plainPage {s c l xs ms} (r : Reachable c l xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (cut : Nat) (p : text_filter.proto.message.TailParams)
    (valid : p.after.val ≤ xs.length) (retained : s.start.val ≤ p.after.val)
    (good : (xs.drop p.after.val).all safe) (frame : Std.U64) (ended : Bool)
    (positive : 0 < (p.max_bytes.map UScalar.val).getD V2.tailMaxBytes)
    (width : (p.max_bytes.map UScalar.val).getD V2.tailMaxBytes ≤ Std.Usize.max)
    (room : xs.length - p.after.val ≤ (p.max_bytes.map UScalar.val).getD V2.tailMaxBytes)
    (allowed : xs.length - p.after.val ≤ V2.cap frame.val Std.Usize.max - 4096) :
    let ring := withSplit s cut
    ∃ limit budget cap stop a b prev init i mid n final,
      text_filter.limit p frame = ok (.Ok (limit, budget)) ∧ entry.proto.limits.cap limit = ok cap ∧
      ring.retained_start = ok s.start ∧ ring.offset = ok stop ∧
      ring.read_slices p.after stop = ok (some (a,b)) ∧ ring.byte_before p.after = ok prev ∧
      Filter.new prev false = ok init ∧ Ready init ∧
      fast init a 0#usize cap budget = ok (i,mid) ∧ Ready mid ∧
      fast mid b i cap budget = ok (n,final) ∧ n.val = xs.length - p.after.val ∧
      ∀ f : text_filter.Filter,
        TailCaller.View (text_filter.live p stop s.start { f with out := final.out } ⟨n,false⟩)
          (page p.after.val (p.max_bytes.map UScalar.val) (V2.cap frame.val Std.Usize.max - 4096)
            (.inr (StreamProof.history xs ms, c.val, ended))) := by
  have request := TailCaller.requested p frame
  dsimp only at request
  rw [ite_eq_right (Nat.ne_of_gt positive)] at request
  obtain ⟨limit,budget,requested,chosen,paid⟩ := request
  obtain ⟨cap,narrow,raw⟩ := markerCap limit
  rw [chosen, min_eq_left width] at raw
  obtain ⟨stop,a,b,prev,kept,total,size,read,before,input,view⟩ :=
    chunks r fits cut p.after valid cap.val budget.val ended
  have start : core.cmp.impls.OrdU64.max p.after s.start = p.after := by
    exact UScalar.eq_of_val_eq (by simp [Nat.max_eq_left retained])
  rw [start] at read before input view
  have len : a.val.length + b.val.length = xs.length - p.after.val := by
    rw [← List.length_append, input, List.length_drop]
  rw [← input] at good
  have both := good
  rw [List.all_append,Bool.and_eq_true] at both
  obtain ⟨left,right⟩ := both
  obtain ⟨init,new,out,vt,utf8,_,skip,zero⟩ := fresh prev false
  obtain ⟨i,mid,first,iv,part,cost,ready⟩ :=
    plainChunk init a 0#usize cap budget left (by simp; omega) (by omega)
  simp at iv
  obtain ⟨n,final,second,nv,text,_⟩ := plainChunk mid b i cap budget right (by omega) (by omega)
  have initialReady : Ready init := ⟨vt,utf8,skip⟩
  refine ⟨limit,budget,cap,stop,a,b,prev,init,i,mid,n,final,requested,narrow,kept,total,read,before,
    new,initialReady,first,ready initialReady,second,by omega,?_⟩
  have model : scan prev (p.after.val > p.after.val) a b cap.val budget.val ended = ⟨final.out,n.val,false⟩ := by
    obtain ⟨last,rawFold⟩ := plainFold (a.val ++ b.val) good (prev.map Wait.byte) 0 "" ⟨"",0⟩ cap.val budget.val
      (by simp; omega) (by simp [V2.Json.textBytes]; omega)
    have obs := congrArg (V2.Tail.settle cap.val budget.val ended) rawFold
    simpa [scan, initial, sameByte, settle, Scan.openGroup, Point.report, Scan.point, ascii, text, part, out, nv, iv] using obs
  intro f
  have result := TailCaller.livePage p stop s.start { f with out := final.out } ⟨n,false⟩
    (by simp only [Nat.max_eq_left retained]; unfold UScalar.inBounds at fits ⊢; omega)
  dsimp only [page]
  rw [ite_eq_right (Nat.ne_of_gt positive), ← raw, ← paid, view, model]
  rw [ite_eq_right (by omega), Nat.max_eq_left retained] at result
  exact result
def front (bytes : List Std.U8) (split : Nat) : List Std.U8 :=
  if split = 0 then bytes else bytes.take split

theorem burst (p : Filter) (ready : Ready p) (n limit budget : Std.Usize)
    (more : n.val < limit.val) (paid : p.json.val = V2.Json.textBytes p.out)
    (fits : p.json.val ≤ budget.val) (input : List Std.U8) (split : Nat)
    (slice : Slice Std.U8) (atFront : slice.val = front input split) (saved : Point) :
    ∃ k q total last, p.plain_window slice n limit budget = ok (k,q) ∧
      n + k = ok total ∧ total.val = n.val + k.val ∧ k.val ≤ (front input split).length ∧
      k.val ≤ input.length ∧ (∃ rest, q.out = p.out ++ rest) ∧ Ready q ∧ q.json.val = V2.Json.textBytes q.out ∧
      q.json.val ≤ budget.val ∧
      (((input.take k.val).map Wait.byte).foldl (step limit.val budget.val)
        (.more ⟨⟨p.out,p.previous.map Wait.byte,false,[]⟩,n.val,.ground,saved,none⟩)) =
      .more ⟨⟨q.out,q.previous.map Wait.byte,false,[]⟩,total.val,.ground,last,none⟩ := by
  obtain ⟨k,q,call,size,changed,room,within⟩ := window p slice n limit budget more fits
  let prefixBytes := slice.val.take (min (limit.val - n.val) (budget.val - p.json.val))
  let batch := prefixBytes.takeWhile safe
  have right : batch <+: slice.val :=
    (List.takeWhile_prefix (l := prefixBytes) safe).trans (List.take_prefix ..)
  have kept : batch <+: input := by
    apply right.trans
    rw [atFront]
    unfold front
    split
    · exact List.prefix_refl _
    · exact List.take_prefix ..
  have good : batch.all safe := List.all_eq_true.mpr (fun b hb => List.all_eq_true.mp
    (List.all_takeWhile (l := prefixBytes) (p := safe)) b hb)
  have len : k.val = batch.length := size
  have take : input.take k.val = batch := by rw [len, ← List.prefix_iff_eq_take.mp kept]
  obtain ⟨total,plus,totalLen⟩ := checkedSum n k (show UScalar.inBounds .Usize (n.val + k.val) by scalar_tac) rfl
  change appended p q batch at changed
  obtain ⟨out,cost,prev,vt,buf,cut⟩ := changed
  have view : q.out = p.out ++ ascii batch := out
  have value : q.json.val = V2.Json.textBytes q.out := by
    rw [cost,view,V2.Json.appendText,price _ good,paid]
  obtain ⟨last,fold⟩ := plainFold batch good (p.previous.map Wait.byte) n.val p.out saved limit.val budget.val
    (by omega) (by omega)
  refine ⟨k,q,total,last,call,plus,totalLen,by rw [←atFront,len]; exact right.length_le,
    by rw [len]; exact kept.length_le,⟨_,view⟩,by simp [Ready,vt,buf,cut,ready.1,ready.2.1,ready.2.2],value,within,?_⟩
  rw [take,fold,view,totalLen,len,prev]
  cases batch.getLast? <;> rfl

end Tail
