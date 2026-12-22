import KeyScanProof
import OuterProof
import V2.KeyUnits
open Aeneas Aeneas.Std Result outer
open V2.Client V2.Client.KeyScan V2.Client.Outer

namespace KeyScanProof

def asScan : key_scan.KeySpan → vt.Scan
  | .Plain n => .Plain n
  | .Sequence n => .Sequence n
  | .Incomplete => .Incomplete

noncomputable def sensor (shape : List Std.U8 → Option vt.Shape) (time : Nat → Nat) :
    OuterProof.Source where
  scan bytes mode :=
    if h : bytes.length ≤ Std.Usize.max then
      asScan (classify (Slice.from bytes h) mode).choose
    else .Incomplete
  shape := shape
  time := time

abbrev ShapeOf := List Std.U8 → Option vt.Shape

def project (shape : ShapeOf) (bytes : V2.WireBytes) : Option Shape :=
  (shape (bytes.map (fun b => ⟨b⟩))).map OuterProof.signature

theorem sensorCall (shape : ShapeOf) (time : Nat → Nat) (s : Chunk) (mode : Bool) :
    ∃ part, key_scan.scan s mode = ok part ∧
      (sensor shape time).scan s.val mode = asScan part ∧
      view part = scan mode (s.val.map U8.bv) := by
  have called := (classify s mode).choose_spec
  exact ⟨_,called.1,by simp [sensor],called.2⟩

theorem scanned (shape : ShapeOf) (time : Nat → Nat) (s : Chunk) (mode : Bool)
    (i : Std.Usize) (within : i.val ≤ s.val.length) :
    ∃ units, OuterProof.Scanned (sensor shape time) s mode i units ∧
      Units (project shape) mode ((s.val.drop i.val).map U8.bv) units := by
  by_cases inside : i.val < s.val.length
  · have bound : (s.val.drop i.val).length ≤ Std.Usize.max := by simp;scalar_tac
    obtain ⟨part,_,call,same⟩ := sensorCall shape time (Slice.from _ bound) mode
    simp only [Slice.from_val] at call same
    have width : Width (s.val.drop i.val).length (view part) := by
      rw [same, List.drop_eq_getElem_cons inside, List.map_cons]
      simpa only [List.length_cons,List.length_map] using
        progress mode s.val[i.val].bv ((s.val.drop (i.val + 1)).map U8.bv)
    cases part with
    | Incomplete =>
      exact ⟨_,OuterProof.Scanned.tail _ inside call,Units.tail same.symm⟩
    | Plain n | Sequence n =>
      simp only [Width,view,List.length_drop] at width
      obtain ⟨j,_,next⟩ := checkedSum i n (by scalar_tac) rfl
      have le : j.val ≤ s.val.length := by omega
      obtain ⟨rest,later,parts⟩ := scanned shape time s mode j le
      rw [next,← List.drop_drop,List.map_drop] at parts
      first
      | refine ⟨_,OuterProof.Scanned.plain i n j rest inside call next le later,?_⟩
        simpa [OuterProof.segment] using Units.plain same.symm width.1 parts
      | refine ⟨_,OuterProof.Scanned.seq i n j rest inside call next le later,?_⟩
        simpa [OuterProof.segment,sensor,project,Function.comp_def] using Units.sequence same.symm parts
  · have done : i.val = s.val.length := by omega
    exact ⟨[],.finished i done,by simp [done]; exact .done⟩
termination_by s.val.length - i.val
decreasing_by all_goals simp only [Width,view] at width; omega

theorem filterInput (s : Expect) (data : Chunk) (shape : ShapeOf) (time : Nat → Nat) (now : Nat)
    (room : s.expected.items.length ≤ Std.Usize.max) :
    ∃ units bytes next,
      Units (project shape) (strings (live now (OuterProof.pending s))) (data.val.map U8.bv) units ∧
      Expect.filter s data (sensor shape time) now = ok (bytes,next) ∧
      next.passthrough = s.passthrough ∧
      (OuterProof.pending next,bytes.val.map U8.bv) =
        filter (live now (OuterProof.pending s)) [] units := by
  obtain ⟨units,trace,parts⟩ := scanned shape time data (strings (live now (OuterProof.pending s)))
    0#usize (by simp)
  by_cases bypass : live now (OuterProof.pending s) = []
  · obtain ⟨bytes,call,kept⟩ := OuterProof.bypass s data (sensor shape time) now bypass
    refine ⟨units,bytes,_,by simpa using parts,call,rfl,?_⟩
    rw [kept,(OuterProof.expire s now).2,bypass]
    have saved := conserve parts
    simp at saved
    simp [noPending,saved]
  obtain ⟨bytes,next,call,pass,result⟩ := OuterProof.sending s data (sensor shape time)
    now units room bypass trace
  exact ⟨units,bytes,next,by simpa using parts,call,pass,result⟩

theorem learned (s : Expect) (data : Chunk) (shape : ShapeOf) (time : Nat → Nat) :
    ∃ units next, Units (project shape) true (data.val.map U8.bv) units ∧
      Expect.write_pty s data (sensor shape time) = ok next ∧ next.passthrough = s.passthrough ∧
      OuterProof.pending next =
        if s.passthrough then remember time 0 (OuterProof.pending s) units else OuterProof.pending s := by
  obtain ⟨units,trace,parts⟩ := scanned shape time data true 0#usize (by simp)
  obtain ⟨next,call,pass,result⟩ := OuterProof.responses s data (sensor shape time) units (fun _ => trace)
  exact ⟨units,next,by simpa using parts,call,pass,result⟩

def cursorReport : Chunk :=
  Slice.from [27#u8,91#u8,49#u8,59#u8,50#u8,82#u8] (by scalar_tac)

theorem cursorAnswer (shape : ShapeOf) (now : Nat) (observed : Chunk)
    (complete : scan true (observed.val.map U8.bv) = .sequence observed.val.length)
    (learnedShape : project shape (observed.val.map U8.bv) = some (.csi none [] 82))
    (recognized : project shape (cursorReport.val.map U8.bv) = some (.csi none [] 82)) :
    let src := sensor shape (fun _ => now)
    ∃ armed, Expect.write_pty ⟨true,⟨[],0⟩⟩ observed src = ok armed ∧
      OuterProof.pending armed = [(.csi none [] 82,now)] ∧
      ∀ age, ∃ bytes next, Expect.filter armed cursorReport src (now + age) = ok (bytes,next) ∧
        OuterProof.pending next = [] ∧
        bytes.val.map U8.bv = if age < 2000000000 then [] else cursorReport.val.map U8.bv := by
  let bytes := cursorReport.val.map U8.bv
  have single (mode : Bool) : Units (project shape) mode bytes [⟨bytes,some (.csi none [] 82)⟩] := by
    have parsed : scan mode bytes = .sequence bytes.length := by
      cases mode <;> rfl
    simpa only [List.take_length,List.drop_length,recognized,bytes] using
      Units.sequence (shape := project shape) parsed (rest := []) (by rw [List.drop_length]; exact .done)
  obtain ⟨units,armed,parts,call,_,learn⟩ :=
    learned ⟨true,⟨[],0⟩⟩ observed shape (fun _ => now)
  have oneShape : Units (project shape) true (observed.val.map U8.bv)
      [⟨observed.val.map U8.bv, some (.csi none [] 82)⟩] := by
    rw [← List.length_map (f := U8.bv)] at complete
    simpa only [List.take_length,List.drop_length,learnedShape] using
      Units.sequence (shape := project shape) complete (rest := []) (by rw [List.drop_length]; exact .done)
  rw [unique parts oneShape] at learn
  have pending : OuterProof.pending armed = [(.csi none [] 82,now)] := learn
  have one : armed.expected.items.length = 1 := by simpa [OuterProof.pending] using congrArg List.length pending
  refine ⟨armed,call,pending,?_⟩
  intro age
  obtain ⟨units,out,next,parts,call,_,sent⟩ :=
    filterInput armed cursorReport shape (fun _ => now) (now + age) (by scalar_tac)
  rw [unique parts (single _),pending] at sent
  refine ⟨out,next,call,?_⟩
  by_cases early : age < 2000000000 <;>
    simpa [filter,live,consume,early,bytes] using sent

def engineReport : Chunk :=
  Slice.from [27#u8,91#u8,49#u8,48#u8,59#u8,53#u8,82#u8] (by scalar_tac)

def reports : ShapeOf := fun bytes =>
  if bytes = cursorReport.val ∨ bytes = engineReport.val then
    some (.Csi none (alloc.vec.Vec.new _) 82#u8)
  else none

theorem typedFirst :
    let src := sensor reports (fun _ => 0)
    ∃ armed swallowed spent forwarded final,
      Expect.write_pty ⟨true,⟨[],0⟩⟩ engineReport src = ok armed ∧
      Expect.filter armed cursorReport src 251000000 = ok (swallowed,spent) ∧
      swallowed.val = [] ∧ OuterProof.pending spent = [] ∧
      Expect.filter spent engineReport src 752000000 = ok (forwarded,final) ∧
      forwarded.val = engineReport.val := by
  obtain ⟨armed,call,_,atAge⟩ := cursorAnswer reports 0 engineReport rfl rfl rfl
  obtain ⟨swallowed,spent,early,empty,none⟩ := atAge 251000000
  obtain ⟨forwarded,late,same⟩ := OuterProof.bypass spent engineReport (sensor reports (fun _ => 0))
    752000000 (by rw [empty]; rfl)
  exact ⟨armed,swallowed,spent,forwarded,_,call,early,by simpa using none,empty,late,same⟩

end KeyScanProof
