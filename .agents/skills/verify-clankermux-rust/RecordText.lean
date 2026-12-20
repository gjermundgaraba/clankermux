import TailStream
import Record
import V2.Recorded

open Aeneas Aeneas.Std Result logcheck logcheck.proto.message

namespace Record

def filterInput (i : read.Input) : V2.Log.FilterInput :=
  ⟨i.previous.map Follow.byte, i.data.val.map Follow.byte, i.cut, i.max.val, i.budget.val, i.complete⟩

def filterText (r : read.proto.Recorded) : V2.Recorded :=
  let page := r.tail
  let filtered := V2.Recorded.filter (filterInput page.text)
  ⟨Follow.status r.exit, r.offset.val,
    ⟨filtered.text, page.start_offset.val, page.next_offset.val, page.complete, page.truncated⟩⟩

def Rendered (result : Reply read.proto.Recorded) (spec : Except V2.ErrorCode V2.Recorded) : Prop :=
  match spec with
  | .error code => Rejects result code
  | .ok expected => ∃ r, result = ok (.Ok r) ∧ filterText r = expected

def charge (maxFrame : Std.U64) : Nat := V2.cap maxFrame.val Std.Usize.max - 4096

theorem selectedText {exit w r frame} (ok : Selected (exit,w) frame r) :
    filterInput r.tail.text = w.input (charge frame) ∧
    filterText r = ⟨exit,w.nextOffset,
      ⟨(V2.Recorded.filter (w.input (charge frame))).text,w.startOffset,w.nextOffset,true,w.truncated⟩⟩ := by
  obtain ⟨e, stamp, start, stop, cut, complete, prev, bytes, skip, final, maxBytes, space⟩ := ok
  have input : filterInput r.tail.text = w.input (charge frame) := by
    unfold filterInput
    rw [prev, bytes, skip, final, maxBytes, space]
    rfl
  exact ⟨input, by simp [filterText, input, e, stamp, start, stop, cut, complete]⟩

theorem composed {selected : V2.Recorded.Selection} {frame consumed result}
    (source : Conforms frame result (V2.Log.finishRecord selected consumed))
    (ran : ∀ e w, selected = .ok (e,w) →
      consumed = (V2.Recorded.filter (w.input (charge frame))).consumed) :
    Rendered result (V2.Recorded.render (charge frame) selected) := by
  rcases selected with code | ⟨e,w⟩
  · exact source
  have count := ran e w rfl
  by_cases h : consumed = w.bytes.length
  · rw [(V2.Log.fullWindow e w consumed).mpr h] at source
    obtain ⟨r, returned, sel⟩ := source
    simp [V2.Recorded.filter, V2.Log.Window.input] at count
    rw [count] at h
    simp [V2.Recorded.render, V2.Tail.record, h, Except.bind, Bind.bind, pure, Except.pure, Rendered]
    exact ⟨r, returned, (selectedText sel).2⟩
  · rw [V2.Recorded.short (by simpa [V2.Recorded.consumed, ← count] using h)]
    simpa [V2.Log.finishRecord, Except.bind, h, Conforms, Rendered] using source

theorem recordText (m : Option log.Marker) (path : std.path.Path) (frame : Std.U64)
    (p : proto.message.RecordParams) (bound : p.session.toByteArray.size ≤ Std.U32.max) (ran : read.Ran)
    (filtered : ∀ e w, V2.Log.record (Follow.marker m) (Follow.file path)
        p.after.val (p.max_bytes.map UScalar.val) = .ok (e,w) →
      ran.consumed.val = (V2.Recorded.filter (w.input (charge frame))).consumed) :
    Rendered (read.record (Follow.registry p.session m path frame) p ran)
      (V2.Recorded.record (Follow.marker m) (Follow.file path) p.after.val
        (p.max_bytes.map UScalar.val) (charge frame)) :=
  composed (selection m path frame p bound ran) filtered

theorem filterCount (m : Option log.Marker) (path : std.path.Path) (frame : Std.U64)
    (p : proto.message.RecordParams) (bound : p.session.toByteArray.size ≤ Std.U32.max) :
    let selected := V2.Log.record (Follow.marker m) (Follow.file path) p.after.val
      (p.max_bytes.map UScalar.val)
    ∃ ran : read.Ran, ran.consumed.val = V2.Recorded.consumed (charge frame) selected ∧
      Rendered (read.record (Follow.registry p.session m path frame) p ran)
        (V2.Recorded.render (charge frame) selected) := by
  intro selected
  have size : V2.Recorded.consumed (charge frame) selected ≤ Std.Usize.max :=
    (V2.Recorded.countBound _ _ _ _ _).trans (by unfold V2.tailMaxBytes; scalar_tac)
  have fit : UScalar.inBounds .Usize (V2.Recorded.consumed (charge frame) selected) := by scalar_tac
  let n := UScalar.ofNatCore (ty := .Usize) _ fit
  have count : n.val = V2.Recorded.consumed (charge frame) selected := UScalar.ofNatCore_val_eq fit
  refine ⟨⟨n⟩, count, recordText m path frame p bound ⟨n⟩ ?_⟩
  intro e w ok
  change selected = .ok (e,w) at ok
  rw [ok] at count
  exact count

theorem selectedPlain {e w r frame} (ok : Selected (e, w) frame r)
    (good : r.tail.text.data.val.all Tail.safe) (pos : 0 < w.bytes.length)
    (room : w.bytes.length ≤ charge frame) :
    let i := r.tail.text
    ∃ p n q, entry.read.Filter.new i.previous i.cut = Result.ok p ∧
      p.plain_window i.data.deref 0#usize i.max i.budget = Result.ok (n, q) ∧
      n.val = w.bytes.length ∧ V2.Recorded.filter (w.input (charge frame)) = ⟨q.out, n.val, false⟩ ∧
      (filterText r).tail.text = q.out ∧ V2.Json.textBytes q.out = q.json.val := by
  intro i
  have projected : filterInput i = w.input (charge frame) := (selectedText ok).1
  have args := congrArg (fun j => (j.skipPartial, j.maxBytes, j.budget, j.final)) projected
  simp [filterInput, V2.Log.Window.input] at args
  obtain ⟨cut, maxLen, budget, done⟩ := args
  have width := congrArg (fun j => j.bytes.length) projected
  simp [filterInput, V2.Log.Window.input] at width
  obtain ⟨p, n, q, start, run, model, len, cost⟩ :=
    Tail.plainRun i.previous i.data.deref (by simpa [alloc.vec.Vec.deref] using good)
      i.max i.budget true (by omega) (by simp [alloc.vec.Vec.deref]; omega)
      (by simp [alloc.vec.Vec.deref]; omega)
  have byte : Follow.byte = Wait.byte := by
    funext b
    exact UInt8.toNat_inj.mp (by rw [Wait.byteValue]; rfl)
  have eq : V2.Recorded.filter (filterInput i) = ⟨q.out, n.val, false⟩ := by
    simpa [V2.Recorded.filter, filterInput, cut, done, byte, alloc.vec.Vec.deref] using model
  exact ⟨p, n, q, cut ▸ start, run, len.trans (by simpa [alloc.vec.Vec.deref] using width), projected ▸ eq, congrArg V2.Tail.Ran.text eq, cost⟩

def Plain (w : V2.Log.Window) : Prop :=
  0 < w.bytes.length ∧ w.bytes.all fun b =>
    32 ≤ b.toNat && b.toNat ≤ 126 && b.toNat != 34 && b.toNat != 92

theorem recordPlain (m : Option log.Marker) (path : std.path.Path) (frame : Std.U64)
    (p : proto.message.RecordParams) (bound : p.session.toByteArray.size ≤ Std.U32.max)
    {e w} (window : V2.Log.record (Follow.marker m) (Follow.file path)
      p.after.val (p.max_bytes.map UScalar.val) = .ok (e,w))
    (good : Plain w) (room : w.bytes.length ≤ charge frame) :
    ∃ r init n q, read.record (Follow.registry p.session m path frame) p ⟨n⟩ = ok (.Ok r) ∧
      let i := r.tail.text
      filterInput i = w.input (charge frame) ∧
      entry.read.Filter.new i.previous i.cut = ok init ∧
      init.plain_window i.data.deref 0#usize i.max i.budget = ok (n,q) ∧
      n.val = w.bytes.length ∧
      filterText r = ⟨e,w.nextOffset,⟨q.out,w.startOffset,w.nextOffset,true,w.truncated⟩⟩ ∧
      V2.Recorded.record (Follow.marker m) (Follow.file path) p.after.val
        (p.max_bytes.map UScalar.val) (charge frame) = .ok (filterText r) ∧
      V2.Json.textBytes q.out = q.json.val := by
  have cap : charge frame ≤ Std.Usize.max :=
    (Nat.sub_le _ _).trans (Nat.min_le_right _ _)
  have fits : UScalar.inBounds .Usize w.bytes.length := by scalar_tac
  let count := UScalar.ofNatCore (ty := .Usize) _ fits
  have size : count.val = w.bytes.length := UScalar.ofNatCore_val_eq fits
  have checked := selection m path frame p bound ⟨count⟩
  rw [window,(V2.Log.fullWindow e w count.val).mpr size] at checked
  obtain ⟨r,call,selected⟩ := checked
  have ⟨input,ret⟩ := selectedText selected
  have bytes : r.tail.text.data.val.map Follow.byte = w.bytes :=
    congrArg V2.Log.FilterInput.bytes input
  have ascii : r.tail.text.data.val.all Tail.safe := by
    have h := good.2
    rw [← bytes, List.all_map] at h
    exact h
  obtain ⟨init,n,q,created,ran,len,model,_,cost⟩ := selectedPlain selected ascii good.1 room
  have same : count = n := UScalar.eq_of_val_eq (size.trans len.symm)
  rw [same] at call
  rw [model] at ret
  refine ⟨r,init,n,q,call,input,created,ran,len,ret,?_,cost⟩
  simp only [V2.Recorded.filter, V2.Log.Window.input] at model
  simp [V2.Recorded.record, window, V2.Recorded.render, V2.Tail.record, ret,
    model, len, Except.bind, Bind.bind, pure, Except.pure]

end Record
