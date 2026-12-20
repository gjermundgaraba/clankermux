import V2.Queries
import Query.Funs
import InputProof

open Aeneas Aeneas.Std Result query V2.Queries
namespace QueryProof

def rgb (c : Rgb) : Color := ⟨UInt8.ofBitVec c.r.bv, UInt8.ofBitVec c.g.bv, UInt8.ofBitVec c.b.bv⟩

def kind : ColorKind → Kind
  | .Foreground => .foreground
  | .Background => .background
  | .Cursor => .cursor

def scheme : ColorScheme → V2.Size.Scheme
  | .Light => .light
  | .Dark => .dark

theorem fields (c : Rgb) (k : ColorKind) :
    (rgb c).red.toBitVec = c.r.bv ∧ (rgb c).green.toBitVec = c.g.bv ∧
    (rgb c).blue.toBitVec = c.b.bv ∧ (kind k).ctorIdx = k.ctorIdx ∧
    scheme .Light = .light ∧ scheme .Dark = .dark := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem defaults (k : ColorKind) :
    ∃ c, default_color k = ok c ∧ rgb c = fallback (kind k) := by
  cases k <;> exact ⟨_,rfl,rfl⟩

theorem report (e : Effects) :
    let s := e.size
    Effects.impl.size e = ok (some s,e) ∧
    ∃ raw, query.report s = ok raw ∧ raw.columns = s.cols ∧ raw.rows = s.rows ∧
      ⟨raw.columns.val,raw.rows.val,raw.cell_width.val,raw.cell_height.val⟩ =
        size s.cols.val s.rows.val (s.cell_width.map (·.val)) (s.cell_height.map (·.val)) := by
  intro s
  refine ⟨rfl,?_⟩
  cases hw : s.cell_width <;> cases hh : s.cell_height <;>
    simp [query.report,hw,hh,core.option.Option.map_or,query.get,
      query.report.closure_1.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerU32.call_once,
      query.report.closure.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerU32.call_once,size]

def tag : V2.Size.Scheme → Std.I32
  | .light => 0#i32
  | .dark => 1#i32

theorem raw (c : ColorScheme) : c.raw = ok (tag (scheme c)) := by
  cases c <;> simp [ColorScheme.raw,scheme,tag,ghostty_vt_sys.bindings.GHOSTTY_COLOR_SCHEME_LIGHT,
    ghostty_vt_sys.bindings.GHOSTTY_COLOR_SCHEME_DARK]

def output (encoder : Encoder) (s : V2.Size.Scheme) :=
  encoder (tag s) 32#usize (Std.Array.repeat 32#usize 0#u8) 0#usize

theorem encoded (k : ColorScheme) (encoder : Encoder)
    (room : (output encoder (scheme k)).2.val ≤ 32) :
    let (buf,n) := output encoder (scheme k)
    ∃ v, color_scheme_report k encoder = ok v ∧ v.val = buf.val.take n.val := by
  rcases given : output encoder (scheme k) with ⟨buf,n⟩
  rw [given] at room
  have h : n.val ≤ buf.to_slice.length := by simpa using room
  obtain ⟨s,index,contents,_⟩ := specResult
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ buf.to_slice h)
  obtain ⟨v,copy,same⟩ := specResult
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by intros; rfl))
  refine ⟨v,?_,by simp at contents; rw [same] at contents; exact contents⟩
  have count : Slice.len (Std.Array.repeat 32#usize 0#u8).to_slice = 32#usize := rfl
  unfold output at given
  simp only [color_scheme_report,raw,bind_ok,lift,count,encode,given,Std.Array.index_SliceIndexRangeToUsizeSlice]
  simp [index,copy]

theorem selected (e : Effects) (dark : Shades)
    (observed : ∀ c, dark c.r c.g c.b = belowHalf (rgb c)) :
    ∃ s, e.color_scheme dark = ok (s,e) ∧
      s.map scheme = choose belowHalf (e.scheme.map scheme) (e.bg.map rgb) := by
  cases supplied : e.scheme with
  | some s =>
    exact ⟨some s, by simp [Effects.color_scheme,Effects.scheme_answer,core.option.Option.or_else,supplied],rfl⟩
  | none =>
    cases bg : e.bg with
    | none =>
      refine ⟨none,?_,rfl⟩
      simp [Effects.color_scheme,Effects.scheme_answer,supplied,core.option.Option.or_else,
        Effects.scheme_answer.closure.Insts.CoreOpsFunctionFnOnceTupleOptionColorScheme.call_once,
        core.option.Option.map,bg]
    | some c =>
      cases q : belowHalf (rgb c) <;>
        simp [Effects.color_scheme,Effects.scheme_answer,supplied,core.option.Option.or_else,
          Effects.scheme_answer.closure.Insts.CoreOpsFunctionFnOnceTupleOptionColorScheme.call_once,
          Effects.scheme_answer.closure.closure.Insts.CoreOpsFunctionFnOnceTupleRgbColorScheme.call_once,
          core.option.Option.map,bg,Shades.below,observed c,choose,q,scheme]

theorem append (e : Effects) (bytes : Slice Std.U8)
    (room : e.pty_output.val.length + bytes.val.length ≤ Std.Usize.max) :
    ∃ v, e.write_pty bytes = ok {e with pty_output := v} ∧ v.val = e.pty_output.val ++ bytes.val := by
  simp [Effects.write_pty,alloc.vec.Vec.extend_from_slice,room,cloneBytes]

def taken (e : Effects) := { e with pty_output := .new _, changed := false, notices := .new _ }

theorem parked (seen : Observed) :
    Session.flush_effects ⟨.Parked⟩ seen = ok (⟨.Parked⟩,seen) := by rfl

attribute [local simp] alloc.vec.Vec.Insts.CoreDefaultDefault.default core.default.DefaultBool.default

def done (o : Observed) (p : Port) (bytes : InputProof.Bytes) (r : Posted) : Observed :=
  ⟨o.calls ++ [(p,bytes,none,r)],match r with | .Ok _ => o.dropped | .Err (_,m) => some m⟩

theorem quiet (e : Effects) (p : Port) (o : Observed) (empty : e.pty_output.val = []) :
    Session.flush_effects ⟨.Live ⟨e,p⟩⟩ o = ok (⟨.Live ⟨taken e,p⟩⟩,o) ∧
    ∀ accept, flush (InputProof.octets e.pty_output) (InputProof.endpoint p) accept = none := by
  simp [Session.flush_effects,Terminal.handler_mut,core.mem.take,alloc.vec.Vec.is_empty,
    empty,InputProof.octets,flush]
  rfl

theorem offered (e : Effects) (p : Port) (o : Observed) (pending : e.pty_output.val ≠ [])
    (accept : V2.Input.UnitData → Nat → Bool)
    (sent : ∀ pty, p.pty = some pty → InputProof.observed pty.input.tx accept) :
    ∃ r, Session.flush_effects ⟨.Live ⟨e,p⟩⟩ o = ok (⟨.Live ⟨taken e,p⟩⟩,done o p e.pty_output r) ∧
      InputProof.result true r = flush (InputProof.octets e.pty_output) (InputProof.endpoint p) accept := by
  obtain ⟨r,run,same⟩ := InputProof.bridge p e.pty_output none accept sent
  refine ⟨r,?_,?_⟩
  · rcases r with _ | ⟨_,_⟩ <;> simp [Session.flush_effects,Terminal.handler_mut,core.mem.take,alloc.vec.Vec.is_empty,
      pending,Live.push_input,run,taken,done]
  · rw [same]
    simp [flush,InputProof.octets,pending,InputProof.data]

theorem callbacks (e : Effects) (bytes : Slice Std.U8) (p : Port) (o : Observed)
    (room : e.pty_output.val.length + bytes.val.length ≤ Std.Usize.max)
    (accept : V2.Input.UnitData → Nat → Bool)
    (sent : ∀ pty, p.pty = some pty → InputProof.observed pty.input.tx accept) :
    let batch := (e.pty_output.val ++ bytes.val).map (fun x => UInt8.ofBitVec x.bv)
    ∃ v next, e.write_pty bytes = ok {e with pty_output := v} ∧
      v.val = e.pty_output.val ++ bytes.val ∧
      Session.flush_effects ⟨.Live ⟨{e with pty_output := v},p⟩⟩ o =
        ok (⟨.Live ⟨taken e,p⟩⟩,next) ∧
      match flush batch (InputProof.endpoint p) accept with
      | none => next = o
      | some verdict => ∃ r, next = done o p v r ∧ InputProof.result true r = some verdict := by
  intro batch
  obtain ⟨v,write,values⟩ := append e bytes room
  have eq : batch = InputProof.octets v := by simp [batch,InputProof.octets,values]
  by_cases nil : v.val = []
  · have silent := quiet {e with pty_output := v} p o nil
    refine ⟨v,o,write,values,silent.1,?_⟩
    rw [eq, silent.2 accept]
  · obtain ⟨r,run,same⟩ := offered {e with pty_output := v} p o nil accept sent
    refine ⟨v,done o p v r,write,values,run,?_⟩
    rw [eq]
    cases q : flush (InputProof.octets v) (InputProof.endpoint p) accept with
    | none => simp [flush,InputProof.octets,nil] at q
    | some verdict => exact ⟨r,rfl,same.trans q⟩

end QueryProof
