import Fields.Funs
import Size
import V2.Payload

open Aeneas Aeneas.Std proto.message

namespace Payload

open Sizing (report)

def viewport (v : Viewport) : entry.proto.message.Viewport :=
  ⟨⟨v.size.cols, v.size.rows, v.size.cell_width, v.size.cell_height⟩, v.intent, v.profile⟩

def profileFields (p : entry.proto.message.Profile) : V2.Json :=
  .obj (p.fg.toList.map (fun s => ("fg", .str s)) ++
    p.bg.toList.map (fun s => ("bg", .str s)) ++
    p.cursor.toList.map (fun s => ("cursor", .str s)) ++
    p.scheme.toList.map fun s => ("scheme", .str (match s with
      | .Light => "light"
      | .Dark => "dark")))

theorem profileProjection (p : entry.proto.message.Profile) :
    let model := Sizing.profile p
    model.fg = p.fg ∧ model.bg = p.bg ∧ model.cursor = p.cursor ∧
    model.scheme = p.scheme.map (fun s => match s with | .Light => .light | .Dark => .dark) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem profileJson (p : entry.proto.message.Profile) :
    V2.Payload.profileObject (Sizing.profile p) = profileFields p := by
  rcases p with ⟨_, _, _, _ | _ | _⟩ <;> rfl

def fields (w : ViewportWire) : V2.Json :=
  .obj ([("cols", .int w.cols.val), ("rows", .int w.rows.val)] ++
    w.cell_width.toList.map (fun n => ("cell_width", .int n.val)) ++
    w.cell_height.toList.map (fun n => ("cell_height", .int n.val)) ++
    w.profile.toList.map (fun p => ("profile", profileFields p)) ++
    w.intent.toList.map fun i => ("intent", .str (match i with
      | .Follow => "follow"
      | .Claim => "claim")))

open Viewport.Insts.CoreConvertFromViewportWire renaming «from» → unpack
open ViewportWire.Insts.CoreConvertFromViewport renaming «from» → flatten

theorem read (w : ViewportWire) :
    ∃ v, unpack w = .ok v ∧ V2.Payload.viewportObject (report (viewport v)) (v.intent.map Sizing.intent) = fields w := by
  rcases w with ⟨_, _, x, y, p, _ | _ | _⟩
  all_goals simp only [fields, ← profileJson]
  all_goals cases x <;> cases y <;> cases p <;> exact ⟨_, rfl, rfl⟩

theorem check (w : ViewportWire) :
    ∃ v, unpack w = .ok v ∧ V2.Payload.viewportObject (report (viewport v)) (v.intent.map Sizing.intent) = fields w ∧
      entry.size.check_size (viewport v).size =
        .ok (Sizing.validation (V2.Size.valid ⟨w.cols.val, w.rows.val⟩)) := by
  obtain ⟨v, decoded, same⟩ := read w
  refine ⟨v, decoded, same, ?_⟩
  simp [unpack] at decoded
  subst v
  exact Sizing.checkSize _

theorem write (v : Viewport) :
    ∃ w, flatten v = .ok w ∧ fields w = V2.Payload.viewportObject (report (viewport v)) (v.intent.map Sizing.intent) := by
  rcases v with ⟨⟨_, _, x, y⟩, _ | _ | _, p⟩
  all_goals simp only [fields, ← profileJson]
  all_goals cases x <;> cases y <;> cases p <;> exact ⟨_, rfl, rfl⟩

theorem sends (v : Viewport) :
    ∃ w, flatten v = .ok w ∧ V2.Payload.viewport.accepts .send (fields w) := by
  obtain ⟨w, hw, eq⟩ := write v
  refine ⟨w, hw, ?_⟩
  rw [eq]
  apply V2.Payload.viewportShape
  · exact v.size.cols.bv.isLt
  · exact v.size.rows.bv.isLt
  all_goals
    simp only [report, viewport, Option.mem_def, Option.map_eq_some_iff]
    rintro _ ⟨x, _, rfl⟩
    exact x.bv.isLt

theorem roundTrip (v : Viewport) (w : ViewportWire) :
    (flatten v >>= unpack) = .ok v ∧ (unpack w >>= flatten) = .ok w :=
  by simp [flatten, unpack]

theorem witness :
    let p := some (entry.proto.message.Profile.mk none (some "#102030") none (some .Dark))
    let w := ViewportWire.mk 81#u16 24#u16 (some 9#u32) (some 19#u32) p (some .Claim)
    let v := Viewport.mk ⟨81#u16, 24#u16, some 9#u32, some 19#u32⟩ (some .Claim) p
    unpack w = .ok v ∧ flatten v = .ok w ∧
      report (viewport v) = ⟨⟨81,24⟩, some 9, some 19, some ⟨none, some "#102030", none, some .dark⟩⟩ :=
  ⟨rfl, rfl, rfl⟩

theorem checkCases :
    let w := fun cols => ViewportWire.mk cols 24#u16 (some 9#u32) (some 19#u32) none (some .Follow)
    (∃ v, unpack (w 81#u16) = .ok v ∧ entry.size.check_size (viewport v).size = .ok (.Ok ())) ∧
    (∃ v msg, unpack (w 0#u16) = .ok v ∧
      entry.size.check_size (viewport v).size = .ok (.Err (.InvalidRequest, msg))) := by
  intro w
  obtain ⟨a, ha, _, ea⟩ := check (w 81#u16)
  obtain ⟨b, hb, _, eb⟩ := check (w 0#u16)
  exact ⟨⟨a, ha, ea⟩, ⟨b, "", hb, eb⟩⟩

open entry.proto.message (SizeInfo SizePolicy)

theorem defaultSize (d : V2.Size.Dimensions) :
    ∃ s, SizeInfo.Insts.CoreDefaultDefault.default = .ok s ∧
      Sizing.policy s.policy = (V2.Size.start d).policy ∧
      s.owner.map UScalar.val = (V2.Size.start d).owner := by
  refine ⟨⟨.Latest, none⟩, ?_, rfl, rfl⟩
  simp [SizeInfo.Insts.CoreDefaultDefault.default, SizePolicy.Insts.CoreDefaultDefault.default,
    entry.core.option.Option.Insts.CoreDefaultDefault.default]

end Payload
