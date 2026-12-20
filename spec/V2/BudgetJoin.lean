import V2.PagesBudget
import V2.PageJson
import V2.ControlJson

namespace V2.Pages

open Payload

theorem listPayload (codec : Codec) (p : Page) (id : Int) :
    (replyObject id (pageObject codec p)).compact = payload codec p id none := by
  obtain ⟨xs, _ | next⟩ := p <;>
    simp only [replyObject, pageObject, pageFields, payload, joined, Json.compact, continuation, cursors,
      Option.toList_none, Option.toList_some, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc] <;> rfl

theorem subscriptionPayload (codec : Codec) (p : Page) (id : Int) (c : Journal.Cut) :
    (replyObject id (subscribedObject codec c (.inl p))).compact =
      payload codec p id (some (c.oldest,c.latest)) := by
  obtain ⟨xs, _ | next⟩ := p <;>
    simp only [replyObject, subscribedObject, pageFields, payload, joined, Json.compact, continuation,
      cursors, Option.toList_none, Option.toList_some, List.map_cons, List.map_nil, List.map_map,
      List.cons_append, List.nil_append, Function.comp_def, String.intercalate_cons_cons,
      String.intercalate_singleton, String.append_assoc] <;> rfl

end V2.Pages
