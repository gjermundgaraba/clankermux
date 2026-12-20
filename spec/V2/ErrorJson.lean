import V2.ControlJson

namespace V2.Payload

def errorObject (id : Option Int) (code : ErrorCode) (message : String) : Json :=
  .obj (id.toList.map (fun i => ("id", .int i)) ++
    [("code", .str code.name), ("message", .str message)])

def errorId? : Option Json → Option (Option Int)
  | none | some .null => some none
  | some v => v.i64?.map some

theorem noErrorId (code : ErrorCode) (message : String) :
    (errorObject none code message).field? "id" = none ∧
      errorId? (some .null) = errorId? none ∧ errorId? none = some none := by
  simp [errorObject, Json.field?, List.lookup, errorId?]

theorem errorId (id : Int) (code : ErrorCode) (message : String)
    (lo : -(2^63) ≤ id) (hi : id < 2^63) :
    errorId? ((errorObject (some id) code message).field? "id") = some (some id) := by
  simp [errorObject, Json.field?, List.lookup, errorId?, Json.i64?]
  exact ⟨lo, hi⟩

end V2.Payload