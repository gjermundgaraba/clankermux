import V2.ClientReply
import V2.Stream

namespace V2.Client

inductive Work where
  | write (bytes : List UInt8)
  | resize (cols rows cellWidth cellHeight : Nat)
  deriving DecidableEq

inductive TurnStatus where
  | desync
  | missing
  | failed
  | applied
  deriving DecidableEq

structure Turn where
  cursor : Cursor
  operation : Option Work
  status : TurnStatus
  deriving DecidableEq

def accept (start : Cursor) (event : StreamEvent) (terminal resized : Bool) : Turn :=
  match event with
  | .output offset bytes =>
    if offset != start.offset then ⟨start,none,.desync⟩
    else if !terminal then ⟨start,none,.missing⟩
    else ⟨⟨offset + bytes.length,start.marker⟩,some (.write bytes),.applied⟩
  | .marker m =>
    if m.offset != start.offset || m.seq != start.marker + 1 then ⟨start,none,.desync⟩
    else
      let after : Cursor := ⟨start.offset,m.seq⟩
      match m.kind with
      | .exited _ => ⟨after,none,.applied⟩
      | .resized cols rows =>
        if terminal then ⟨after,some (.resize cols rows 0 0),if resized then .applied else .failed⟩
        else ⟨after,none,.applied⟩

theorem follows (limit : Nat) (start final : Cursor) (event : StreamEvent)
    (aligned : track limit start [event] = some final) :
    (accept start event true true).cursor = final ∧
      (accept start event true true).status = .applied := by
  cases event with
  | output off bytes =>
    simp [track] at aligned
    obtain ⟨⟨rfl,_,_⟩,rfl⟩ := aligned
    simp [accept]
  | marker m =>
    simp [track] at aligned
    obtain ⟨⟨offset,seq⟩,rfl⟩ := aligned
    cases tag : m.kind <;> simp [accept,offset,seq,tag]

theorem failedResize (start : Cursor) (cols rows : Nat) :
    accept start (.marker ⟨start.marker + 1,start.offset,.resized cols rows⟩) true false =
      ⟨⟨start.offset,start.marker + 1⟩,some (.resize cols rows 0 0),.failed⟩ := by
  simp [accept]

end V2.Client
