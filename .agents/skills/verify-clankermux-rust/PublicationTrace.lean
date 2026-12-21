import Publication

open Aeneas Aeneas.Std Result entry entry.journal.publication
open Journal (Frame Subscribers)

namespace Publication.Trace

abbrev Offer := Slots runner.Entry × proto.message.Event

def run (r : journal.Registry) (encode : Encoder) (s : journal.State) (ws : Subscribers) :
    List Offer → Result (List Receipt × journal.State × Subscribers)
  | [] => ok ([], s, ws)
  | (m, e) :: rest => do
    let (receipt, t, next) ← publish r m encode s ws e
    let (receipts, last, remaining) ← run r encode t next rest
    ok (receipt.toList ++ receipts, last, remaining)

def Fits (r : journal.Registry) (encode : Encoder) (latest : Nat) : List Offer → Prop
  | [] => True
  | (m, e) :: rest =>
    if V2.Publication.allow (visible m) (project e) then
      latest < Std.U64.max ∧
      (∀ n : Std.U64, n.val = latest + 1 →
        2 * r.config.limits.max_frame.val + (encode .Event 0#u32 ⟨n, e⟩).val.length ≤ Std.Usize.max) ∧
      Fits r encode (latest + 1) rest
    else Fits r encode latest rest

def numbered (p : Receipt) : V2.Publication.Numbered :=
  ⟨p.envelope.seq.val, project p.envelope.event⟩

def frame (encode : Encoder) (p : Receipt) := encode .Event 0#u32 p.envelope

def FanOut (encode : Encoder) (ws : List journal.Writer) :
    List Receipt → List journal.Writer → Prop
  | [], remaining => remaining = ws
  | p :: rest, remaining =>
    let b := frame encode p
    p.attempts = ws.map (sent b) ∧
    FanOut encode ((V2.Publication.survivors accepts ws).map (sent b)) rest remaining

private theorem rejected (r : journal.Registry) (encode : Encoder) (s : journal.State)
    (ws : Subscribers) (m : Slots runner.Entry) (e : proto.message.Event)
    (blocked : V2.Publication.allow (visible m) (project e) = false) :
    publish r m encode s ws e = ok (none, s, ws) := by
  cases e <;> simp [project, V2.Publication.allow, Pages.project] at blocked
  exact suppress r m encode ws _ blocked

theorem refineTrace {r : journal.Registry} {xs d s} (valid : Journal.Valid r.config.limits xs d s)
    (encode : Encoder) (ws : Subscribers) (offers : List Offer)
    (cap : 2 * r.config.limits.max_frame.val ≤ Std.U64.max)
    (slots : r.config.limits.events.val < Std.Usize.max)
    (room : Fits r encode xs.length offers) :
    ∃ receipts t next k,
      run r encode s ws offers = ok (receipts, t, next) ∧
      receipts.map numbered = V2.Publication.publications xs.length
        (offers.map fun p => (visible p.1, project p.2)) ∧
      Journal.Valid r.config.limits (xs ++ receipts.map (frame encode)) k t ∧
      FanOut encode ws.val receipts next.val := by
  induction offers generalizing xs d s ws with
  | nil => exact ⟨[], s, ws, d, rfl, rfl, by simpa using valid, rfl⟩
  | cons p rest ih =>
    obtain ⟨m, e⟩ := p
    cases allowed : V2.Publication.allow (visible m) (project e) with
    | false =>
      simp only [Fits, allowed, Bool.false_eq_true, ↓reduceIte] at room
      obtain ⟨receipts, t, next, k, tailRun, numbers, kept, writers⟩ := ih valid ws room
      refine ⟨receipts, t, next, k, ?_, ?_, kept, writers⟩
      · simp [run, rejected r encode s ws m e allowed, tailRun]
      · simp [V2.Publication.publications, V2.Publication.offer, allowed, numbers]
    | true =>
      simp only [Fits, allowed, ↓reduceIte] at room
      obtain ⟨bound, size, more⟩ := room
      obtain ⟨n, hn, t, k, next, headRun, updated, _, survivors⟩ :=
        commit valid m encode ws e allowed bound cap slots size
      obtain ⟨receipts, last, remaining, dropped, tailRun, numbers, kept, writers⟩ :=
        ih updated next (by simpa using more)
      let head : Receipt := ⟨⟨n, e⟩, ws.val.map (sent (encode .Event 0#u32 ⟨n, e⟩))⟩
      refine ⟨head :: receipts, last, remaining, dropped, ?_, ?_, ?_, ?_⟩
      · simp [run, headRun, tailRun, head]
      · simp [V2.Publication.publications, V2.Publication.offer, allowed, numbers, numbered, head, hn]
      · simpa [frame, head] using kept
      · rw [survivors] at writers
        exact ⟨rfl, writers⟩

open Journal.Example

theorem lateExit (snapshot : proto.message.Session) :
    let gone : Slots runner.Entry := fun _ => none
    let offers : List Offer := [(gone, .SessionRemoved snapshot.id), (gone, .SessionChanged snapshot),
      (gone, .SessionExited snapshot)]
    let empty : Subscribers := .from [] (by simp)
    let encode : Encoder := fun _ _ _ => pair
    ∃ s receipts t next, journal.init = ok s ∧
      run registry encode s empty offers = ok (receipts, t, next) ∧
      receipts.map numbered =
        [⟨1, .sessionRemoved snapshot.id⟩, ⟨2, .sessionExited (Pages.project snapshot)⟩] := by
  intro gone offers empty encode
  obtain ⟨s, init, valid⟩ := Journal.initial registry.config.limits
  have room : Fits registry encode 0 offers := by
    simp [offers, Fits, gone, project, visible, terminal, V2.Publication.allow, encode, pair, registry]
    refine ⟨?_, fun _ _ => ?_, ?_, fun _ _ => ?_⟩ <;> scalar_tac
  obtain ⟨receipts, t, next, _, ran, numbers, _⟩ := refineTrace (r := registry) valid encode empty offers
    (by simp [registry]; scalar_tac) (by simp [registry]; scalar_tac) room
  exact ⟨s, receipts, t, next, init, ran, numbers⟩

end Publication.Trace
