import ConsumerProof
import RefreshExample

open Aeneas Aeneas.Std Result consumer
open V2.Refresh
open Pages.Example

namespace ConsumerProof.Example

def pair : V2.Pages.Registry :=
  [("a", .standalone (Pages.listed (parked "a"))), ("c", .standalone (Pages.listed (parked "c")))]

theorem removed (encode : Publication.Encoder)
    (room : (encode .Event 0#u32 ⟨1#u64, .SessionRemoved "a"⟩).val.length ≤ 1048576) :
    let firstPage := V2.Pages.list (fun _ => 1) 1 100 pair none
    let first := subscription "live" ⟨1, 0⟩ (.inl firstPage)
    let event := change ⟨1, .sessionRemoved "a"⟩
    let second := listed (some "a") ⟨1, 1⟩
      (V2.Pages.list (fun _ => 1) 1 100 pair.tail (some "a"))
    let trace := [Step.event event, .list second]
    let bytes := encode .Event 0#u32 ⟨1#u64, .SessionRemoved "a"⟩
    ∃ state ws w out,
      Refresh.Watching Refresh.Example.registry 0 [bytes] state ws w (.subscribe first :: trace) ∧
      Receives (catalog pair) (replace none first) trace (catalog pair.tail) out ∧
      complete (catalog pair.tail) out.sessions ∧ out.cursor = ⟨"live", state.seq.val⟩ ∧
      out.sessions "a" = none ∧ out.sessions "c" = some (Pages.listed (parked "c")) ∧
      (firstPage.sessions ++ second.sessions).map V2.Session.id = ["a", "c"] := by
  intro firstPage first event second trace bytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, watch⟩ :=
    Refresh.Example.late encode room
  have sorted : V2.Pages.Ordered pair := by
    constructor
    · change [("a", _), ("c", _)].Pairwise _
      simp
    · intro row mem item eq
      simp [pair] at mem
      rcases mem with rfl | rfl <;> cases eq <;> rfl
  have rest : V2.Pages.Ordered pair.tail := by
    constructor
    · exact List.pairwise_cons.mp sorted.keys |>.2
    · intro row mem; exact sorted.matchesKey _ (List.mem_of_mem_tail mem)
  have keys : mutate (catalog pair) event.mutation = catalog pair.tail := by
    funext id
    change (id ≠ "a" ∧ id ∈ ["a", "c"]) = (id ∈ ["c"])
    simp; grind
  let out := load (publish (replace none first) event) second
  have run : Receives (catalog pair) (replace none first) trace (catalog pair.tail) out := by
    apply Receives.change
    rw [keys]
    exact Receives.page rest (by decide) rfl .nil
  obtain ⟨all, cursor⟩ := watching (size := fun _ => 1) (n := 1) (budget := 100)
    (cut := ⟨1, 0⟩) (steps := trace) watch sorted (by decide) run rfl
  exact ⟨_, _, _, out, watch, run, all, cursor, rfl, rfl, rfl⟩

def viewer : entry.journal.Writer := ⟨7#u64, ⟨[], 0⟩, ⟨[], 0⟩⟩

theorem foreign :
    let r : entry.journal.Registry := ⟨⟨sample.config.limits⟩, "H"⟩
    let prior : Journal.Subscribers := .from [] (by simp)
    let unused : entry.proto.message.Page := ⟨alloc.vec.Vec.new _, none⟩
    ∃ s params o l action p rows,
      entry.journal.init = ok s ∧
      ask ⟨⟨"H"⟩⟩ (some 92#u64) (some "G") = ok params ∧
      Journal.serves r s [] viewer 9#i64 ⟨params.after, params.incarnation⟩ false unused prior o l .gap ∧
      start (received (Journal.replyFor o l unused .gap)) = ok action ∧ fetch action = .list none ∧
      entry.pages.Registry.page_of sample sample.state none = ok p ∧
      consumer.append (alloc.vec.Vec.new _) ⟨p.sessions, p.next⟩ = ok (rows, some ⟨some "a"⟩) ∧
      rows.val.map Pages.project = [Pages.listed (parked "a")] := by
  intro r prior unused
  obtain ⟨s, init, valid⟩ := Journal.initial r.config.limits
  obtain ⟨params, o, l, call, oldest, latest, served, accepted⟩ :=
    dispatch (r := r) valid (by simp; scalar_tac) viewer 9#i64 prior (by simp [prior]; scalar_tac)
      unused (some 92#u64) (some "G")
  obtain ⟨action, run, selected⟩ := accepted (by decide)
  have first : Pages.model (fun _ => 1) sample none = ⟨[Pages.listed (parked "a")], some "a"⟩ := by
    have count : min sample.config.limits.page.val Std.Usize.max = 3 := by
      change min 3 Std.Usize.max = 3; scalar_tac
    have limit : min sample.config.limits.max_frame.val Std.Usize.max = 4098 := by
      change min 4098 Std.Usize.max = 4098; scalar_tac
    rw [Pages.model, count, limit]; rfl
  obtain ⟨p, rows, more, listed, appended, _, items, next⟩ :=
    follow Pages.Example.ready ⟨1, 0⟩ (alloc.vec.Vec.new _) (by simp [first]; scalar_tac)
  refine ⟨s, params, o, l, action, p, rows, init, call, served, run, ?_, listed, ?_, ?_⟩
  · exact Option.some.inj selected.symm
  · have key : more = some ⟨some "a"⟩ := by
      rw [first] at next
      cases more with
      | none => contradiction
      | some m =>
        cases m
        simp [V2.Refresh.next, V2.Refresh.listed] at next ⊢
        exact next
    rw [key] at appended
    exact appended
  · simpa [first, V2.Refresh.next, V2.Refresh.listed] using items

end ConsumerProof.Example
