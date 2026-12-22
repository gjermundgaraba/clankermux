import ScopedBatch
import OpeningExample
import Joined

open Aeneas Aeneas.Std Result
open OpenProof OpenProof.Example
open ScopedEntry

namespace ScopedFixture

abbrev ring := 4194304#usize
abbrev slots := 1024#usize
abbrev budget := 65536#usize

abbrev key := Carrier.Example.session
def token := "2f617fc2-c83f-47cd-a693-78a42918c482"
def header := "interact:" ++ key
def opening : entry.proto.message.Open := ⟨key, false, none, none, none⟩

def page (s : entry.stream.Stream) : entry.pages.Live := ⟨none, ⟨80#u16,24#u16,"","/"⟩, s⟩

def image (s : entry.stream.Stream) (e : Option entry.proto.message.Exit) : entry.pages.Session :=
  { Pages.Example.parked key with
    argv := .from ["/bin/sh"] (by simp; scalar_tac)
    text_limit := 2048#usize
    body := .Live (page s)
    exit := e
    exited_at := e.map (fun _ => "later") }

theorem valid {s xs ms} (r : Reachable ring slots xs ms s)
    (fits : UScalar.inBounds .U64 xs.length) (e : Option entry.proto.message.Exit) :
    Pages.Valid (image s e) := by
  constructor
  · change 0 ≤ Std.U32.max; exact Nat.zero_le _
  · change 1 ≤ Std.U32.max; scalar_tac
  · intro l body
    cases entry.pages.Body.Live.inj body
    change s.ring.items.length ≤ _
    simp only [(historyBytes r).2.2, List.length_drop]
    have room : ring.val ≤ Std.Usize.max := by scalar_tac
    omega
  · change (Pages.coords (.Live (page s))).offset ≤ _
    rw [Pages.history (l := page s) r]
    change xs.length ≤ Std.U64.max; scalar_tac

def access := gate.Access.Interact (some key)

def Authorized : Prop :=
  V2.Carrier.uuid key ∧ V2.Carrier.uuid token ∧ key ≠ token ∧
  ∃ (hv : header.toByteArray.size ≤ Std.U32.max) (hw : "interact".toByteArray.size ≤ Std.U32.max),
    gate.proxy (some (.Ok (toStr header hv))) none
      (some (toStr "interact" hw, toStr key Carrier.Example.sessionBound)) (.Ok key) = ok (.Ok access) ∧
    gate.callback (.Ok access) () none = ok (.Ok (), some access)

theorem proxy : Authorized := by
  have hv : header.toByteArray.size ≤ Std.U32.max := by change 45 ≤ Std.U32.max; scalar_tac
  have hw : "interact".toByteArray.size ≤ Std.U32.max := by change 8 ≤ Std.U32.max; scalar_tac
  have split : V2.Carrier.parts header = some ("interact", key) := by decide +kernel
  have valid : V2.Carrier.uuid key := Carrier.Example.shape.2.1
  have accessView : V2.Carrier.proxy [some header] = some (.interact (some key)) := by
    simp [V2.Carrier.proxy, V2.Carrier.parse, split, valid, V2.Carrier.mode]
  have incoming := Carrier.scope header "interact" key hv hw Carrier.Example.sessionBound split (.Ok key)
    (by simp [valid]) (by intro s h; cases h; exact Carrier.Example.sessionBound)
  rw [accessView] at incoming
  obtain ⟨_, called, rfl, callback⟩ := incoming
  exact ⟨valid, by decide +kernel, by decide +kernel, hv, hw, called, callback⟩

def Welcome (site : Site) : Prop :=
  Authorized ∧
  ∃ d c w,
    _root_.proto.limits.Limits.Insts.CoreDefaultDefault.default = ok d ∧
    gate.Connection.start access ⟨⟨"2", Rendezvous.fromWire d⟩, token⟩ = ok c ∧
    gate.Connection.impl.hello c (Rendezvous.rawInput (some (V2.Payload.helloObject (Rendezvous.hello peer))))
      (.Ok peer) (toStr "vt" (by change 2 ≤ Std.U32.max; scalar_tac)) = ok (.Ok (.Welcome, 0#u32, w), site.conn) ∧
    Rendezvous.project w = V2.Connection.welcome (.interact (some key)) (Rendezvous.server c "vt")

structure Endpoint (site : Site) (target : Target) (n : Nat) : Prop where
  hello : Welcome site
  limits : Rendezvous.limits site.conn.registry.config.limits = V2.Limits.defaults
  incarnation : site.inc = token
  channel : site.ch = 7#u32
  ready : ScopedEntry.Ready site opening target n

theorem connection {s e} (valid : Pages.Valid (image s e)) {n id} (claimed : RegistryIds.After n id) :
    ∃ site, Endpoint site ⟨image s e, valid⟩ n ∧ site.id = id := by
  obtain ⟨d, c, defaults, start, _, _, empty, same, bounds, _⟩ :=
    Rendezvous.startDefaults access "2" token
  obtain ⟨_, first, _, _, registryEq, _⟩ :=
    Rendezvous.initial access ⟨⟨"2", Rendezvous.fromWire d⟩, token⟩
  cases ok_injective (start.symm.trans first)
  have small : Admission.small (Admission.authority c.access).scope := by
    rw [same]
    change ∀ x ∈ some key, x.toByteArray.size ≤ Std.U32.max
    intro x eq
    cases Option.some.inj eq
    exact Carrier.Example.sessionBound
  have vt : "vt".toByteArray.size ≤ Std.U32.max := by change 2 ≤ Std.U32.max; scalar_tac
  let site : Site := ⟨{c with hello := some peer}, small, peer, rfl, "vt", vt,
    by intro x h; cases Option.some.inj h; exact vt, id, 7#u32, some ⟨image s e, valid⟩⟩
  obtain ⟨w, call, view⟩ := (Rendezvous.welcome c peer rfl "vt" vt small).2
  rw [same] at view
  have hello : Welcome site := ⟨proxy, _, _, _, defaults, start, call, view⟩
  have inc : site.inc = token := by simp [Site.inc, site, registryEq]
  let registry : entry.pages.Registry := { Pages.Example.standard with
    config := ⟨site.registry.config.limits⟩
    state := ⟨.from [(key, .Standalone (image s e))] (by simp; scalar_tac)⟩ }
  have keys : Keyed registry := by
    intro pair h value live
    simp [registry] at h
    subst pair
    cases Option.some.inj live
    rfl
  refine ⟨site, ⟨hello, bounds, inc, rfl, ⟨⟨_, keys, rfl⟩, rfl,
    ?_, ?_, rfl, ?_, rfl, rfl, claimed, ?_, ?_, ?_⟩⟩, rfl⟩
  · simp [Slots.state, previous, site, empty, V2.Opening.slot]
  · simp [Site.ctx, site, same, Admission.authority, access, opening]
  · have cap := congrArg V2.Limits.attachments bounds
    change c.registry.config.limits.attachments.val = 16 at cap
    change 0 < c.registry.config.limits.attachments.val
    omega
  · change 0 < Std.Usize.max; scalar_tac
  · change 3 ≤ Std.U32.max; scalar_tac
  · change 1 ≤ Std.U32.max; scalar_tac

end ScopedFixture
