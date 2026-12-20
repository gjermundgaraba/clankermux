module
@[expose] public section

namespace V2.OutputLog

inductive Read where
  | failedReady
  | wouldBlock
  | interrupted
  | fault
  | eio
  | eof
  | data (first : UInt8) (rest : List UInt8) (fits : rest.length < 65536)

structure Poll where
  elapsedNs : Option Nat
  source : Read
  written : Bool

inductive Effect where
  | write (bytes : List UInt8) (accepted : Bool)
  | output (handle : Nat) (bytes : List UInt8)
  | emit
  | yield
  | flush (accepted : Bool)
  deriving DecidableEq, Repr

structure Drain where
  raw : List UInt8
  log : Bool
  budget : Nat
  effects : List Effect
  deriving DecidableEq, Repr

def start (logged : Bool) : Drain := ⟨[], logged, 0, []⟩

def chunk (s : Drain) (terminal : Option Nat) (bytes : List UInt8) (written : Bool) : Drain :=
  let writing := s.log && written
  let effects := if s.log then s.effects ++ [.write bytes written] else s.effects
  let effects := match terminal with
    | none => effects
    | some handle => effects ++ [.output handle bytes, .emit]
  let total := s.budget + bytes.length
  let raw := s.raw ++ bytes
  if writing then ⟨raw, true, s.budget, effects⟩
  else if total ≥ 262144 then ⟨raw, false, 0, effects ++ [.yield]⟩
  else ⟨raw, false, total, effects⟩

inductive Step where
  | stop (incomplete : Bool)
  | more (next : Drain)

def step (s : Drain) (terminal : Option Nat) (managed : Bool) (p : Poll) : Step :=
  if managed && p.elapsedNs.any (· ≥ 500000000) then .stop true
  else match p.source with
    | .failedReady | .fault => .stop true
    | .eof => .stop false
    | .eio => .stop terminal.isNone
    | .wouldBlock | .interrupted => .more s
    | .data b rest _ => .more (chunk s terminal (b :: rest) p.written)

structure End where
  raw : List UInt8
  effects : List Effect
  incomplete : Bool
  deriving DecidableEq, Repr

def finish (s : Drain) (failed flushed : Bool) : End :=
  if s.log then ⟨s.raw, s.effects ++ [.flush flushed], failed || !flushed⟩
  else ⟨s.raw, s.effects, true⟩

def scan (terminal : Option Nat) (managed flushed : Bool) (s : Drain) : List Poll → Option End
  | [] => none
  | p :: ps =>
    match step s terminal managed p with
    | .stop failed => some (finish s failed flushed)
    | .more next => scan terminal managed flushed next ps

theorem deadline (s : Drain) (terminal : Option Nat) (flushed : Bool) (p : Poll) (ps : List Poll)
    (ready : p.elapsedNs.any (· ≥ 500000000)) :
    scan terminal true flushed s (p :: ps) = some (finish s true flushed) := by
  simp [scan, step, ready]

theorem failedWrite (s : Drain) (terminal : Option Nat) (bytes : List UInt8) :
    let next := chunk s terminal bytes false
    next.raw = s.raw ++ bytes ∧ next.log = false := by
  simp [chunk]
  split <;> simp

theorem chunkRaw (s : Drain) (terminal : Option Nat) (bytes : List UInt8) (written : Bool) :
    (chunk s terminal bytes written).raw = s.raw ++ bytes := by
  simp [chunk]
  split <;> first | rfl | (split <;> rfl)

theorem prefixLength (s : Drain) (terminal : Option Nat) (managed flushed : Bool)
    (ps : List Poll) (e : End) (run : scan terminal managed flushed s ps = some e) :
    s.raw.length ≤ e.raw.length := by
  induction ps generalizing s with
  | nil => simp [scan] at run
  | cons p ps ih =>
    rw [scan] at run
    cases h : step s terminal managed p with
    | stop failed =>
      simp [h] at run
      subst e
      simp [finish]
      split <;> simp
    | more next =>
      simp [h] at run
      refine Nat.le_trans ?_ (ih next run)
      unfold step at h
      split at h
      · contradiction
      cases source : p.source <;> simp [source] at h <;> subst next <;> simp [chunkRaw]

def output : Effect → Option (List UInt8)
  | .output _ bytes => some bytes
  | _ => none

def outputBytes (effects : List Effect) := (effects.filterMap output).flatten

private def Covers (terminal : Option Nat) (s : Drain) :=
  outputBytes s.effects = if terminal.isSome then s.raw else []

private theorem append (xs ys : List Effect) :
    outputBytes (xs ++ ys) = outputBytes xs ++ outputBytes ys := by
  simp [outputBytes]

private theorem coversChunk (s : Drain) (terminal : Option Nat) (written : Bool) (bytes : List UInt8)
    (h : Covers terminal s) : Covers terminal (chunk s terminal bytes written) := by
  cases terminal <;> cases live : s.log <;> cases written <;>
    simp [Covers, chunk, live, append] at h ⊢ <;>
    (try split) <;> simp only [append, h] <;> simp [outputBytes, List.filterMap_cons, output]

theorem outputRaw (terminal : Option Nat) (managed logged flushed : Bool) (ps : List Poll) (e : End)
    (run : scan terminal managed flushed (start logged) ps = some e) :
    outputBytes e.effects = if terminal.isSome then e.raw else [] := by
  have covered : Covers terminal (start logged) := by simp [Covers, start, outputBytes]
  generalize start logged = s at run covered
  induction ps generalizing s with
  | nil => simp [scan] at run
  | cons p ps ih =>
    rw [scan] at run
    cases h : step s terminal managed p with
    | stop failed =>
      simp [h] at run
      subst e
      cases live : s.log <;>
        simpa [finish, live, outputBytes, List.filterMap_cons, output] using (show outputBytes s.effects = _ from covered)
    | more next =>
      simp [h] at run
      apply ih next run
      unfold step at h
      split at h
      · contradiction
      cases source : p.source <;> simp [source] at h <;> subst next
      · exact covered
      · exact covered
      · exact coversChunk _ _ _ _ covered

def Targets (terminal : Option Nat) (effects : List Effect) : Prop :=
  ∀ handle bytes, Effect.output handle bytes ∈ effects → terminal = some handle

theorem targets (terminal : Option Nat) (managed logged flushed : Bool) (ps : List Poll) (e : End)
    (run : scan terminal managed flushed (start logged) ps = some e) :
    Targets terminal e.effects := by
  have initial : Targets terminal (start logged).effects := by simp [Targets, start]
  generalize start logged = s at run initial
  induction ps generalizing s with
  | nil => simp [scan] at run
  | cons p ps ih =>
    rw [scan] at run
    cases h : step s terminal managed p with
    | stop failed =>
      rw [h] at run
      cases run
      cases live : s.log <;> simpa [Targets, finish, live] using initial
    | more next =>
      rw [h] at run
      refine ih next run ?_
      unfold step at h
      split at h
      · contradiction
      cases source : p.source <;> simp [source] at h <;> subst next
      · exact initial
      · exact initial
      · cases terminal <;> cases live : s.log <;> cases p.written <;>
          simp [Targets, chunk, live] at initial ⊢ <;> (try split) <;> simp_all <;> grind

end V2.OutputLog
