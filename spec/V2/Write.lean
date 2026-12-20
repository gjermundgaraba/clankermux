namespace V2.Input

inductive Step where
  | refused | closed | blocked | failed | wrote (n : Nat)
  deriving DecidableEq, Repr

inductive Run (bytes : List UInt8) : Nat → List Step → List (List UInt8) → Bool → Prop where
  | complete : Run bytes bytes.length [] [] true
  | stopped {n s} (left : n < bytes.length) (stop : s = .refused ∨ s = .closed) :
      Run bytes n [s] [] false
  | rejected {n s} (left : n < bytes.length) (rejected : s = .failed ∨ s = .wrote 0) :
      Run bytes n [s] [bytes.drop n] false
  | blocked {n ss writes completed} (left : n < bytes.length)
      (retry : Run bytes n ss writes completed) :
      Run bytes n (.blocked :: ss) (bytes.drop n :: writes) completed
  | progress {n k ss writes completed} (positive : 0 < k) (fits : n + k ≤ bytes.length)
      (next : Run bytes (n + k) ss writes completed) :
      Run bytes n (.wrote k :: ss) (bytes.drop n :: writes) completed

def accepted : Step → Nat
  | .wrote n => n
  | _ => 0

theorem total {bytes n ss writes} (finished : Run bytes n ss writes true) :
    n + (ss.map accepted).sum = bytes.length := by
  generalize complete : true = b at finished
  induction finished with
  | complete => simp
  | stopped | rejected => contradiction
  | blocked _ _ ih => simp [accepted, ih complete]
  | progress _ _ _ ih => simpa [accepted, Nat.add_assoc] using ih complete

theorem bound {bytes n ss writes finished} (run : Run bytes n ss writes finished) :
    writes.length ≤ ss.length := by
  induction run <;> simp_all

structure Receipt where
  bytes : List UInt8
  ready : List Step
  ack : Option Nat

inductive Served : List Receipt → List (List UInt8) → List (Option Nat) → Prop where
  | empty : Served [] [] []
  | failure {r : Receipt} {writes} (stop : Run r.bytes 0 r.ready writes false) : Served [r] writes []
  | next {r : Receipt} {rs writes rest acks} (success : Run r.bytes 0 r.ready writes true)
      (more : Served rs rest acks) : Served (r :: rs) (writes ++ rest) (r.ack :: acks)

end V2.Input
