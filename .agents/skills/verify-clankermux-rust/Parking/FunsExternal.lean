module
public import Library
public import Parking.Types
@[expose] public section
open Aeneas Aeneas.Std Result tokio.time.instant

abbrev parking.core.num.error.TryFromIntError := parking.core.num.error.IntErrorKind

namespace tokio.time.instant.Instant.Insts

def CoreCmpPartialEqInstant.eq (x y : Instant) : Result Bool :=
  ok (x.tick == y.tick)

def CoreCmpPartialOrdInstant.partial_cmp (x y : Instant) : Result (Option Ordering) :=
  ok (some (compare x.tick y.tick))

def CoreCmpOrd.cmp (x y : Instant) : Result Ordering :=
  ok (compare x.tick y.tick)

def CoreOpsArithAddDurationInstant.add (x : Instant) (d : core.time.Duration) : Result Instant :=
  if x.tick + d ≤ x.ceiling then ok {x with tick := x.tick + d} else fail .panic

end tokio.time.instant.Instant.Insts

def parking.std.path.PathBuf.Insts.CoreCloneClone.clone (p : List String) := ok p
