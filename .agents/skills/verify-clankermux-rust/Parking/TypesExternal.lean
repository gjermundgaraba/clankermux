module
public import Shutdown.Types
public import Inspect.Types
@[expose] public section

structure tokio.time.instant.Instant where
  ceiling : Nat
  tick : Nat

abbrev parking.std.path.PathBuf := List String
