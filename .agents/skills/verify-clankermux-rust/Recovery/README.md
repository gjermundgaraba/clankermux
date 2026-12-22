# Which generation survives restart?

Run [.agents/skills/verify-clankermux-rust/check.sh](../check.sh) from the repository root. The
[contract](../../../../spec/V2/Recovery.lean) covers [startup and deferred decoding](../../../../PROTOCOL.md#persisted-state).
Check the current revision and named audits in the run's receipt. No clean pass is implied by this page.

[Registry startup](../../../../crates/server/src/registry.rs) calls
[park::load](../../../../crates/server/src/park.rs) before restoring each session.
The dangerous mistake is treating an inspection error as absence. A permission error on the
newest snapshot could otherwise lead to loading stale data **and deleting the newer copy**.

## Decisions

- `V2.Recovery.ordered`, `newest`, `loadedNewest`: of the listed candidates with both regular files,
  a loaded one is maximal. The log of names can include invalid UTF-8. For this server,
  generation names are decimal u64 with optional leading plus, including aliases like
  `01`. `canonical` checks that every u64 rendered by the save model parses back to
  the same number. A numeric tie visits the greatest filename first in Unix byte order. This order,
  ignoring failed entries **above** the per-session directory, checking the JSON file
  first and the exact cleanup targets describe this implementation, not extra requirements
  for peers.
- `completePair`, `neededLookup`, `lookupFailure`, `listedError`, `noFallback`, `preserved`:
  fail closed on errors listing a session's directory, needed metadata queries other than
  NotFound or NotADirectory, or reading or validating the first complete pair's header.
  Skip, warn and make no removal attempts there. Do not try older metadata.
- `noCandidate`, `pruneOther`: on a successful search without a complete generation,
  attempt to remove the session directory. After a successful load, attempt removal of all
  other entries, including temporary and incomplete ones. Neither case implies successful deletion.
- `noRetry`, `Example.retry`: regular snapshot files need not decode. The later
  [parked read](../../../../crates/server/src/read.rs) uses the returned path, not an older
  generation. On a cache miss, screen without history and alternate use the screen decoder;
  history and screen with positive scrollback use the full decoder. A wrapped top row can
  still make the [screen decoder](../../../../crates/ghostty-vt/src/snapshot.rs) read more.

## Rust link

Inspect [recovery.py](../recovery.py), the resulting startup.rs and Recovery/Funs.lean.
The pinned backend rejects `load_session` with “Returns inside of nested loops are not
supported yet”. The adapter splits immediately after the sort; `load_session` passes
the result of `collect` through `?` to `pick`. The per-session match runs in `one`.
Since ignored I/O has no effect trace in the translation, the adapter records removal
arguments and warning branches instead. This checks target selection and order, not
that tracing or deletion runs.

| Audit | Compare with generated code |
| --- | --- |
| [Recovery.comparison, sortEntries, enumeration](Listing.lean) | Directory open, every iterator result, names, paths and parsed keys, including aborted enumeration. Check the generated `Str.parse` calls u64 FromStr; the pair comparator orders Option<u64> before comparing paths. |
| [absence, completeness](Files.lean) | The complete loop on the actual two-name initializer. The backend rejects the constant array of borrowed strings in the loop. Pass its initializer into a helper instead. Check the extracted error guard on **every** generated ErrorKind before using one representative for non-absence errors. |
| [metadata, directoryName](Files.lean) | Project the JSON result to version, engine and session ID only. Check the actual VERSION and ENGINE, comparisons, mismatches including non-UTF-8 session names and returned snapshot path. The dynamic error constructors become opaque errors. A lifetime failure blocks the ID closure: check the isolated `to_str` body against the modeled Option conversion; the closure linkage remains trusted. |
| [prune, selection](Pick.lean) | Reverse search and the forward cleanup loop. Keep both the examined suffix and the full sorted list. |
| [perSession, startupResult, loadAll](../Recovery.lean) | Arbitrary bounded directory lists through the generated outer loop, accumulating exact restored headers and snapshot paths, removal targets and warning flags per visited directory. Failed outer directory open returns nothing. Check the `map`, `flatten` and `rev` dispatches in Recovery.llbc against diagnostics.py. |
| [demandResult and decode](../Recovery.lean) | Given a successful load and the same session parked at the returned path, supply the open file and its stamp. [ReadDispatch.dispatch](../ReadDispatch.lean) selects the cache key and decoder by row request. A decoder failure on a miss returns Internal, without trying an older path. Last-command reads take a different branch. |

[Representations](TypesExternal.lean) and [operations](FunsExternal.lean) assume stable, trusted
directories and valid single path components with a common parent. Compare **paths**,
not inodes. Metadata follows links. Removal of another path may affect the selected one
through aliasing, so do not infer content preservation from unequal names. Each directory
has stable observations per name. File types and JSON outcomes are independent inputs;
absence of a readable, parsed header includes I/O and codec failures. No assumption
about later snapshot content.

The adapter pins the entire [build script](../../../../crates/ghostty-vt-sys/build.rs) and
[crate root](../../../../crates/ghostty-vt/src/lib.rs). Check the guards by changing the
Zig version argument and the `ENGINE` re-export separately. Recovery checks the projected
[`sys::ENGINE`](../../../../crates/ghostty-vt-sys/src/lib.rs) using the supplied `LIB_VERSION`;
the [native test](../../../../crates/ghostty-vt/src/tests.rs) compares the public `ENGINE`
with the linked build. Cargo, the build environment and the linked binary remain trusted.

Trust allocation, enumeration, the standard library and the pinned translations.
`Bounds` requires per-directory entry counts and component byte lengths to fit usize.
`Valid` bounds decoded versions by u32 and session strings by usize in UTF-8 bytes.
Allow room for one output per outer entry, including observer storage. Model lossy
conversion only as observed by unsigned decimal parsing: invalid UTF-8 necessarily
leaves a nondigit. The u64 FromStr contract uses the spec's decimal rule, not a proof of
Rust's parser. The backend rejects its str-to-byte transmute. Result::ok is also a
library contract. Model unstable sort by sorting on the supplied total comparator
(ties on both keys have identical paths). Flatten iterates Result values, so each yields
zero or one entry. Unused trait slots fail rather than supply answers.

No proof of filesystem consistency, exclusive ownership, readiness, path alias isolation,
JSON or snapshot codecs, log messages, cache invalidation, the asynchronous read or
OPEN flow or saving. See [restoration](../Restore/README.md) for the field checks. Revisit the glue when the backend can translate
the full nested return, borrowed constants, dynamic errors and closures. Re-run the
[server recovery tests](../../../../crates/server/tests/park.rs) for the real caller:
`ZIG=$(mise which zig) cargo test --locked -p server --test park`.

## Challenge

Use disposable state. Give generations 9 and 10 matching metadata and regular snapshots.
Expect 10 and cleanup of 9. With the names `+10`, `010` and `10`, expect `10` regardless
of creation order. Omit `10` and expect `010`. Map all numeric keys to zero to expose
lexical selection of 9.
Reject names with thirteen digits and check that `canonical` fails. In a second session
directory, copy the same generation and change just the label, not the session ID.
Expect only the original label, and no cleanup of the mismatched directory. Drop the
selection premise in `Related` and require `sameDirectory` to fail.
Try a snapshot directory in 10, then a self-referential symlink. The first permits 9;
the second must preserve both and load neither. Change the last error arm of
`complete` to `Err(_) => { return Ok(false); }`. Keep the braces so the adapter
still finds the absence guard. Check the failed proof as well as the actual loss. Separately change the version/engine disjunction to a conjunction, invert the ID
test, continue on unreadable chosen metadata, or delete the winner instead of the other
entries. Verify each failed claim on regenerated Rust before restoring and rerunning.
For a later read, cut an unwrapped snapshot at READY and switch the zero in
`Rows::Screen(0)` to one. This can break a screen read while allowing a short snapshot
for a read that requested history.
