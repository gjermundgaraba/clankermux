# What a selected park restores

Run [check.sh](../check.sh) from the repository root. Check Recovery.audit, Restore.audit and
RestoreExample.audit for the claims below, then passed.txt for the revision and complete run.

Give [Registry::new](../../../../crates/server/src/registry.rs) a selected file whose saved status
is running, policy fixed, owner 250 and latest marker 22. With no exit time the session should be
restored, with no owner, still fixed, at marker 22. With an exit time it should be exited even
if the saved status still says running. Both take the parked branch. Neither should take the
periodic running-session park branch.

## From selection to the first view

Compare [V2.Restore.visible](../../../../spec/V2/Restore.lean) with these proofs:

- [Restore.fromDirectory](../Restored.lean) checks one [directory](../Recovery/README.md).
  Supply typed JSON outcomes for each generation, with the same header projection for selection.
  Skipped and empty directories produce no session. A successful search returns exactly one
  header and snapshot path. Its generation name selects the full decoded file. The raw name
  identifies a snapshot under this session, not an arbitrary path. [Restore.startupOrder](../Restore.lean)
  checks the startup loop as a left fold for every total restore step.
  [IdentityProof.afterStartup](../IdentityRestore.lean) runs that loop on the materialized
  files in selection order and compares its insertions to the projected map.
- [Restore.loaders](Load.lean) runs the translated [record](../ProgramProof.lean) and
  [command](../Commands.lean) loaders on the file's records (empty if absent) and commands.
  The installed rows include ticks; the dropped IDs keep input order. Commands come from the
  saved list, not the stale current-command field.
- [Restore.transfer](../Restore.lean) checks assignment for supplied callbacks. [Restore.commit](../Restored.lean)
  instantiates those callbacks, including the fresh record-free view for the announcement.
  [Session::blank](../../../../crates/server/src/session.rs) caps the current text, record and
  command limits and clears owner, attachments, events, clocks, input marker, send chain,
  generation counter and revision. Check the insert key and standalone entry before any removal
  event. [The tail](../../../../spec/V2/Restore.lean) follows [Program.load](../../../../spec/V2/Program.lean):
  only a nonempty dropped list requests one ProgramStatusRemoved with reason Restore.
  Even an exited remove-on-exit session can reach insertion with the gone predicate true.
- [Restore.installedView](../Restored.lean) takes **that inserted session** into
  [Restore.toProto](Session.lean) for both values of with_records. Check
  [Commands::current](Views.lean) against the installed commands. [Observed.session](../Observed.lean)
  computes attention in both views, resolves records only for inspection and calls
  [Pages.session](../PagesObservation.lean) on the parked body.
  [Restore.pageProjection](Convert.lean) checks the returned fields across translations.
  [The synthetic field test](../RestoreExample.lean) loses a working record, keeps an unseen done record,
  ignores the stale process and owner, keeps a command with exit 7 and truncates a multibyte title.

## Changed limits

[Restore.fields](../Restored.lean) checks the UTF-8 byte bounds for reported title and pwd.
The [label, cwd and argv bounds](../../../../PROTOCOL.md#session) hold **if and only if**
the saved values already fit the new limits. Count argv as the sum of the UTF-8 argument
lengths, not the encoded request size.

For example, keep label ab at limit two, then reopen the state with a library label limit of
one. The typed view keeps both bytes. Likewise try cwd /tmp with text three, or /bin/true plus
a 120-byte argument with control_body 128. These are counterexamples to unconditional bounds
across configurations. Do not infer that a reply fits, or that the CLI exposes these overrides.

## Translation boundary

Inspect [restore.py](../restore.py), restoring.rs, Restore/Funs.lean and
[the field projection](Fields.lean). The uninstrumented method returns unit, and the backend
discards the map update through the lock guard. The adapter replaces insert and emit with an
observer, returns the startup callback's state, substitutes typed callbacks at the three producer
calls and keeps the exact timer comparison without locking. The installed module name avoids
a generated Lean namespace collision with the session parameter.

Use the pinned proto build. Assume successful locks and allocation, default construction of
resources and the string and vector contracts. Arc and mutex wrappers carry their payload.
Records represent keyed rows in order with their individual ticks; the two read-only observers
work for **every** table tick. Similarly the deque split is immaterial to current. Require correct
seen flags, a saved record count fitting u64, retained record ID depth fitting usize, and title
and pwd byte lengths fitting u32. For a restored screen to have no exit, the saved exit and
timestamp must agree on presence. No proof of concurrent map mutation, races, delivery, scheduling,
serialization, snapshot contents or a later view after another edit.

## Challenge

In a disposable checkout swap offset for marker, reset policy, clear the exit time, drop argv
or set cwd from the ID. Regenerate from the changed source; require the assignment proof to
fail. Try dropped IDs z and a, then no dropped IDs. Invert the emptiness test, change the
removal reason or skip exited sessions in the startup loop. Separately use the ID as cwd in
Session::to_proto. After checking the restore guard, isolate Pages extraction and require
Pages.session to fail. Change just the command conversion to swap output and end and require
Restore.pageProjection to fail. Compare actual insertion, event and view fields on private
synthetic files before restoring the sources and rerunning the checks.
