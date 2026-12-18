---
name: maintain-formal-verification-skill
description: "Audit Aeneas proofs and bounded checks against Rust changes. Use for /maintain-formal-verification-skill or when a merge, refactor or new writer may have left formal coverage stale."
license: MIT
metadata:
  upstream-source: "https://github.com/cursor/plugins"
  upstream-path: "pstack/skills/maintain-formal-verification-skill/"
  upstream-revision: "2fe20ae5594afb9531310e2757d2b9b07d931124"
  upstream-relationship: "adapted"
  upstream-license: "MIT"
  upstream-license-file: "LICENSE"
  upstream-baseline-kind: "recorded"
---

# Maintain a formal verification skill

A proof can still pass after a new Rust method starts writing the state it guards. Check both the proof and whether it still covers the implementation. Leave live UI and CLI journeys to their own maintenance workflow.

## Establish the baseline

Find the named check, or inventory the local skills that prove or exhaustively check a property against named code. Include bounded checks such as Clankermux’s `verify-stream-retention` without calling their sampled cases proofs. For missing checks point to [create-formal-verification-skill](../create-formal-verification-skill/SKILL.md); don't create unrelated coverage during maintenance.

Read each check's promise, bounds, assumptions, source paths and sync commit. If absent, use the last commit changing the verification as a provisional baseline and disclose it. Record the checkout revision and local changes. Run the documented check unchanged first, with fresh extraction for Lean. Keep the result even if green.

## Trace drift

Read the commit messages and patches since sync, not just the net diff. Include local changes. Follow renamed or split code, callers, newly reachable paths and every writer of the guarded fields, including ones outside the old file list. Compare the protocol, tests, tool pins, feature flags, handwritten library models and generated definitions. Check that extraction still reaches the intended implementation and that each atomic step still matches Rust.

For example, trace writes to `Stream`'s markers and latest sequence, then inspect the resume and gap decisions in `crates/server/src/attach.rs`. A new queue writer can leave an induction over the old methods green. Changing only `markers_after` can affect replay without changing the theorem about `markers_retained_after`.

Classify each change: irrelevant to this claim, stale verification, intentional contract change or possible regression. Update only verification files and their instructions, from source evidence rather than what makes the proof pass. Leave protocol and product changes for separate, authorized work. If the contract is unclear, report the disagreement rather than choosing a new rule. For a deliberate change quote the old and new promise and cite the decision. Disclose any narrower bounds, new assumptions or lost coverage. Don't weaken a property to clear a failure or change product code.

## Rerun and decide

Use the [creator's proof checks](../create-formal-verification-skill/SKILL.md#build-the-check) for fresh extraction, witnesses and named axiom audits. For bounded checks use their own oracle and bounds. Reproduce each claimed failure on the real Rust. A broken tactic, extraction error or unreachable trace alone is not a product bug. Fix confirmed verification drift, then rerun. If a newly covered path fails, explain why the old green result was stale.

In a disposable checkout break each rechecked guarantee, rerun the affected check, verify the failure corresponds to that guarantee, then restore and run again. For example, with room for one byte and one marker, resize and append one byte. Evicting markers at or before the new start loses that resize. A proof of consecutiveness alone still passes: the empty queue is consecutive. Check the eviction rule separately.

Update each check's coverage, reproduction and limits. Advance only its own sync commit after confirming the committed source, checking the claims and following the final instructions successfully. Don't advance a blocked check or use a dirty tree as a sync point. Keep verification edits separate from product fixes.

Report per check: **in sync** (still accurate and passes), **updated** (verification changed to match the code), **bug** (a real execution violates the promise) or **blocked** (say exactly why). Updated and bug can coincide. Include revisions examined, baseline and final results, what changed and why, negative controls, remaining gaps and sync disposition. For a bug give the shortest known trace, user harm and introducing commit if established.
