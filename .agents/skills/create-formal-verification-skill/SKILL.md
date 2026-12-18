---
name: create-formal-verification-skill
description: "Create or extend a project verification skill with runnable Aeneas and Lean proofs of Rust guarantees. Use for /create-formal-verification-skill or to plan a new proof, not to rerun an existing one."
license: MIT
metadata:
  upstream-source: "https://github.com/cursor/plugins"
  upstream-path: "pstack/skills/create-formal-verification-skill/"
  upstream-revision: "2fe20ae5594afb9531310e2757d2b9b07d931124"
  upstream-relationship: "adapted"
  upstream-license: "MIT"
  upstream-license-file: "LICENSE"
  upstream-baseline-kind: "recorded"
---

# Create a formal verification skill

Create a check another contributor can run on the next change. The deliverable is a project-local skill with a working proof, not a report on what someone could prove. For existing coverage that needs refreshing, use [maintain-formal-verification-skill](../maintain-formal-verification-skill/SKILL.md).

## Pick the guarantee

Start where the requester points. Otherwise trace a costly failure from the public contract and a caller to the smallest piece of Rust responsible. Read its tests, existing verification skills and relevant changes. Prefer a promise with a real coverage gap over a convenient lemma.

Use Aeneas and Lean for sequential Rust. For example, losing a resize can leave a returning viewer rendering at the wrong width. Clankermux’s Rust history oracle checks short histories exhaustively and samples longer ones. A proof can cover arbitrary finite histories of successful calls. It cannot establish PTY scheduling or what a browser displayed. Keep live verification for those observations. If extraction cannot answer the question, explain why. Don't substitute a handwritten implementation or silently change the question.

Write the claim before the proof. Name the harm, independent rule, inputs, state writers, indivisible steps, theorem statements, exclusions and one reachable failing trace per independent guarantee on deliberately broken Rust. Separate “returns the right answer on success” from “always succeeds.” For design work, stop at that plan unless asked to implement.

## Build the check

1. Reuse the project's proof tools if present. Otherwise isolate and pin compatible Charon, Rust nightly with rustc-dev, Aeneas, Lean and library versions. Start from [Aeneas releases](https://github.com/AeneasVerif/aeneas/releases) and the release's own toolchain and Lean manifest. The tested Linux x86-64 starting point is [2e3d448](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.11.23-2e3d448), Charon 0.1.322, nightly-2026-09-17 and Lean 4.36.0. Verify downloads. Record any difference from production Rust. Don't change the default build or CI.
2. Extract the actual methods with Charon's Aeneas preset, then translate the fresh LLBC with Aeneas's Lean backend. If selecting inherent methods fails, use a scratch Rust entry point that calls them and select it with `--start-from crate::roots`. Prove the methods for arbitrary arguments, not just the adapter call. Keep product code untouched and generated files disposable. Check source identity, feature flags and generated control flow, casts, failure cases and calls.
3. Review every opaque operation. Model only the library behavior needed, document why it matches and say what remains trusted. For example, list head, tail and append can describe successful deque operations, not allocation. Never import a generated axiom template as a finished implementation. Never assume the guarantee.
4. Prove each claim over the generated definitions. For a history, prove initialization, preservation by every writer and the decision a caller relies on. Exhibit a successful modeled execution exercising each conditional guarantee so an impossible precondition cannot mask a missing path. Require the command to fail on extraction or proof errors, missing named claims, proof holes or unexpected axioms. Audit each claim with `#print axioms`; expect at most propext, Classical.choice and Quot.sound. Inspect the statements and external definitions too: an axiom audit cannot tell whether they say the right thing.

## Leave a runnable skill

Extend an area skill if it already owns the guarantee. Otherwise create a focused `.agents/skills/verify-<area>/SKILL.md` with YAML frontmatter, a matching name and a description that names the guarded operations and when to run it. Keep proof sources and commands with their owner. Don't duplicate the toolchain or a coverage record.

For each check record the promise and harm, Rust paths and functions, all writers and relevant callers, theorem names, bounds and assumptions, exclusions, and last verified source commit. Give concrete setup and one rerun command from the root that regenerates from current sources, plus failure diagnosis and an example that should fail. Keep bounded tests and proof coverage distinct. Record only a committed revision actually checked.

Follow the new instructions cold. In a disposable checkout break each independent guarantee in Rust, re-extract and confirm the corresponding theorem fails. Show a reachable trace that falsifies its conclusion, not merely a tactic error. Don’t mutate auxiliary mathematical lemmas. Two resizes with room for both, numbered 2 and 4, disprove consecutiveness. A single marker numbered 2 does not. Restore and rerun. Follow the [maintenance rules](../maintain-formal-verification-skill/SKILL.md) for failures. A check that hasn't run or can't detect the break is a draft.

Report what holds, why it matters, limits, measured cost, rerun command and failing traces. Name unproved claims and findings separately. Point to the local skill and its maintenance command.
