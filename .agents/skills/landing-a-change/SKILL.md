---
name: landing-a-change
description: "Take a Clankermux change through verification, branch review, a pull request and any authorized merge. Use when preparing or updating a PR, handling new comments, or asked to land a ticket."
---

# Landing a change

Use [review-findings](../review-findings/SKILL.md) throughout. Confirm the requested outcome, destination branch and stopping point. Keep an existing draft open unless the requester authorizes changing its status or merging it. For direct requests without an issue, use the requested outcome and skip tracker steps.

## The order

1. Resolve the actual PR base and head. For stacked changes compare with the intended parent branch. Include in-scope working changes in the [no-comments](../no-comments/SKILL.md) pass. Check findings against the repository's comment rule. Encode a constraint in a type, check, test or lint rule when authorized and within scope.
2. Run `just check` before every commit. Use [verify-clankermux](../verify-clankermux/SKILL.md) to prove the affected user paths against the new build. Capture actions and outcomes. For a performance claim, compare the same workload on both revisions and include regressions. For changes to a skill, test its instructions and links. Use [maintain-verification-skill](../maintain-verification-skill/SKILL.md) when the verification map drifts.
3. Review the staged diff for unrelated changes, private information and local evidence. Commit and push only the intended branch when authorized. Record its head SHA.
4. Start an independent read-only reviewer on the pushed change. Unless the change is small under [ticket-spec](../ticket-spec/SKILL.md), start the second reviewer at the same time. Use the [reviewer guide](../../reviewers.md). Give both the base and head, paths, acceptance criteria, the requester's words, the spec if present and the actual checks and results. If a reviewer or check is unavailable, report the gap and the evidence you could gather.

   - **Code and proof.** Use `deslop` and `architecture` to check correctness and whether fewer parts could deliver the outcome. Look for duplicated paths, custom machinery, unnecessary restrictions and rare cases that add complexity. Identify any missing end-to-end proof.
   - **Long-term design.** Use `long-term-review` and `architecture` to challenge the approach against the desired outcome. Look beyond the diff for simpler primitives and existing paths the change could extend.

5. Verify the findings, fix the accepted ones and repeat affected checks before pushing revisions. Keep proof current with the final code.
6. Open or update the PR. When authorized, move its ticket to review using [issue-tracking](../issue-tracking/SKILL.md). Follow [asking-the-user](../asking-the-user/SKILL.md#reviews-by-a-person) for outstanding decisions. Check CI and feedback on the latest head.

When taking over an existing PR, check which steps have evidence and complete the missing ones. Recheck the affected scope after later changes.

## The pull request

Use a title that says what changes for users or maintainers. Keep the description short and apply [unslop](../unslop/SKILL.md).

- **Why** explains the problem and links the issue or spec where appropriate.
- **How** gives the approach and the design decision a reviewer needs to judge.
- **Stored state and compatibility** covers changes to parks, engine versions, wire contracts, CLI behavior or the web package when relevant.
- **Watch for** highlights breaking changes, tradeoffs, open risks, unrequested decisions and checks that could not run. Omit empty sections.
- **Proof** names each relevant check and its decisive result. For changed UI, show each affected state before and after. For CLI or protocol changes, show the request, observed result and side effect. Keep raw logs out of the main description.

Use the baseline captured before the change. Recover missing baseline evidence from the exact base revision in an isolated checkout if needed. Mark new states or unavailable comparisons honestly. Inspect each screenshot, recording and transcript before sharing it. Use synthetic data and an approved attachment channel. Omit private paths, shell prompts with identifying details, credentials, private ticket text and local-only links. When uploads are unavailable, summarize the result and keep evidence local.

## Ready to merge

- Verify every required check on the current head and investigate failures. If the base moved, check for conflicts and follow branch protection. Recheck after resolving conflicts.
- Evaluate bot and human feedback against the requested outcome. Batch fixes, explain material disagreements and answer outstanding comments through authorized channels. Check that required reviews are satisfied.
- Merge only with authorization and a cleanly mergeable head. Confirm the PR number, target and exact reviewed SHA immediately before merging. If queued, wait for the actual merge and verify the commit on the intended target.
- A merge does not publish the CLI, publish the npm package or deploy another repository. Follow the [release instructions](../../../README.md#release) only for an authorized release. Check the ticket's full acceptance criteria before marking it done. Report using the [handoff guide](../../handoff.md).
