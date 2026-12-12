---
name: ticket-spec
description: "Decide whether a Clankermux ticket needs a spec, then write or revise it and arrange independent review before implementation. Use spec-review for reviewing someone else's spec."
---

# Ticket spec

A small change can go straight to implementation when the fix is obvious, adds no part, state or setting, and stays outside the [critical paths](../../../AGENTS.md#rules-the-design-relies-on). Say briefly why it skipped a spec. For larger changes, review the design before building it.

Use [verify-clankermux](../verify-clankermux/SKILL.md) to capture the baseline before editing a user-visible path. Keep screenshots for visual states, CLI transcripts for terminal behavior and comparable measurements for latency claims. These support [landing-a-change](../landing-a-change/SKILL.md).

## Writing a spec

1. Read the original request and the issue's acceptance criteria. Use [architecture](../architecture/SKILL.md) to trace the relevant code. Look for an existing feature path to extend. For a bug, reproduce it and identify the first wrong decision.
2. Compare designs using the [principles](../../principles.md) and concrete related issues. Check the affected CLI, daemon and browser paths, the [protocol](../../../PROTOCOL.md), persisted sessions and known consumers where relevant.
3. Use [issue-tracking](../issue-tracking/SKILL.md). For an authorized Linear ticket, attach a document and link it from the issue. For GitHub, use the issue or a linked design document. If publishing is outside the request, keep the draft in the agreed working location and give the reviewers the full text.
4. Start two independent read-only reviewers concurrently. One uses [spec-review](../spec-review/SKILL.md) and one uses [long-term-review](../long-term-review/SKILL.md). Give each the [spec review brief](../../handoff.md#a-spec-review-brief).
5. Handle findings with [review-findings](../review-findings/SKILL.md). Rewrite the spec to show the current design. Summarize the decisions and follow [asking-the-user](../asking-the-user/SKILL.md#reviews-by-a-person) for decisions still requiring review. Disclose any unavailable review.

## What a spec holds

Write for someone who has not seen the code. Apply [unslop](../unslop/SKILL.md).

- **Why** gives the problem in one or two sentences. Link the issue and name the root cause for a bug.
- **How** starts with what changes for the user. Show the flow through the relevant components. Use a small editable diagram or a before-and-after example when it clarifies a decision. Put code details last.
- **Choices** compares serious alternatives, the reason for the choice and related issues it affects. Call out effects on stored data, running work or version coordination.
- **Done when** names the observable outcomes and how to prove them, including the workload and metric for a performance target.
