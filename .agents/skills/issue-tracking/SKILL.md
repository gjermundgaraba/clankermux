---
name: issue-tracking
description: "Find, file, update and link Clankermux tickets. Use for a GitHub issue, a linked Linear ticket or a cross-repository change."
---

# Issue tracking

Use the issue the requester supplied. Resolve GitHub issue numbers in their repository and Linear keys in the linked team and project. For a cross-repository ticket, keep its existing tracker and link the relevant PRs. Check what is public before sharing links or text across trackers. A direct request can proceed without a ticket.

## Filing

- Before filing an authorized issue, search open, closed and canceled issues. Read why a match closed and reuse the issue when it tracks the same work. For new standalone Clankermux work, use this repository's issue tracker unless the requester specifies another destination.
- Give the problem, scope, dependencies and observable **Done when** criteria. Put the design in a linked spec. Keep private terminal output and internal ticket details out of public issues.
- Use sub-issues for planned parts of one deliverable. Keep their parent open until they are complete. Track later follow-ups as separate related issues.
- Link blockers in dependency order and say why each one must land first. Include the issue reference in the PR when it can be shared.

## States

Use the tracker's available states and the owner's actual identity. When authorized to manage the ticket, mark it in progress when work starts and in review when the PR opens. Mark it done only after the necessary changes have landed and all acceptance criteria are met. A component PR may cover only part of a cross-repository ticket. Link the result and summarize its verification when closing.
