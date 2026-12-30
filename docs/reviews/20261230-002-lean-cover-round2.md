---
title: 0008 A proof in Lean that a convex cover of area less than 0.10996 exists, round 2
target: docs/0008_LEAN_COVER.md
date: 2026-12-30
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c6b1-41e8-73b1-911d-f16b90f6b7e5)
previous: docs/reviews/20261230-001-lean-cover.md
mode: fresh
---

# 0008 A proof in Lean that a convex cover of area less than 0.10996 exists, round 2

## Exact request sent to Codex

```text
Review docs/0008_LEAN_COVER.md in this repository. Read-only: propose, do not edit.

SCOPE
- The document is the design of a proof in Lean 4 that some convex cover of the closed curves of length 1 has area less than 0.10996. Its section 1 says what it decides. The statement, lean/ChallengeCover.lean, is part of what it decides: check that it says what the document says and what a mathematician would mean by it, including degenerate cases. docs/0005 is cited and settled.
- Check it as a referee checks a proof. Work through every step yourself: the statement; the pentagon's relations, their weights and constants; both lemmas, with the direction of every inequality and the cases of equality; the convention of a turn and its inverse, with and without the reflection; what a branch and a leaf prove, and what a tree of them proves; the check of a leaf, with the order by angle, the vectors of length 0, a leaf with no steps, and the rounding of R; the step from the check to Lemma 2; the three triangles and the area; what a part proves. Look for a hidden assumption, a wrong sign or constant, a boundary case, and a hypothesis that is used and not stated. spikes/0008-lean-cover has first versions of the two lemmas and of the check, for reference; it is not under review.
- Out of scope: the changelog, anything in docs/reviews/, any account of what changed, style, and bookkeeping. Do not read docs/reviews/ or any *_CHANGELOG.md.
- Citations follow WORKFLOW.md's Citations row. A missing line number is not a finding.
- A decision recorded in the document's Provenance is settled. Re-open it only with fresh evidence that its reason no longer holds.
- Tests, fixtures and the layout of files belong to the implementation, which is not under review. A missing test is not a finding.
- A finding is a defect in what the document states: something false, something that does not follow, a case that a claim covers and its argument does not, or a statement that a careful reader could follow and get a wrong result. A wish for more detail is not.
- Verify each claim before you report it. You may compute: use python3 for a check where that helps, without writing files in the repository.

OUTPUT, in exactly this shape:
## Summary
## Findings
A table: # | Severity (H/M/L) | Section | Issue | Proposed action. Real defects only. Write "None." if there are none.
## Checked, no change
## Proposed edits
## Unresolved
## Verdict
One line: CONVERGED or CHANGES_PROPOSED
```

## Review report (Codex final message)

## Summary

No defects found in the design or its Lean statement.

## Findings

None.

## Checked, no change

The statement covers continuous closed curves of variation 1, including retraced and other degenerate shapes, and allows reflections. The pentagon’s weights, constants, escape directions, vertices, and area check out; the three triangle areas sum to about 0.109950249. I also checked both lemmas, the turn inverse, the branch and leaf implications, angle ordering, zero weights, empty leaves, and the direction of rounding for \(R\).

## Proposed edits

None.

## Unresolved

None.

## Verdict

CONVERGED

## Post-review verification (Claude)

No findings in the confirming round. U-G1 was applied again: each criterion holds. The certificate holds nothing that the check could work out without testing it (AC-1), all numbers of the check are whole and R is rounded down (AC-2), a leaf with no steps is refused
(AC-3), no number chosen for speed is in a test (AC-4), and each inequality that the check uses is in §3 to §8 (AC-5).

## Status

Tripwire: no mechanism added or removed (U-T1). No findings, so no clustering (U-T2). 149 lines, unchanged (U-T3).

Round 2: 0 findings (0H-0M-0L), 0 applied, 0 declined. Series total: 0.

Findings: 2 rounds: 0/0/0 -> SETTLED 0/0/0
