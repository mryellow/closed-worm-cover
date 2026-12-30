---
title: 0010 A proof in Lean that a convex cover of area less than 0.1075 exists, round 2
target: docs/0010_LEAN_TWO_CUTS.md
date: 2026-12-30
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c726-be58-7e81-b904-e6057e386f00)
previous: 20261230-006-lean-two-cuts.md
mode: fresh
---

# 0010 A proof in Lean that a convex cover of area less than 0.1075 exists, round 2

## Exact request sent to Codex

```text
Review docs/0010_LEAN_TWO_CUTS.md in this repository. Read-only: propose, do not edit.

SCOPE
- The document is the design of a proof in Lean 4 that some convex cover of the closed curves of length 1 has area less than 0.1075. Its section 1 says what it decides. The statement, lean/ChallengeTwoCuts.lean, is part of what it decides: check that it says what the document says and what a mathematician would mean by it, including degenerate cases. docs/0005 and docs/0008 are cited and settled.
- Check it as a referee checks a proof. Work through every step yourself: the statement; the hexagon and its numbers; the isometry for each sign; Lemma 1 and the six children, with the direction of every inequality and the cases of equality; F1 to F5, with where the angles start and what the change of start keeps; what a path, a branch, a leaf and the start prove, and that the whole gives the theorem; the check of a leaf, with the size of every rounding error and its direction, the places and the other angles, and weights that are all 0; the outer hexagon and the area. Look for a hidden assumption, a wrong sign or constant, a boundary case, and a hypothesis that is used and not stated. spikes/0009-lean-two-cuts has first versions of the lemmas and of the check, for reference; it is not under review.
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

The design’s statement and proof argument check out. I found no defect.

## Findings

None.

## Checked, no change

The Lean statement covers continuous closed curves of variation 1, including self intersections and twice traversed segments, and permits reflections. I checked the hexagon constants, both signs of the isometry, Lemma 1 and all six children, F1–F5 and the change of angular start, the tree’s route to the theorem, and the leaf check’s inequality directions, rounding allowances, and zero weight case. The rational outer hexagon has six vertices and area approximately 0.1074747183, below 0.1075.

## Proposed edits

None.

## Unresolved

None.

## Verdict

CONVERGED

## Post-review verification (Claude)

No findings. This is the confirming round: the same prompt at the same scope. U-G1 was applied again before Canonical and holds.

## Status

Tripwire: no mechanism added or removed (U-T1). No findings, so no clustering (U-T2). 173 lines -> 173 lines (U-T3).

Round 2: 0 findings (0H-0M-0L), 0 applied, 0 declined. Series total: 0.

Findings: 2 rounds: 0/0/0 -> 0/0/0
