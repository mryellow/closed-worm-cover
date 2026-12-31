---
title: 0012 A proof in Lean that a convex cover of area less than 0.107 exists, round 1
target: docs/0012_LEAN_FIVE_CIRCUITS.md
date: 2026-12-31
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2cbb3-29e3-7582-8d8a-698061893bc2)
previous: none
mode: fresh
---

# 0012 A proof in Lean that a convex cover of area less than 0.107 exists, round 1

## Exact request sent to Codex

```text
Review docs/0012_LEAN_FIVE_CIRCUITS.md in this repository. Read-only: propose, do not edit.

SCOPE
- The document is the design of a proof in Lean 4 that some convex cover of the closed curves of length 1 has area less than 0.107. Its section 1 says what it decides. The statement, lean/ChallengeFiveCircuits.lean, is part of what it decides: check that it says what the document says and what a mathematician would mean by it, including degenerate cases. docs/0005, docs/0008 and docs/0010 are cited and settled. What this document takes from docs/0010 has to be true with the numbers, the hexagon and the children of this document: check that.
- Check it as a referee checks a proof. Work through every step yourself: the statement; the hexagon and its numbers; the isometry for each sign; the six relations, Lemma 1 and the six children, with the direction of every inequality and the cases of equality; the facts F1 to F6, with where the angles start, what the half turn and the mirror image do to a relation, and what each change keeps; what a path is, which children it rules out and why, and what a branch, a leaf and the start prove, and that the whole gives the theorem; the check of a leaf, with the size of every rounding error and its direction; the outer hexagon and the area. Look for a hidden assumption, a wrong sign or constant, a boundary case, and a hypothesis that is used and not stated. spikes/0010-lean-strip has first versions of the shift lemma and of the check, for reference; it is not under review.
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

The geometry, Lean statement, and numerical bounds check out. One equality case makes a claim in the tree argument false as written.

## Findings

| # | Severity (H/M/L) | Section | Issue | Proposed action |
|---|---|---|---|---|
| 1 | M | §7 | A “broken” row uses ≥, while a “not broken” row uses ≤. At equality both hold, so the claim that a ruled-out child’s **rows** contradict the path is false. | Say that the rows relax the child conditions. Justify ruling out an actual child using its strict “broken” inequality. |

## Checked, no change

The Lean statement includes degenerate and retraced closed curves. Both isometry signs, all six relations, Lemma 1 including equality cases, F1–F6, and the branch, leaf, and start implications otherwise check out.

With δ = 2⁻⁴⁸, a mixed row’s error is below (1.5 + 0.744)δ, within its 3δ allowance; F2’s error is at most 1.5δ, within 2δ. The exact rational outer-hexagon area is approximately 0.10699473587, below 0.107.

## Proposed edits

Correct the ruled-out-child explanation in §7 as described above.

## Unresolved

None.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. **Adopted.** §4 gives a broken relation as a strict inequality and its row with ≥, and a relation that is not broken as a row with the same two sides the other way. At equality both rows hold. So §7's "no h that also satisfies the rows of a child that it rules out" is false, and so is the reason in §13 that such rows contradict each other.
   The argument stands on the children and not on their rows. At each y and s a child holds with its relation strictly broken, and a path that rules it out says that the relation is not broken. The fix defines a closed path by the children that hold at its steps. The rows follow from them and are used by the check of a leaf only. `lean/TwoCuts/Facts.lean` has the same form.

## Status

Tripwire: no mechanism added or removed (U-T1). First round, so no clustering to compare. The raw log shows the names of round records and changelogs only in the request and in lists of files or searches (U-T2). 165 lines -> 165 lines (U-T3).

Round 1: 1 finding (0H-1M-0L), 1 applied, 0 declined. Series total: 1.

Findings: 1 round: 0/1/0
