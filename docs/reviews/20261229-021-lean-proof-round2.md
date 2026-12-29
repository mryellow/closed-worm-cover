---
title: 0005 A proof in Lean that every convex cover has area more than 0.1004, round 2
target: docs/0005_LEAN_PROOF.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c1ce-0642-7972-a504-1db00b0a5029)
previous: docs/reviews/20261229-020-lean-proof.md
mode: fresh
---

# 0005 A proof in Lean that every convex cover has area more than 0.1004, round 2

## Exact request sent to Codex

```text
Review docs/0005_LEAN_PROOF.md in this repository. Read-only: propose, do not edit.

SCOPE
- The document is the design of a proof in Lean 4 that every convex cover of the closed curves of length 1 has area more than 0.1004. Its section 1 says what it decides. The statement, lean/Challenge.lean, is part of what it decides: check that it says what the document says and what a mathematician would mean by it, including degenerate cases. docs/0001 is cited and settled.
- Check it as a referee checks a proof. Work through every step yourself: the statement; the variation of the curves; each reduction of section 4, with the order of the moves and what each keeps; the far placements; the count that shows that a list winds once; the form of the polynomial in section 6 for every pair of kinds of point; the bound over a box; the table of partial sums; what a halving and a part prove. Look for a hidden assumption, a wrong sign or constant, a boundary case, and a hypothesis that is used and not stated. spikes/0004-lean has a first version of the check and of the lemma of section 5, for reference; it is not under review.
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

I found no defect in the proof design or in the statement in `lean/Challenge.lean`.

## Findings

None.

## Checked, no change

The curve definition includes the intended length-one curves and handles degenerate cases. The symmetry moves preserve the required placements. The far-placement cutoffs give areas above 0.1004. I checked the winding count, all six point-pair forms of the polynomial, the box bound, and what halving and part theorems establish. All 96 packed disc points and all 193 partial sums matched an independent integer calculation.

## Proposed edits

None.

## Unresolved

None.

## Verdict

CONVERGED

## Post-review verification (Claude)

No findings in the confirming round (U-P9). U-G1 was applied again and holds, so the document is Canonical.

## Status

Tripwire: no mechanism added or removed (U-T1). No findings, so no clustering (U-T2). 133 -> 133 lines (U-T3).

Round 2: 0 findings (0H-0M-0L), 0 applied, 0 declined. Series total: 0.

Findings: 2 rounds: 0/0/0 -> SETTLED 0/0/0
