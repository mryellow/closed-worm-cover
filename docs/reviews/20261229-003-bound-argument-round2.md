---
title: 0001 Why a finished search is a lower bound, round 2
target: docs/0001_BOUND_ARGUMENT.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c10f-8355-7440-9b6d-335943057de4)
previous: docs/reviews/20261229-001-bound-argument.md
mode: fresh
---

# 0001 Why a finished search is a lower bound, round 2

## Exact request sent to Codex

```text
Review docs/0001_BOUND_ARGUMENT.md in this repository. Read-only: propose, do not edit.

SCOPE
- The document is the mathematical argument that a finished branch-and-bound search proves a lower bound on the area of every convex cover of closed curves of length 1. Its section 1 says what it decides. docs/0002 is the program that relies on it, and is not under review.
- Check it as a referee checks a proof. Work through every step yourself: the claim and its reduction to placements of the bodies; the reductions of section 3 and the box they leave; Lemma 1 and the condition over a box; every term and every remainder of the expansion in section 5; the average; the coverage argument; Lemma 2 and the sine and cosine bounds. Look for a hidden assumption, a wrong sign or constant, a boundary case, and a hypothesis that is used and not stated.
- Out of scope: the changelog, anything in docs/reviews/, any account of what changed, style, and bookkeeping. Do not read docs/reviews/ or any *_CHANGELOG.md.
- Citations follow WORKFLOW.md's Citations row. A missing line number is not a finding.
- A decision recorded in the document's Provenance is settled. Re-open it only with fresh evidence that its reason no longer holds.
- Tests, fixtures and the layout of files belong to the Implementation Prompt, docs/0003, which is not under review. A missing test is not a finding.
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
The conditional argument in docs/0001 is sound on this review: a finished search satisfying its stated bounds establishes the claimed lower bound.

## Findings
None.

## Checked, no change
- §2–§3: the reduction to body placements, symmetry ranges, shift cutoff, and remaining box.
- §4: Lemma 1, including its axis crossing convention and boxwise cross-product bounds.
- §5–§6: every expansion term and remainder, the quadratic bound, and the weighted average.
- §7–§8: coverage by closed boxes, rounding loss, and the sine and cosine bounds.

## Proposed edits
None.

## Unresolved
None within scope.

## Verdict
CONVERGED

## Post-review verification (Claude)

No findings. The confirmation round follows (U-P9).

## Status

Tripwire: no mechanism added or removed (U-T1). No findings, so no clustering, and none was a consequence of the last round's fixes (U-T2).
Length 153 lines, unchanged (U-T3).

Round 2: 0 findings (0H-0M-0L), 0 applied, 0 declined. Series total: 2.

Findings: 2 rounds: 0/2/0 -> 0/0/0
