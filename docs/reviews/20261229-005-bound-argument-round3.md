---
title: 0001 Why a finished search is a lower bound, round 3
target: docs/0001_BOUND_ARGUMENT.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c113-5e9f-7ce0-93e0-7c2259f2ca1c)
previous: docs/reviews/20261229-003-bound-argument-round2.md
mode: fresh
---

# 0001 Why a finished search is a lower bound, round 3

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

I found no defect in the stated mathematical argument.

## Findings

None.

## Checked, no change

- `docs/0001 §2–§3`: The claim follows from containment of the chosen curves. The symmetry, angle, and shift reductions cover the placements claimed, including boundary cases.
- `docs/0001 §4`: Lemma 1’s winding count and triangle area argument hold under its strict cross product condition. The stated bounds on cross product changes hold over a box.
- `docs/0001 §5–§7`: The first and second order terms, remainders, quadratic lower bound, weighted average, and box coverage argument check out.
- `docs/0001 §8`: The rounding loss follows from the perimeter bound; the sine and cosine error bounds hold as stated.

## Proposed edits

None.

## Unresolved

None within this review’s scope.

## Verdict

CONVERGED

## Post-review verification (Claude)

No findings, on the confirmation round. The series has converged (U-S8, U-P9).

Part B was applied again before the status change (U-G4). AC-1: Lemma 1 asks nothing of where a list came from. AC-2: rounding is met by Lemma 2 and
the two remainder bounds. AC-3 is the checker's. AC-4: no tuning number occurs. AC-5: this is the document the criterion names.

## Status

Tripwire: no mechanism added or removed (U-T1). No findings, so no clustering (U-T2). Length 153 lines, unchanged (U-T3).

Round 3: 0 findings (0H-0M-0L), 0 applied, 0 declined. Series total: 2.

Findings: 3 rounds: 0/2/0 -> 0/0/0 -> SETTLED 0/0/0
