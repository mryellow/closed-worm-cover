---
title: 0001 Why a finished search is a lower bound, round 1
target: docs/0001_BOUND_ARGUMENT.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c106-aa31-7ab3-9f46-fcc0e1655a7b)
previous: none
mode: fresh
---

# 0001 Why a finished search is a lower bound, round 1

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

The local area bounds check out. Section 3 needs two premises for its starting box to cover the placements claimed.

## Findings

| # | Severity (H/M/L) | Section | Issue | Proposed action |
|---|---|---|---|---|
| 1 | M | docs/0001 §3 | The shift test uses \(U_b^2\), but the conclusion requires \(U_b\geq0\). With \(U_b<0\), every shift satisfies \(\lvert t_b\rvert\geq U_b\), although the test can pass without bounding the hull at \(t_b=0\). | Require \(U_b\geq0\) in the shift condition. |
| 2 | M | docs/0001 §§2–3 | The first-quadrant reduction assumes \(t_1\) marks the segment’s midpoint, which §2 does not state. For intrinsic endpoints \(-0.1,0.4\) and translation \(-0.1\), reflection gives translation \(-0.2\); neither placement is in \(x\geq0\). The shift argument also applies an unstated origin-inside premise to \(B_1\). | Define \(B_1\) with its origin at the midpoint. State centered origins for squares and rectangles if their shortened angle ranges are justified by turns about those origins. |

## Checked, no change

The reduction from curves to their convex bodies; the disc-and-point area bound for a nonnegative shift cutoff; Lemma 1, including axis endpoints; the cross-product bounds; every first- and second-order term and remainder in §5; averaging; box coverage; Lemma 2; and the sine and cosine bounds check out.

## Proposed edits

Add the nonnegative cutoff premise and specify the body origins used by the placement symmetries.

## Unresolved

None.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. **Adopted.** With U_b = −1 the test e(√(U_b² + m_b²)) > A passes and "|t_b| ≥ U_b" holds for every placement, so §3 as written claims a
   bound for placements it says nothing about.
2. **Adopted.** §2 gives an origin inside each polygon and says nothing of the segment's. The midpoint is what §3's reflection and least vertex
   distance use. The shortened angle ranges likewise need the centre of the rectangle as its origin.

The raw log shows no read of a round record or the changelog.

## Status

Tripwire: no mechanism added or removed (U-T1). First round, so no clustering (U-T2). Length 152 -> 153 lines (U-T3).

Round 1: 2 findings (0H-2M-0L), 2 applied, 0 declined. Series total: 2.

Findings: 1 round: 0/2/0
