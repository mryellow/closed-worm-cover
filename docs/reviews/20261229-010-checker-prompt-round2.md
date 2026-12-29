---
title: 0003 Implementation prompt for the certificate and its checker, round 2
target: docs/0003_CHECKER_PROMPT.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c151-6d7e-7351-95e9-78147a6f6999)
previous: docs/reviews/20261229-009-checker-prompt.md
mode: fresh
---

# 0003 Implementation prompt for the certificate and its checker, round 2

## Exact request sent to Codex

```text
Review docs/0003_CHECKER_PROMPT.md in this repository. Read-only: propose, do not edit.

SCOPE
- The document is the Implementation Prompt for docs/0002_CERTIFICATE_AND_CHECKER.md, which rests on docs/0001_BOUND_ARGUMENT.md. Both are settled: read them, and do not review them. It decides the layout of the files, what the programs have to do, their tests with the faults planted in them, and the order of the work.
- Check that two people who read only these three documents, one writing the search and one the checker, would agree on every byte; that a checker which keeps to the document cannot accept a certificate that proves nothing, so assume a hostile one; that every number is right; that the requirements can be met together; and that each planted fault would make its test fail.
- Tests and layout are in scope here, as WORKFLOW.md U-C10 says. The code is not written, or not finished, and is not under review.
- Out of scope: the changelog, anything in docs/reviews/, any account of what changed, style, and bookkeeping. Do not read docs/reviews/ or any *_CHANGELOG.md.
- Citations follow WORKFLOW.md's Citations row. A missing line number is not a finding.
- A decision recorded in the document's Provenance is settled. Re-open it only with fresh evidence that its reason no longer holds.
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

I found one defect in the Implementation Prompt’s fault tests. The checked constants and certificate layout revealed no further defect.

## Findings

| # | Severity (H/M/L) | Section | Issue | Proposed action |
|---|---|---|---|---|
| 1 | M | docs/0003 §2, §4 (K6) | §2 requires refusal for a departure from the fixed table, identified by its SHA-256. Changing a table point to lie outside the disc also changes that hash. The checker can therefore refuse the K6 fixture even when the disc-radius test is removed, so that planted fault does not make K6 fail. | Make the K6 fixture alter a decoded point after table identification, then verify that removing only the radius test makes the test fail. |

## Checked, no change

The table has 96 correctly formatted lines, matches the stated hash, and its points satisfy the stated radius. The stated \(r_0\) and angle half-widths satisfy their inequalities. I found no further defect in the tree encoding or closed-box acceptance rules.

## Proposed edits

Revise K6’s outside-disc fixture as described in finding 1.

## Unresolved

None.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. **Adopted.** The hash was given so that two readers have the same table. §1 did not say whether the checker tests it. It does not: it tests each
   point, which is what the proof needs, and K6 hands it a table with a point outside the disc.

## Status

Tripwire: no mechanism added or removed (U-T1). The finding is a consequence of round 1's fix to §1 (U-T2). Length 108 -> 109 lines (U-T3).

Round 2: 1 finding (0H-1M-0L), 1 applied, 0 declined. Series total: 4.

Findings: 2 rounds: 0/2/1 -> 0/1/0
