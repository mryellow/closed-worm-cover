---
title: 0003 Implementation prompt for the certificate and its checker, round 8
target: docs/0003_CHECKER_PROMPT.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c169-c2ce-7af3-b227-eb95ee03faf6)
previous: docs/reviews/20261229-015-checker-prompt-round7.md
mode: fresh
---

# 0003 Implementation prompt for the certificate and its checker, round 8

## Exact request sent to Codex

```text
Review docs/0003_CHECKER_PROMPT.md in this repository. Read-only: propose, do not edit.

SCOPE
- The document is the Implementation Prompt for docs/0002_CERTIFICATE_AND_CHECKER.md, which rests on docs/0001_BOUND_ARGUMENT.md. Both are settled: read them, and do not review them. It decides the layout of the files, what the programs have to do, their tests with the faults planted in them, and the order of the work.
- Check that two people who read only these three documents, one writing the search and one the checker, would agree on every byte of a certificate; that a checker which keeps to the document cannot accept a certificate that proves nothing, so assume a hostile one; that every number is right; that the requirements can be met together; and that each planted fault would make its test fail.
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

Read-only review of `docs/0003` against `docs/0001` and `docs/0002`. I found no verified defect in the certificate format, checker requirements, numbers, work order, or planted-fault tests.

## Findings

None.

## Checked, no change

- The certificate fields and tree bytes have a defined interpretation, including part numbering and end-of-file checks.
- The stated angle widths cover the required ranges. The disc table has the stated hash, 96 points, and no point outside the stated radius.
- The start conditions have room for the listed targets. Each planted fault has a corresponding required refusal or comparison.

## Proposed edits

None.

## Unresolved

The tests and their mutation runs await implementation; code was outside this review.

## Verdict

CONVERGED

## Post-review verification (Claude)

No findings, on the confirmation round. The series has converged (U-S8, U-P9). Part B was applied again before the status change (U-G4): R2 is AC-3, R3 and
R4 are AC-2, and §5's gaps are in the search only (AC-4).

## Status

Tripwire: no mechanism added or removed (U-T1). No findings, so no clustering (U-T2). Length 112 lines, unchanged (U-T3).

Round 8: 0 findings (0H-0M-0L), 0 applied, 0 declined. Series total: 9.

Findings: 8 rounds: 0/2/1 -> 0/1/0 -> 0/1/0 -> 0/1/1 -> 0/1/0 -> 0/0/1 -> 0/0/0 -> SETTLED 0/0/0
