---
title: 0003 Implementation prompt for the certificate and its checker, round 6
target: docs/0003_CHECKER_PROMPT.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c163-2740-7c61-a8ab-d5fad84cf831)
previous: docs/reviews/20261229-013-checker-prompt-round5.md
mode: fresh
---

# 0003 Implementation prompt for the certificate and its checker, round 6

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

The certificate format and numerical constants checked out. I found one byte-level ambiguity in the checker’s output.

## Findings

| # | Severity (H/M/L) | Section | Issue | Proposed action |
|---|---|---|---|---|
| 1 | L | docs/0003 §3, R1 | Two conforming checkers can print different bytes: the `ACCEPTED` line does not fix the order or formatting of its values, and `REFUSED` leaves the reason and location format open. R1 also permits earlier output. | Specify the exact output grammar, including permitted preceding output, number formats, separators, and location format. |

## Checked, no change

The disc table’s hash, point count and radius checks match the prompt. The angle constants cover the required ranges; the listed widths produce valid half-sides. The tree rules require each referenced part and file to be checked, and the closed-box rules provide no apparent route for a hostile certificate to bypass the mathematical conditions. The planted faults describe failures the tests can be made to detect.

## Proposed edits

Define R1’s output bytes precisely.

## Unresolved

None.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. **Declined.** Nothing reads the line but a person. R1 fixes what it has to say, and the exit code is what a program goes by. A grammar for it would be
   a rule that no part of the proof uses. The reason is now in §7.

The request asked whether two people "would agree on every byte" and did not say of what (U-P3). From the next round it says "every byte of a certificate",
which is what was meant. The scope is the same.

## Status

Tripwire: no mechanism added or removed (U-T1). R1 had a finding in round 1, on the decimals; this one is not a consequence of that fix (U-T2). Length
111 -> 112 lines, for the reason in §7 (U-T3).

Round 6: 1 finding (0H-0M-1L), 0 applied, 1 declined. Series total: 9.

Findings: 6 rounds: 0/2/1 -> 0/1/0 -> 0/1/0 -> 0/1/1 -> 0/1/0 -> 0/0/1
