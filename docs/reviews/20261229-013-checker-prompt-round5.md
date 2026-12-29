---
title: 0003 Implementation prompt for the certificate and its checker, round 5
target: docs/0003_CHECKER_PROMPT.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c15e-93c0-7ab0-ad31-1f54cefae846)
previous: docs/reviews/20261229-012-checker-prompt-round4.md
mode: fresh
---

# 0003 Implementation prompt for the certificate and its checker, round 5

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

The certificate checks in docs/0003 are consistent with the settled argument and checker design. I found one byte-format ambiguity.

## Findings

| # | Severity (H/M/L) | Section | Issue | Proposed action |
|---|---|---|---|---|
| 1 | M | docs/0003 §2 | `part-n`, “n in decimal,” does not rule out leading zeros. A search could write `part-00` for part 0 while a checker looks for `part-0`; both could follow that wording and disagree on the certificate’s bytes. | Require canonical ASCII names `part-0`, `part-1`, …, with no leading zeros. |

## Checked, no change

The disc file matches its stated SHA-256; all 96 points pass the radius check. The π bounds, starting angle half-widths, radius constant, target conversions, and vertex-rounding allowance check out. I found no route through the stated acceptance conditions for a hostile certificate to establish an unsupported bound. Each planted fault has a specified test outcome; the actual mutation runs remain implementation work.

## Proposed edits

Specify the canonical part filename spelling in docs/0003 §2.

## Unresolved

None.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. **Adopted.** §2 rules out leading zeros for `head` and not for the names of parts. The other places where §2 writes a number are single bytes or
   the two bytes of a weight, whose order is given (U-G6).

## Status

Tripwire: no mechanism added or removed (U-T1). The finding is in §2, which had one in rounds 1 and 2 on the table; it is not a consequence of a
fix (U-T2). Length 111 lines, unchanged (U-T3).

Round 5: 1 finding (0H-1M-0L), 1 applied, 0 declined. Series total: 8.

Findings: 5 rounds: 0/2/1 -> 0/1/0 -> 0/1/0 -> 0/1/1 -> 0/1/0
