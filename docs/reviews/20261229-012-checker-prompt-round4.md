---
title: 0003 Implementation prompt for the certificate and its checker, round 4
target: docs/0003_CHECKER_PROMPT.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c158-f1cb-7dd2-825a-d62668f06dca)
previous: docs/reviews/20261229-011-checker-prompt-round3.md
mode: fresh
---

# 0003 Implementation prompt for the certificate and its checker, round 4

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

The certificate layout and checked numeric constants are consistent. Two claims about verification need correction.

## Findings

| # | Severity (H/M/L) | Section | Issue | Proposed action |
|---|---|---|---|---|
| 1 | M | docs/0003 §4, K1 | K1 requires the lists evaluated on the **true** bodies to exceed A and stay below the true hull. Acceptance establishes the list bound for **rounded** bodies; docs/0001 §8 transfers it to the true **hull**, not to those same lists on true bodies. | Compare rounded-list areas with the rounded hull, and compare the true hull with A. |
| 2 | L | docs/0003 §7 | The 10^-9 search margin concerns area. It cannot ensure that two permitted vertex roundings both pass a nearly tight cross-product check in docs/0002 §5. The claim that both checkers accept does not follow. | State that either rounding gives a sound result *if its checker accepts*; remove the acceptance guarantee. |

## Checked, no change

The disc table matches its stated SHA-256, has 96 newline-ended points, and passes the radius test. The angle constants cover the required ranges; the stated r₀ inequality and ε cost also check out. The certificate byte layout yielded no verified defect.

## Proposed edits

Revise K1’s oracle and narrow the acceptance claim in §7 as described above.

## Unresolved

None.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. **Adopted.** Lemma 2 passes from the rounded hull to the true hull. The same list on the true bodies may be below its area on the rounded ones by
   a few units of ε, so K1 as written could fail for a right checker. K1 now takes the lists on the rounded bodies, and the true hull against A.
2. **Adopted.** The gap covered condition 4 and not condition 2. The sentence goes, and the search leaves the same gap in condition 2, so that a
   certificate is not lost to a unit of rounding there.

## Status

Tripwire: no mechanism added or removed (U-T1). Finding 2 is a consequence of round 3's text in §7; finding 1 of round 1's change to K1 (U-T2).
Length 111 -> 111 lines (U-T3).

Round 4: 2 findings (0H-1M-1L), 2 applied, 0 declined. Series total: 7.

Findings: 4 rounds: 0/2/1 -> 0/1/0 -> 0/1/0 -> 0/1/1
