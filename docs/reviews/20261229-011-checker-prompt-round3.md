---
title: 0003 Implementation prompt for the certificate and its checker, round 3
target: docs/0003_CHECKER_PROMPT.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c154-e5de-7a92-ac8a-5d52115ef839)
previous: docs/reviews/20261229-010-checker-prompt-round2.md
mode: fresh
---

# 0003 Implementation prompt for the certificate and its checker, round 3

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

The numeric constants and the disc table check out. I found one interoperability defect in the Implementation Prompt.

## Findings

| # | Severity (H/M/L) | Section | Issue | Proposed action |
|---|---|---|---|---|
| 1 | M | `docs/0003 §3`; `docs/0002 §3` | “Taken far enough that κ ≤ u” permits different Taylor term counts and therefore different rounded vertices. At the reachable angle centre 1,720,363,008,000, with rectangle half-sides 94,942,829,058 and 179,935,077,886, nine and ten terms both meet κ ≤ u, but round one vertex’s y-coordinate to 96,044,988,377 and 96,044,988,376 respectively. Independent writers can evaluate the same certificate differently. | Specify one term count and an exact rounding rule, including ties, for reconstructed vertices. |

## Checked, no change

The table’s SHA-256 matches; all 96 points satisfy the stated radius test. The stated radius and angle half-width constants satisfy their required inequalities. I found no further contradiction in the file layout or the specified planted-fault checks.

## Proposed edits

Make turned-vertex reconstruction deterministic in `docs/0003 §3`.

## Unresolved

The planted faults cannot be run until the checker and tests are implemented.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. **Declined.** The observation is right: two checkers that both keep to `docs/0002` §3 may place a vertex one unit apart. It is not a defect.
   `docs/0001` §8 holds for any ṽ within ε of the true vertex, so each checker proves what it accepts. The files hold no vertices, so the
   bytes are the same. The two can differ in accepting only a box within their rounding of A, and the search leaves a gap of 10^-9 against less
   than 10^-10 (R5). A fixed count of terms would be a rule that no step of the proof needs. The reason is now in §7.

## Status

Tripwire: no mechanism added or removed (U-T1). The finding is in §3, which had one in round 1; it is not a consequence of a fix (U-T2). Length
109 -> 111 lines, for the reason in §7 (U-T3).

Round 3: 1 finding (0H-1M-0L), 0 applied, 1 declined. Series total: 5.

Findings: 3 rounds: 0/2/1 -> 0/1/0 -> 0/1/0
