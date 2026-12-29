---
title: 0002 The certificate and its checker, round 5
target: docs/0002_CERTIFICATE_AND_CHECKER.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c119-9893-7bf3-9cbe-a66ea91e049a)
previous: docs/reviews/20261229-007-certificate-round4.md
mode: fresh
---

# 0002 The certificate and its checker, round 5

## Exact request sent to Codex

```text
Review docs/0002_CERTIFICATE_AND_CHECKER.md in this repository. Read-only: propose, do not edit.

SCOPE
- The document decides what a certificate of a search holds and what a separate checker accepts, so that an accepted certificate proves the bound it names. Its section 1 says what it decides. It relies on docs/0001_BOUND_ARGUMENT.md, which is settled for this review: read it, and check that this document meets every hypothesis it needs.
- Try to break it. Assume a hostile certificate and look for one that every stated test accepts although the bound it names is false or not established. Check each number and constant, and that whole numbers of the stated size and rounding suffice for every step. The acceptance criteria are in WORKFLOW.md, Part B, "Acceptance criteria: something-useful".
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

The stated acceptance rules support the bound they name. I found no certificate that passes those rules while leaving the bound unestablished.

## Findings

None.

## Checked, no change

The initial box covers the placements required by `docs/0001 §3`. The closed-box rules meet the hypotheses of `docs/0001 §4–§6`, and the rounding allowance meets `docs/0001 §8`. I also checked the π bounds, radius inequality, ε budget, and cited size estimates.

## Proposed edits

None.

## Unresolved

None.

## Verdict

CONVERGED

## Post-review verification (Claude)

No findings, on the confirmation round. The series has converged (U-S8, U-P9).

Part B was applied again before the status change (U-G4). AC-1: the certificate holds the tree, weights and lists, and the checker works out or tests
the rest. AC-2: §3 gives every rounded value a bound and a direction. AC-3: one place prints the result, and anything else is a refusal. AC-4: the
search's gap is no part of §5. AC-5: every inequality of §5 is in `docs/0001`; the bounds for π are in §3 with their derivation.

## Status

Tripwire: no mechanism added or removed (U-T1). No findings, so no clustering (U-T2). Length 90 lines, unchanged (U-T3).

Round 5: 0 findings (0H-0M-0L), 0 applied, 0 declined. Series total: 2.

Findings: 5 rounds: 0/1/0 -> 0/0/0 -> 0/0/1 -> 0/0/0 -> SETTLED 0/0/0
