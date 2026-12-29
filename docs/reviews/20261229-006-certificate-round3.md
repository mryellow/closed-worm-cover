---
title: 0002 The certificate and its checker, round 3
target: docs/0002_CERTIFICATE_AND_CHECKER.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c113-5ec1-7091-8d85-e90c348f2435)
previous: docs/reviews/20261229-004-certificate-round2.md
mode: fresh
---

# 0002 The certificate and its checker, round 3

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

I found no hostile certificate that passes the stated checks while leaving its named bound unproved. One feasibility claim is overstated.

## Findings

| # | Severity (H/M/L) | Section | Issue | Proposed action |
|---|---|---|---|---|
| 1 | L | `docs/0002 §6` | It describes a certificate “at 0.1023,” but §3 permits only \(A=k2^{-40}\), and 0.1023 is not such a value. The cited `spikes/0003-certificate/README.md` estimated size from sampled floating-point runs; it says no certificate was written and deeper branches may have been missed. The stated size and depth are therefore not established properties of a certificate. | Describe them as sampled estimates for a search near 0.1023. Reserve claims about an exact certificate for one that has been produced and checked. |

## Checked, no change

The π bounds, \(r_0<r\), body dimensions, and \(\varepsilon=2u\) allowance check out. The start, split, polygon, weight, rounding, and completion conditions supply the hypotheses used from `docs/0001 §3–§8`. I found no acceptance path that bypasses those conditions.

## Proposed edits

Qualify the size and depth statements in `docs/0002 §6` and distinguish the decimal search target from an encodable bound \(A\).

## Unresolved

The size and maximum depth of an exact accepted certificate remain unknown.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. **Adopted.** `spikes/0003-certificate` says that no certificate was written, that sizes are sampled, and that a deeper branch may have been
   missed. §6 stated them as facts. §4 also left open how a decimal target becomes a whole number of units.

## Status

Tripwire: no mechanism added or removed (U-T1). The finding is in §6, which had none before, and is not a consequence of an earlier fix (U-T2).
Length 90 -> 90 lines (U-T3).

Round 3: 1 finding (0H-0M-1L), 1 applied, 0 declined. Series total: 2.

Findings: 3 rounds: 0/1/0 -> 0/0/0 -> 0/0/1
