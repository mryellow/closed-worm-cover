---
title: 0003 Implementation prompt for the certificate and its checker, round 1
target: docs/0003_CHECKER_PROMPT.md
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c14d-22f8-70e0-a8af-e5520749d84a)
previous: none
mode: fresh
---

# 0003 Implementation prompt for the certificate and its checker, round 1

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

The certificate’s core acceptance checks are consistent with the settled argument. I found three defects in the implementation prompt: two byte-level ambiguities and one planted fault that can leave its test passing.

## Findings

| # | Severity (H/M/L) | Section | Issue | Proposed action |
|---|---|---|---|---|
| 1 | M | `docs/0003 §1–2` | The 96 coordinates of `checker/disc96.txt` are not fixed. At index 0, both `(r₀, 0)` and `(r₀−1, 0)` meet the stated description and disc test, but produce different bytes. The text-file encoding is also unspecified. | Give the canonical 96 integer pairs and exact text encoding. |
| 2 | M | `docs/0003 §4`, K5 | Removing the last Taylor term need not break the claimed bound. An implementation using 12 terms complies with `docs/0002 §3`; after removing its last term, the remainder at the largest specified angle is below `0.000021u` for cosine and `0.000002u` for sine, still within κ = `u` after nearest-unit rounding. K5 can therefore pass on this planted fault. | Plant a deletion that crosses κ at a specified boundary case, or fix the term count and verify that its last-term deletion crosses κ. |
| 3 | L | `docs/0003 §3`, R1 | “Decimal rounded down” gives no number of decimal places. For the 0.1023 target, the exact fraction is `0.102300000000468571670353412628173828125`; `0.1023` and `0.102300000000` are both rounded-down renderings. Implementers can print different bytes while following R1. | Specify the decimal precision and formatting. |

## Checked, no change

The radius and angle constants, rectangle widths, and ε penalty check numerically. The required positive cross products, winding test, exact weight sum, tree coverage, and end-of-file checks block a vacuous closed box when applied as stated.

## Proposed edits

Fix the table bytes and output format, and make K5’s planted deletion a known violation of its stated error bound.

## Unresolved

The planted-fault tests cannot be run until their code exists.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. **Adopted.** The table is a file in the repository, and §1 called it only "near" the angles. §1 now says that the file is the table, gives its form, and
   fixes it by its SHA-256.
2. **Adopted.** With 12 terms the last one is far below κ. The planted fault is now a cut to five terms, whose remainder at the largest angle is
   about 2.5e-5.
3. **Adopted.** Ten decimals.

Found by the author in the same reading: K1 compared with the hull, which a list usually lies well inside, so that leaving out the rests need not
show (`verification/formulas.py` had the same weakness before it compared with the list's own area). K1 now compares with the lists' own area.

The raw log shows no read of a round record or the changelog.

## Status

Tripwire: no mechanism added or removed (U-T1). First round, so no clustering (U-T2). Length 107 -> 108 lines (U-T3).

Round 1: 3 findings (0H-2M-1L), 3 applied, 0 declined. Series total: 3.

Findings: 1 round: 0/2/1
