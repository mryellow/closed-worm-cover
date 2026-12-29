---
title: 0003 code of the checker, round 3
target: checker/
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c18b-508f-7ce3-9a0f-5dabf2183d48)
previous: docs/reviews/20261229-018-checker-code-round2.md
mode: fresh
---

# 0003 code of the checker, round 3

## Exact request sent to Codex

```text
Review the code of checker/ in this repository. Read-only: propose, do not edit.

SCOPE
- This is an implementation review (WORKFLOW.md, U-I8). Check the code against its Implementation Prompt, docs/0003_CHECKER_PROMPT.md, and the design it cites, docs/0002_CERTIFICATE_AND_CHECKER.md and docs/0001_BOUND_ARGUMENT.md, and against nothing else. Those documents are settled and are not under review.
- checker/src is the trusted part of a computer-assisted proof: if it prints ACCEPTED, the bound must be proved. Read every line of it. Derive each formula of docs/0001 sections 3 to 6 and 8 yourself and compare it with the code term by term: signs, factors of two, units (the code uses several), the direction of every rounding, the width of every product in i128, and which variables belong to which body. Then assume a hostile certificate and look for one that it accepts although docs/0002 section 5 does not allow it. Then the threads, the panics, the reading of files and the exit code.
- Read the tests and planted.py: a test that does not show what docs/0003 section 4 says it shows is a finding.
- A finding names the clause that the code fails, and an input that the shipped code can be given today for which it does the wrong thing. For a test, it names what docs/0003 section 4 says the test shows and that it does not show. Anything else is an observation: put it under Unresolved.
- The search in search/ is not trusted and is not under review.
- Out of scope: style, naming, the changelogs, docs/reviews/, index or bookkeeping. Do not read docs/reviews/ or any *_CHANGELOG.md.
- Verify each claim against the files before you report it. You may compute with python3, without writing files in the repository. Report real defects only, not matters of taste.

OUTPUT, in exactly this shape:
## Summary
## Findings
A table: # | Severity (H/M/L) | File and function | Clause it fails | Input and what happens | Proposed action. Write "None." if there are none.
## Checked, no change
## Proposed edits
## Unresolved
## Verdict
One line: CONVERGED or CHANGES_PROPOSED
```

## Review report (Codex final message)

## Summary
Read every line of `checker/src` and inspected the tests and `planted.py` against the three scoped documents. This was a read-only review.

## Findings
None.

## Checked, no change
The starting box and reach tests, every expansion term in docs/0001 §§3–6 and §8, rounding directions, units, product widths, body indices, hostile certificate parsing, thread completion, panic handling, file consumption, and exit code agree with the scoped requirements. The tests and planted faults match the claims in docs/0003 §4.

## Proposed edits
None.

## Unresolved
The tests and planted faults were inspected but not executed in this read-only review.

## Verdict
CONVERGED

## Post-review verification (Claude)

No findings, so the implementation review ends here (U-I9). The closure is `docs/0004`.

## Status

Tripwire: no mechanism added or removed (U-T1). No findings, so no clustering (U-T2).

Round 3: 0 findings (0H-0M-0L), 0 applied, 0 declined. Series total: 2.

Findings: 3 rounds: 0/0/1 -> 0/1/0 -> SETTLED 0/0/0
