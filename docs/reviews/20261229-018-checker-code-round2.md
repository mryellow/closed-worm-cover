---
title: 0003 code of the checker, round 2
target: checker/
date: 2026-12-29
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c187-c59c-74e2-ae9a-0ef4a66fb43d)
previous: docs/reviews/20261229-017-checker-code.md
mode: fresh
---

# 0003 code of the checker, round 2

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

I found no arithmetic path by which a static hostile certificate makes the checker print `ACCEPTED` without the stated bound. I found one refusal gap involving the disc table.

## Findings

| # | Severity (H/M/L) | File and function | Clause it fails | Input and what happens | Proposed action |
|---|---|---|---|---|---|
| 1 | M | [checker/src/certificate.rs](/home/user/something-useful/checker/src/certificate.rs), `check`; [checker/tests/start.rs](/home/user/something-useful/checker/tests/start.rs), `k6_a_table_with_a_point_outside_the_disc_is_refused` | `docs/0003` §1 requires both programs to read `disc96.txt`; §4 K6 says a table with a point outside the disc is refused. | The shipped release binary accepts `checker/target/tmp/k4`. After that binary is built, replace the table’s first line, `174992710000 0`, with `174992710001 0` and run the same certificate. `include_str!` makes the binary use its embedded old table, so it still accepts. K6 calls `read_table` directly and does not show that the executable refuses the changed file. | Read and validate the table file when checking a certificate; exercise K6 through the executable. |

## Checked, no change

- Compared `docs/0001` §§3–6 and §8 with the source term by term: shift and angle variables, cross product signs, same and different body expansions, remainders, the diagonal factor of two, weighted gradients, units, and conservative rounding.
- Checked head and tree parsing, part numbering and completion, thread results, panic handling, and exit status. The existing K1–K3, K5, and start test binaries passed; the release checker accepted the existing K4 fixture. These runs did not alter the repository.

## Proposed edits

Address finding 1 in the checker and its K6 test.

## Unresolved

None.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. **Declined.** The behaviour is as described and is not a defect. The table is built into the program, as r₀ is, so a file changed after the build is no
   input of the program. What it accepts rests on the table it holds, each point of which it tests on every run. A table with a point outside the
   disc, once built in, refuses every certificate, and K6 shows the test that does so. Reading the file at run time would add a path to find and
   a way for the program and its table to differ. The reason is now in `docs/0003` §7.

All three certificates were checked again with the code of this round, and are accepted.

## Status

Tripwire: no mechanism added or removed (U-T1). The finding is not in the code that round 1 changed (U-T2).

Round 2: 1 finding (0H-1M-0L), 0 applied, 1 declined. Series total: 2.

Findings: 2 rounds: 0/0/1 -> 0/1/0
