---
title: 0008 code of the Lean proof of the small cover, round 2
target: lean/SmallCover, lean/ChallengeCover.lean, lean/SolutionCover.lean
date: 2026-12-30
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c6d8-3a49-7fe3-a079-c855c079fca5)
previous: docs/reviews/20261230-003-lean-cover-code.md
mode: fresh
---

# 0008 code of the Lean proof of the small cover, round 2

## Exact request sent to Codex

```text
Review the Lean proof of the small cover in lean/ of this repository. Read-only: propose, do not edit.

SCOPE
- This is an implementation review (WORKFLOW.md, U-I8). Check lean/ChallengeCover.lean, lean/SolutionCover.lean, lean/SmallCover.lean, lean/SmallCover/, lean/certificate_cover.py, lean/comparator-cover.json and lean/lakefile.toml against the design they implement, docs/0008_LEAN_COVER.md, and against nothing else. The design is settled and is not under review.
- Lean has accepted the proof of ConvexCover.exists_area_lt, with the axioms propext, Classical.choice and Quot.sound. Do not run lake or lean: this machine is short of memory. So the review is about what Lean cannot tell:
  1. lean/ChallengeCover.lean: does each definition and the theorem say what a mathematician means by it, and what docs/0008 section 2 says? Look for a definition that is weaker or stronger than it reads, a vacuous case, a wrong use of a Mathlib notion (eVariationOn, IsometryEquiv, volume on the complex numbers, ENNReal.ofReal).
  2. The other files: anything that would let a false theorem be accepted, such as an axiom, a sorry, native_decide, an option or attribute that switches off a check, or a definition in lean/ConvexCover/Defs.lean, which the proof uses, that differs from the one in ChallengeCover.
  3. The design's own claims about the check (docs/0008 sections 7, 9 and 10): is each true of lean/SmallCover/Check.lean and of the certificate? The files in lean/SmallCover/Certificate/ are large and written by a program: sample them, and count, do not read them whole.
  4. The comments and docstrings: is each statement of fact true of the code beside it?
- A finding names the clause of docs/0008, or the statement of fact, that the files fail. Anything else is an observation: put it under Unresolved.
- Out of scope: style, naming, speed, the changelogs, docs/reviews/, index or bookkeeping. Do not read docs/reviews/ or any *_CHANGELOG.md.
- Verify each claim against the files before you report it. You may read Mathlib under lean/.lake/packages/mathlib. You may compute with python3, without writing files in the repository. Report real defects only, not matters of taste.

OUTPUT, in exactly this shape:
## Summary
## Findings
A table: # | Severity (H/M/L) | File | Clause or statement it fails | What is wrong | Proposed action. Write "None." if there are none.
## Checked, no change
## Proposed edits
## Unresolved
## Verdict
One line: CONVERGED or CHANGES_PROPOSED
```

## Review report (Codex final message)

## Summary

The proof-side statement matches `ChallengeCover.lean`. I found one inaccurate docstring; no trust-affecting issue in the reviewed implementation.

## Findings

| # | Severity (H/M/L) | File | Clause or statement it fails | What is wrong | Proposed action |
|---|---|---|---|---|---|
| 1 | L | `lean/ConvexCover/Defs.lean` | “A set that needs no reflections is a cover in this sense too, so the bound holds for it as well.” | The first implication holds, but the area bound does not follow for that set. The whole plane needs no reflections and has infinite area. | Say only that a cover needing no reflections satisfies `IsConvexCover`. |

## Checked, no change

The two definitions and theorem proposition match between challenge and solution. Mathlib’s variation and complex volume definitions support their stated meanings. The certificate check derives its vectors and radius, checks order and partial sums, and has no trust-affecting declarations in the reviewed proof modules. Counts match 59,092 leaves and 19,697 branches; all 454 part theorems are referenced. An independent rational calculation puts the pentagon area at approximately 0.109950249.

## Proposed edits

Correct the docstring in `lean/ConvexCover/Defs.lean`. No files were edited.

## Unresolved

None. Lean and Lake were not run, as requested.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. Declined. `lean/ConvexCover/Defs.lean` belongs to the proof of `docs/0005`, where "the bound" is that every convex cover has area more than 0.1004. For a cover that needs no reflections that bound does hold. `docs/0008` §10 says that the files of that proof are not changed. In
   `lean/ChallengeCover.lean`, where the sentence would be false, it does not stand. The request did not say that this file is of another design, so its scope is stated in the next one.

## Status

Tripwire: no mechanism added or removed (U-T1). The finding is in no file of the round before, and not a consequence of its fixes (U-T2). No change (U-T3).

Round 2: 1 finding (0H-0M-1L), 0 applied, 1 declined. Series total: 3.

Findings: 2 rounds: 0/0/2 -> 0/0/1
