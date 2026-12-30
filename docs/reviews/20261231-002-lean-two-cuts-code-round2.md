---
title: 0010 code of the Lean proof of the cover with two cuts, round 2
target: lean/TwoCuts, lean/ChallengeTwoCuts.lean, lean/SolutionTwoCuts.lean, lean/certificate_two_cuts.py, lean/faults_two_cuts.sh
date: 2026-12-31
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c756-8deb-77d3-9eb3-7195d252a1ca)
previous: docs/reviews/20261231-001-lean-two-cuts-code.md
mode: fresh
---

# 0010 code of the Lean proof of the cover with two cuts, round 2

## Exact request sent to Codex

```text
Review the Lean proof of the cover with two cuts in lean/ of this repository. Read-only: propose, do not edit.

SCOPE
- This is an implementation review (WORKFLOW.md, U-I8). Check lean/ChallengeTwoCuts.lean, lean/SolutionTwoCuts.lean, lean/TwoCuts.lean, lean/TwoCuts/, lean/certificate_two_cuts.py, lean/faults_two_cuts.sh, lean/comparator-two-cuts.json and lean/lakefile.toml against the design they implement, docs/0010_LEAN_TWO_CUTS.md, and against nothing else. The design is settled and is not under review.
- Lean has accepted the proof of ConvexCover.exists_area_lt_two_cuts, with the axioms propext, Classical.choice and Quot.sound. Do not run lake or lean: this machine is short of memory. So the review is about what Lean cannot tell:
  1. lean/ChallengeTwoCuts.lean: does each definition and the theorem say what a mathematician means by it, and what docs/0010 section 2 says? Look for a definition that is weaker or stronger than it reads, a vacuous case, a wrong use of a Mathlib notion (eVariationOn, IsometryEquiv, volume on the complex numbers, ENNReal.ofReal).
  2. The other files: anything that would let a false theorem be accepted, such as an axiom, a sorry, native_decide, an option or attribute that switches off a check, or a definition in lean/ConvexCover/Defs.lean, which the proof uses, that differs from the one in ChallengeTwoCuts.
  3. The design's own claims (docs/0010 sections 3 to 11): is each true of the Lean files and of the certificate? The files in lean/TwoCuts/Certificate/ are large and written by a program: sample them, and count, do not read them whole.
  4. The comments and docstrings: is each statement of fact true of the code beside it?
  5. lean/faults_two_cuts.sh: does each case spoil what its name says, and would the script notice a case that is not refused, or that fails for another reason?
- lean/ConvexCover/ and lean/SmallCover/ are the implementations of other designs. They are settled and out of scope, their comments included, except for one question: whether the definitions of ConvexCover/Defs.lean are those of ChallengeTwoCuts.
- A finding names the clause of docs/0010, or the statement of fact, that the files fail. Anything else is an observation: put it under Unresolved.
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

Read-only review found one mismatch with the settled design. I found no apparent way for the solution to accept a false theorem.

## Findings

| # | Severity (H/M/L) | File | Clause or statement it fails | What is wrong | Proposed action |
|---|---|---|---|---|---|
| 1 | L | `lean/TwoCuts/Check.lean` | `docs/0010` §8: a row the path does not have “counts for nothing” | `row 0 7` is treated as W’s sole row, although W has only row 0. In the shipped certificate, changing a W row index from 0 to 7 in part 925 leaves the leaf check unchanged. | Make out-of-range row indices contribute nothing; add a planted fault for this case. |

## Checked, no change

The challenge statement uses Mathlib’s polygonal variation, plane isometries including reflections, and Lebesgue volume on `ℂ` as described. Its definitions match `ConvexCover/Defs.lean`. The solution’s proof path has no `sorry`, axiom, `native_decide`, or check-disabling option; the `sorry` is in the challenge stub.

The certificate parses as 6,750 leaves in 1,315 parts across 48 files. Its existing row references are valid, and all reviewed Lean source files use `module` and stay below 10,000 lines. The rational area bound is within the interval stated in §9.

## Proposed edits

Guard each child’s valid row indices in the leaf checker and adjust its soundness proof. Add an out-of-range-row case to `faults_two_cuts.sh`.

## Unresolved

Lean, Lake, and the fault script were not run, as requested. Their runtime outcomes were therefore not independently verified.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

The finding is true. The proof was sound: the row that such a number stood for is a true one. But §8 says that it counts for nothing.

1. **Applied.** `Check.lean` has the number of rows of each child, and `addStep` leaves out a row past the last. `Sums.lean` proves the case. `faults_two_cuts.sh` has a case for it, `row-past-its-child`, and its unspoiled part, `row-asis`. Before the fix that case was run against the old check, which accepted it. The script can now run some of its cases alone.

## Status

Tripwire: no mechanism added or removed (U-T1). One finding, not in an area that round 1 touched (U-T2). The fix restores what the design says (U-I8).

Round 2: 1 finding (0H-0M-1L), 1 applied, 0 declined. Series total: 3.
