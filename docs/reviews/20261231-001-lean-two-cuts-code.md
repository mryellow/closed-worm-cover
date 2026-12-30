---
title: 0010 code of the Lean proof of the cover with two cuts, round 1
target: lean/TwoCuts, lean/ChallengeTwoCuts.lean, lean/SolutionTwoCuts.lean, lean/certificate_two_cuts.py, lean/faults_two_cuts.sh
date: 2026-12-31
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c750-3f90-78d3-8116-b5ab5e257530)
previous: docs/reviews/20261230-007-lean-two-cuts-round2.md
mode: fresh
---

# 0010 code of the Lean proof of the cover with two cuts, round 1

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

The theorem statement matches the intended closed curves, isometries and area measure. I found two low severity mismatches between the implementation and its stated design. The review was read-only; Lean and Lake were not run.

## Findings

| # | Severity (H/M/L) | File | Clause or statement it fails | What is wrong | Proposed action |
|---|---|---|---|---|---|
| 1 | L | [Area.lean](/home/user/closed-worm-cover/lean/TwoCuts/Area.lean:36) | docs/0010 §9: the specified outer hexagon \(S'\) adds \(2^{-20}\) of margin on all six sides | The area proof keeps the horizontal bounds exactly \(0\) and \(w₁\). The point \(x=w₁+2^{-21},\,y=3/20\) belongs to the specified \(S'\), but exceeds the bound used by `hex_sides`. The proof bounds a tighter outer hexagon and still proves the area theorem; it does not implement the stated \(S'\) argument. | Use the specified margins and recompute the rational corners and triangle bound. |
| 2 | L | [Facts.lean](/home/user/closed-worm-cover/lean/TwoCuts/Facts.lean:23) | Docstring: “F1, F2, F4 and F5” | The `Facts.conv` field records F2 only when the angle gaps sum to at most 32 steps. F2 in docs/0010 §5 covers sums below 1152. The broader support-function inequality is proved elsewhere in the scoped files, so this is a description error in `Facts`. | Say explicitly that `Facts` stores the restricted F2 used by the leaf checker. |

## Checked, no change

The challenge and implementation definitions agree. Mathlib’s `eVariationOn`, complex isometries and complex `volume` have the intended meanings here. I found no proof escape in the implementation: the `sorry` is confined to the challenge stub; the proof uses kernel `decide`, and the scoped options and attributes do not disable checking.

The certificate contains 6,750 leaves in 1,315 parts across 48 files. Its largest source file has 1,648 lines. The fault script plants 22 named cases and checks for an accepted control or a false check with one rejection error.

## Proposed edits

Apply the two actions in the findings. No files were changed.

## Unresolved

Lean and Lake were not run, as requested, so the fault cases’ runtime rejection was not observed in this review.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

Both findings are true, and both were seen in the files before they were fixed.

1. **Applied.** `Area.lean` kept the two sides whose normals are exact where they are. All six sides now have the margin 1/2^20 of §9, with new corners. The area of the outer hexagon is 0.1074747183, and Lean accepts the file again.
2. **Applied.** The docstring of `Facts` says that F2 is held where the two steps are at most 32 together.

Nothing the theorem says has changed.

## Status

Tripwire: no mechanism added or removed (U-T1). Two findings in two files with no common cause (U-T2). Both fixes restore what the design says (U-I8).

Round 1: 2 findings (0H-0M-2L), 2 applied, 0 declined. Series total: 2.
