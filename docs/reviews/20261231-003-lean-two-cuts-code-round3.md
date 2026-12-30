---
title: 0010 code of the Lean proof of the cover with two cuts, round 3
target: lean/TwoCuts, lean/ChallengeTwoCuts.lean, lean/SolutionTwoCuts.lean, lean/certificate_two_cuts.py, lean/faults_two_cuts.sh
date: 2026-12-31
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c75d-59f0-7843-b198-b7588d45ed72)
previous: docs/reviews/20261231-002-lean-two-cuts-code-round2.md
mode: fresh
---

# 0010 code of the Lean proof of the cover with two cuts, round 3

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

The implementation matches docs/0010 §§2–11 in the files reviewed. The challenge definitions match the proof-side definitions, and the scoped proof files contain no unchecked proof shortcut.

## Findings

None.

## Checked, no change

The curve, cover, and area statement use the intended Mathlib notions. The support-function argument, six children, leaf checker, and area bound follow the design. The certificate contains 6,750 leaves in 1,315 parts across 48 files; every part is referenced once. The fault cases make the changes their names describe, and the script checks both refusal and a proof that the changed check is false.

## Proposed edits

None.

## Unresolved

Lean and the fault script were not run, as requested. Their runtime outcomes were therefore not independently confirmed in this review.

## Verdict

CONVERGED

## Post-review verification (Claude)

No findings. This ends the review of the code (U-I9).

## Status

Tripwire: no mechanism added or removed (U-T1). No findings, so no clustering (U-T2). No change (U-T3).

Round 3: 0 findings (0H-0M-0L), 0 applied, 0 declined. Series total: 3.

Findings: 3 rounds: 0/0/2 -> 0/0/1 -> SETTLED 0/0/0
