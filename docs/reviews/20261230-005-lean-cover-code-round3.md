---
title: 0008 code of the Lean proof of the small cover, round 3
target: lean/SmallCover, lean/ChallengeCover.lean, lean/SolutionCover.lean
date: 2026-12-30
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c6db-ef1c-7b72-8c90-66a5913f30c0)
previous: docs/reviews/20261230-004-lean-cover-code-round2.md
mode: fresh
---

# 0008 code of the Lean proof of the small cover, round 3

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
- lean/ConvexCover/ is the implementation of another design, docs/0005, a lower bound for the area of every convex cover. It is settled and out of scope, its comments included, except for one question: whether its definitions are those of ChallengeCover.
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

The read-only review found no defect in the statement, proof boundary, checker, certificate, or factual comments.

## Findings

None.

## Checked, no change

The definitions in `ChallengeCover.lean` match `ConvexCover/Defs.lean`. Mathlib’s variation, complex-plane volume, and isometry equivalence support the stated mathematical meanings. The proof files contain no `sorry`, axioms, `native_decide`, or check-disabling option; the `sorry` is confined to the challenge statement.

The certificate contains 59,092 leaves and 19,697 branches. All 454 part theorems use `good_of_check` with kernel `decide`. The largest source file has 4,845 lines. I also checked the relation constants, corner incidences, area bounds, and sampled generated parts. Each scripted comparison rejected a planted fault.

## Proposed edits

None.

## Unresolved

Lean and Lake were not run, as requested. The reported proof acceptance and axiom list were taken as given.

## Verdict

CONVERGED

## Post-review verification (Claude)

No findings. This ends the review of the code (U-I9).

## Status

Tripwire: no mechanism added or removed (U-T1). No findings, so no clustering (U-T2). No change (U-T3).

Round 3: 0 findings (0H-0M-0L), 0 applied, 0 declined. Series total: 3.

Findings: 3 rounds: 0/0/2 -> 0/0/1 -> SETTLED 0/0/0
