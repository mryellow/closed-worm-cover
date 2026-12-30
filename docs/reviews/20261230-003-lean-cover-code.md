---
title: 0008 code of the Lean proof of the small cover, round 1
target: lean/SmallCover, lean/ChallengeCover.lean, lean/SolutionCover.lean
date: 2026-12-30
reviewer: codex exec, gpt-6-sol, high, read-only (session id 01a2c6d4-84b0-7991-a2bf-618bd1fa0b0a)
previous: none
mode: fresh
---

# 0008 code of the Lean proof of the small cover, round 1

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

The reviewed proof files match the challenge statement. I found two low severity mismatches between the documented meaning of the numbers and the code. Neither affects the shipped certificate.

## Findings

| # | Severity (H/M/L) | File | Clause or statement it fails | What is wrong | Proposed action |
|---|---|---|---|---|---|
| 1 | L | `lean/SmallCover/Check.lean`, `lean/SmallCover/Table.lean` | `docs/0008` §7: the turn uses `i^q` | For `q ≥ 3`, the code treats every value as `q = 3`; for example, `q = 4` means a full turn in §7 but three quarter turns in the code. Every turn in the shipped certificate has `q = 0..3`. | Interpret `q` modulo 4 throughout the turn encoding. |
| 2 | L | `lean/SmallCover/Sound.lean` | Docstring: “The offsets of the pentagon, in units of 2^-20.” | The offsets use `10000 / (9850 · 2^20)` per unit. | State the full unit in the docstring. |

## Checked, no change

The two statement definitions match exactly. Mathlib’s `eVariationOn` and complex `volume` have the intended meanings; the curve and cover definitions have no vacuous case identified. The checker’s packed values are connected to the geometric vectors by proved lemmas, and its leaf result feeds the soundness proof. Across 20 generated files, I counted 59,092 leaves and 19,697 branches; sampled files use `good_of_check` with `by decide +kernel`. I found no proof bypass in the solution files. The `sorry` is in the challenge statement. No Lean or Lake command was run.

## Proposed edits

Apply the two actions in the findings. No files were edited.

## Unresolved

None.

## Verdict

CHANGES_PROPOSED

## Post-review verification (Claude)

1. Adopted as a comment. `Step.cq`, `Step.sq` and `Step.pack` do read a `q` over 3 as 3. The proof covers that reading, since the turn is still an isometry (`exists_turn` holds for every step), and the certificate has no such `q`. So no case is accepted
   wrongly, and the comment on `Step` now says how it is read. A test of `q` is not added: no theorem would need it.
2. Adopted. The comment now names the unit `gg`, which is 10000 / (9850 · 2^20).

## Status

Tripwire: no mechanism added or removed (U-T1). First round, so no clustering (U-T2). Two comments changed (U-T3).

Round 1: 2 findings (0H-0M-2L), 2 applied, 0 declined. Series total: 2.

Findings: 1 round: 0/0/2
