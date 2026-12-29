---
title: The bound 0.1004 in Lean, and how to check it
status: Closed
date: 2026-12-29
---

# The bound 0.1004 in Lean, and how to check it

## 1. The result

`ConvexCover.area_gt`: every convex set in the plane that contains a congruent copy, reflections allowed, of every closed curve of length 1 has Lebesgue measure more
than 0.1004.

Lean 4.36.0-rc2 accepts the proof with no `sorry`. It depends on `propext`, `Classical.choice` and `Quot.sound` only.

**What it rests on.** Lean's kernel, those three axioms, and that `lean/Challenge.lean` (37 lines) says what is meant. The search, the certificate, the program that writes the
certificate's files, and the authors are not trusted.

## 2. The parts

| Files in `lean/ConvexCover/` | What they prove | `docs/0005` |
|---|---|---|
| `Curves.lean` | The three curves have length exactly 1 | §3 |
| `Placement.lean` | A cover can be moved so that five numbers give the position of its curves | §4 |
| `Area.lean` | The area of a list that winds once | §5 |
| `Check.lean`, `Sound.lean`, `Walk.lean` | The check, and that a certificate that passes it proves the bound over its box | §6, §7 |
| `Main.lean` | Far placements, and from the starting box to every cover | §4 |
| `Certificate/`, `Certificate.lean` | The certificate: 328 theorems in 21 files, joined | §7, §8 |

That is 1570 lines written as a proof, with `Solution.lean`, and 11958 lines written by `certificate.py`.

## 3. How to check it

The commands for the build are in the README. To write the certificate's files again:

```bash
cd lean && python3 certificate.py ../spikes/0004-lean/results/certificate-0.1004.txt
```

To compare the solution with the challenge, and replay the proof apart from the build: `lake comparator` in `lean/`.

## 4. Closure of the implementation

- **The kernel.** All 4,842 closed boxes are checked in 69 s with six threads, or about 6 minutes of processor time. A file needs about 0.6 GB.
- **Planted faults.** In one real part, a changed weight, a lost item, two items exchanged, another variable to halve, a variable that does not exist, an empty list of
  polygons and a wider box are each refused by the kernel. The part as it stands is accepted. So is a list once round the disc, and one twice round is refused.
- **The statement.** Printed in full detail, the definitions and the theorem are the same in `Challenge` and `Solution`. At first they were not: the two files
  found different proofs that ℂ has finite dimension, because their imports differed.
- **The comparator.** `lake comparator` builds both in a sandbox, finds the statement and the axioms in order, and replays the proof in Lean's kernel: "Your solution
  is okay!" It took 19 minutes on one thread, on a busy machine, and 3.4 GB.
- **A second kernel.** `con-ron`, run by itself on an export of the proof, accepts all 46,651 declarations, those of Mathlib that are used included, in
  5 minutes with four threads and 2.2 GB. It was not run through the comparator.
- **The registry's check.** Palomar's own workflow, in `full` mode at its commit `e6254ae`, passed on GitHub for commit `a984c93` on 2026-12-30, in 15 minutes
  ([run](https://github.com/mryellow/closed-worm-cover/actions/runs/52535339416)). It fails unless its comparator, with Lean's kernel, and `con-ron` both accept. Its
  report can be downloaded only when signed in to GitHub, and has not been read, so any warnings in it are not known here.
- **Deviations.** The design's lists are written for the kernel with their neighbours on the disc left out, as `docs/0005` §7 says. Nothing else differs.
