---
title: A convex cover of area less than 0.10996 in Lean, and how to check it
status: Closed
date: 2026-12-30
---

# A convex cover of area less than 0.10996 in Lean, and how to check it

## 1. The result

`ConvexCover.exists_area_lt`: some convex set in the plane, of Lebesgue measure less than 0.10996, contains a congruent copy, reflections allowed, of every closed curve of length 1.

Lean 4.36.0-rc2 accepts the proof with no `sorry`. It depends on `propext`, `Classical.choice` and `Quot.sound` only.

**What it rests on.** Lean's kernel, those three axioms, and that `lean/ChallengeCover.lean` (37 lines) says what is meant. The search, the certificate, the program that writes the certificate's files, and the authors are not trusted.

**What it does not say.** It is not the least area. The covers of area 0.107752 and 0.109077 of `spikes/0005-cover-loop` are not proved in Lean.

## 2. The parts

| Files in `lean/SmallCover/` | What they prove | `docs/0008` |
|---|---|---|
| `Shift.lean` | Lemma 1: when a turned curve can be shifted into the pentagon | §4 |
| `Plane.lean`, `Round.lean`, `Walk.lean`, `Mean.lean`, `Length.lean` | Lemma 2: what several inequalities force | §5 |
| `Check.lean` | The check, as the kernel evaluates it | §7, §9 |
| `Table.lean`, `Angle.lean`, `Sound.lean` | That a part which passes the check has a good path | §6, §7 |
| `Area.lean` | The area of the pentagon | §8 |
| `Certificate/`, `Certificate.lean` | The certificate: 454 theorems in 20 files, joined | §9 |

## 3. How to check it

```bash
cd lean && lake exe cache get && lake build SolutionCover
printf 'import SolutionCover\n#print axioms ConvexCover.exists_area_lt' | lake env lean --stdin
```

The files of the certificate need about 1.5 GB of memory each while they are checked. A build that is stopped goes on with the same command, and only the files it was in are lost.

To compare the proof with the statement, and replay it apart from the build: `lake comparator --config=comparator-cover.json` in `lean/`. To write the certificate's files again from the tree of `spikes/0005-cover-loop`: `python3 -I certificate_cover.py`.

## 4. Closure of the implementation

- **The kernel.** All 59,092 leaves are checked in 8.6 minutes on a laptop with 8 threads.
- **Planted faults.** `lean/faults_cover.sh` spoils one real part in twelve ways: a leaf with no weights, a changed weight, two vectors exchanged, one named twice, an order that starts late, two wrong centres, a step left out, another relation, a changed reflection, a turn out of
  range and another turn. The kernel refuses each, and accepts the part as it stands.
- **The statement.** Its definitions are word for word those of `lean/Challenge.lean`, apart from one sentence of a comment.
- **The comparator.** `lake comparator` builds both in a sandbox, finds the statement and the axioms in order, and replays the proof in Lean's kernel: "Your solution is okay!" It took 31 minutes on the same laptop.
- **Deviations.** The library uses `ConvexCover/Area.lean` for the area of a triangle, as well as the definitions. `docs/0008` §8 bounds the pentagon by three closed triangles. In Lean each of these lies in an open one that is larger by 1/100000, which the bound has room for.
- **Not done.** No second kernel was run. The registry's check was not run for this theorem.
