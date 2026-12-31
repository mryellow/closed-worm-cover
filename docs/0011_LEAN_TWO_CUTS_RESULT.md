---
title: A convex cover of area less than 0.1075 in Lean, and how to check it
status: Closed
date: 2026-12-31
---

# A convex cover of area less than 0.1075 in Lean, and how to check it

## 1. The result

`ConvexCover.exists_area_lt_two_cuts`: some convex set in the plane, of Lebesgue measure less than 0.1075, contains a congruent copy, reflections allowed, of every closed curve of length 1.

Lean 4.36.0-rc2 accepts the proof with no `sorry`. It depends on `propext`, `Classical.choice` and `Quot.sound` only.

The set is a hexagon: a parallelogram with an angle of 85° and two opposite corners cut by parallel lines. The hexagon and the tree of cases are from `TWO.md` of the sister repository [closed-worm-criterion](https://github.com/mryellow/closed-worm-criterion). Here they are proved.

![The hexagon with five closed curves in it, and the parallelogram that it is cut from](images/hexagon.svg)

**What it rests on.** Lean's kernel, those three axioms, and that `lean/ChallengeTwoCuts.lean` (37 lines) says what is meant. `TWO.md`, the certificate, the program that writes the certificate's files, and the authors are not trusted.

**What it does not say.** It is not the least area. It says nothing of covers with no reflections. The cover of area 0.106901 of the sister repository is not proved in Lean.

## 2. The parts

| Files in `lean/TwoCuts/` | What they prove | `docs/0010` |
|---|---|---|
| `Shift.lean` | Lemma 1: when a turned curve can be shifted into the hexagon | §4 |
| `Support.lean`, `Turn.lean` | F1, F2 and F3: the facts about the support function | §5 |
| `Start.lean` | Where the angles start, the six children, and that the hexagon is a cover if the empty path is closed | §4, §6, §7 |
| `Facts.lean` | What a step says, and the branch | §7 |
| `Const.lean`, `Check.lean` | The numbers, and the check as the kernel evaluates it | §3, §8, §10 |
| `Sines.lean`, `Pack.lean`, `Sums.lean`, `Sound.lean` | That a part which passes the check has a closed path | §8, §10 |
| `Area.lean` | The area of the hexagon | §9 |
| `Certificate/`, `Certificate.lean` | The certificate: 1,315 theorems in 48 files, joined | §10 |

## 3. How to check it

```bash
cd lean && lake exe cache get && lake build SolutionTwoCuts
printf 'import SolutionTwoCuts\n#print axioms ConvexCover.exists_area_lt_two_cuts' | lake env lean --stdin
```

A build that is stopped goes on with the same command, and only the files it was in are lost.

To compare the proof with the statement, and replay it apart from the build: `lake comparator --config=comparator-two-cuts.json` in `lean/`. To write the certificate's files again: `python3 -B certificate_two_cuts.py TWO.GZ`, where TWO.GZ is `two.gz` of the sister repository, with the SHA-256
7aa2e599300ce75344d2fca2ba1a915673e34f1a81fd556e046d257f2265c8c4.

## 4. Closure of the implementation

- **The kernel.** All 6,750 leaves are checked in about 9 minutes of processor time. The whole build, with Mathlib and `lean/SmallCover` there already, took 7 minutes with 3 threads on a laptop that was also doing other work.
- **Planted faults.** `lean/faults_two_cuts.sh` spoils two real parts in twenty ways, and one sine: weights left out, changed or too heavy, a row of another step, of another relation, past the end of the path or past the last of its child, a convexity left out, in another place or too wide, the
  weights of the places left out or turned, heavier widths, and a step or a branch that is left out or changed. The kernel refuses each and proves that its check is false. It accepts both parts and the sine as they stand.
- **The statement.** Its definitions are word for word those of `lean/ChallengeCover.lean`.
- **The comparator.** `lake comparator` builds both in a sandbox, finds the statement and the axioms in order, and replays the proof in Lean's kernel: "Your solution is okay!" It took 13 minutes on the same laptop.
- **A second kernel.** `con-ron` of Lean 4.37.0-rc2, the version that the registry pins, run by itself on an export of the proof, accepts all 47,800 declarations, those of Mathlib that are used included. It took 2 hours 1 minute with four threads, at the lowest priority on a laptop
  that was busy with other work, against 5 minutes for the proof of 0.1004. A copy of the export with the area 0.1075 changed to 0.1000 is rejected, at the theorem on the area of the hexagon. It was not run through the comparator.
- **Time in the registry.** At its commit `e6254ae` the registry stops the first run of `con-ron` after an hour, and then runs it once more for up to half of the time that is left. On its ordinary machines that is about two hours, by default with two threads. How long the proof takes there is not known. If both runs
  are too short, the proof is not rejected, but the check stops with no verdict.
- **The review of the code.** Three rounds, `20261231-001` to `20261231-003`: 0/0/2, 0/0/1, 0/0/0. All three findings were fixed: two sides of the outer hexagon had less margin than §9 says, a comment gave F2 with no limit, and a row number past the last of its child counted as the last. None of them let a false theorem
  through.
- **Deviations.** `docs/0010` §9 bounds the hexagon by four closed triangles. In Lean each of these lies in an open one that is larger by 1/100000, as in `docs/0009`, which the bound has room for.
- **Not done.** The registry's check was not run for this theorem. No mathematician has read the statement.
