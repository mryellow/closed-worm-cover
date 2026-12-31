---
title: A convex cover of area less than 0.107 in Lean, and how to check it
status: Closed
date: 2026-12-31
---

# A convex cover of area less than 0.107 in Lean, and how to check it

## 1. The result

`ConvexCover.exists_area_lt_five_circuits`: some convex set in the plane, of Lebesgue measure less than 0.107, contains a congruent copy, reflections allowed, of every closed curve of length 1.

Lean 4.36.0-rc2 accepts the proof with no `sorry`. It depends on `propext`, `Classical.choice` and `Quot.sound` only.

The set is a hexagon: a parallelogram with an angle of 87.5° and two opposite corners cut by lines that are not parallel. Its area is 0.1069936. It is the hexagon of `STRIP.md` of the sister repository [closed-worm-criterion](https://github.com/mryellow/closed-worm-criterion), made larger. The tree of cases is from `spikes/0010-lean-strip`.

![The hexagon with five closed curves in it, and the parallelogram that it is cut from](images/hexagon107.svg)

**What it rests on.** Lean's kernel, those three axioms, and that `lean/ChallengeFiveCircuits.lean` (37 lines) says what is meant. The certificate, the programs that make it and write its files, and the authors are not trusted.

**What it does not say.** It is not the least area. It says nothing of covers with no reflections. The cover of area 0.1065942 of the sister repository is not proved in Lean.

## 2. The parts

| Files in `lean/FiveCircuits/` | What they prove | `docs/0012` |
|---|---|---|
| `Shift.lean` | Lemma 1: when a turned curve can be shifted into the hexagon | §4 |
| `Start.lean` | The six children, the four ends, and that the hexagon is a cover if the five paths of the start are closed | §4, §6, §7 |
| `Facts.lean` | The relations, what a step says, the branch, and what a path rules out | §4, §7 |
| `Const.lean`, `Check.lean` | The numbers, and the check as the kernel evaluates it | §3, §8, §10 |
| `Sound.lean` | That a part which passes the check has a closed path | §8, §10 |
| `Area.lean` | The area of the hexagon | §9 |
| `Certificate/`, `Certificate.lean` | The certificate: 3,704 theorems in 144 files, joined | §10 |

The facts about the support function, where the angles start, the bounds on the sines of the convexities, and the sums of convexities and widths are those of `lean/TwoCuts/`.

## 3. How to check it

```bash
cd lean && lake exe cache get && LEAN_NUM_THREADS=3 lake build SolutionFiveCircuits
printf 'import SolutionFiveCircuits\n#print axioms ConvexCover.exists_area_lt_five_circuits' | lake env lean --stdin
```

A build that is stopped goes on with the same command, and only the files it was in are lost.

To compare the proof with the statement, and replay it apart from the build: `lake comparator --config=comparator-five-circuits.json` in `lean/`. To write the certificate's files again: `python3 -B certificate_five_circuits.py TREE.XZ`. The tree is `spikes/0010-lean-strip/certificates/107.xz`, which is on one machine only. That spike says how to make it, and
the program accepts only the tree with the SHA-256 that is given there.

## 4. Closure of the implementation

- **The kernel.** All 23,858 leaves are checked. The whole build, with Mathlib and `lean/TwoCuts` there already, took 9 minutes with 3 threads, and 17 minutes of processor time, on a laptop that was also running the planted faults. The certificate is 39 MB.
- **Planted faults.** `lean/faults_five_circuits.sh` spoils four real parts, one made-up path and one sine in 36 ways: weights left out, changed or too heavy, a row of another step, of another relation, past the end of the path or past the last of its child, a row of the four ends at another end or of the first child, a convexity left out,
  in another place or too wide, the weights of the places left out or turned, heavier widths, a step or a branch that is left out or changed, and a child that is marked as ruled out and is not. The kernel refuses each and proves that its check is false. It accepts the 7 originals.
  At first the script changed a step that no leaf of its part uses, and took the half turn of a relation that has the same half turn. Both changed parts were still true, and the script reported them. The faults are now real ones.
- **The statement.** Its definitions are word for word those of `lean/ChallengeTwoCuts.lean`.
- **The comparator.** `lake comparator` builds both in a sandbox, finds the statement and the axioms in order, and replays the proof in Lean's kernel: "Your solution is okay!" It took 9 minutes with 2 threads.
- **The review of the code.** One round, `20261231-007`, with no findings.
- **Deviations.** Three, none of which weakens the theorem:
  - `docs/0012` §10 says that the certificate has no entry for a child that is ruled out. In Lean the tree has a mark in its place, with no number, and the check tests that the path rules the child out.
  - F6 says too that C_k is broken at the angle 0 and the sign 1. In Lean the first step of the path says it.
  - Each of the four triangles of §9 lies in an open one that is larger by 1/100000, as in `docs/0011`, which the bound has room for.
- **Not done.** The registry's second kernel, `con-ron`, was not run on this proof, and neither was the registry's check. By its time for `docs/0011`, 2 hours for 6,750 leaves, it would need about 7 hours, more than it has there. No mathematician has read the statement.
