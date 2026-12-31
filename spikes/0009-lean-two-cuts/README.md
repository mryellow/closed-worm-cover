# Spike: can Lean prove a cover of area less than 0.1075?

Question: can Lean, with no axiom beyond its usual three and no `native_decide`, check the proof of `TWO.md` in the sister repo [closed-worm-criterion](https://github.com/mryellow/closed-worm-criterion)?
That is a parallelogram of 85° with two opposite corners cut by parallel lines, of area 0.1074735, and a tree of 6,750 leaves. The Lean proof here stops at 0.10996, with 59,092 leaves.

Answer (2026-12-30): **nothing found stands in the way.** Lean's kernel accepts all 6,750 leaves in 4 to 7 minutes of processor time, and the four new steps are proved in Lean. This does not prove the theorem:
that the check of a leaf is right, that each branch has all its cases, and the area were not in Lean when it ended (see "What is left"). They are now: `docs/0011_LEAN_TWO_CUTS_RESULT.md`.

## What is different from the Lean proof of 0.10996

There a leaf is a closed polygon of vectors, at turns with rational sine and cosine. Here a leaf is a sum of inequalities on the support function h of the curve K, at angles on a grid of 2.5°/16:

- **rows:** conditions that hold on the way to the leaf. Some say that an earlier condition fails, so h stands there with a minus sign
- **convexity:** h(v) sin(w − u) ≤ h(u) sin(w − v) + h(w) sin(v − u) for u < v < w less than 180° apart
- **the least width** is at place 0

Together they say that the sum of h over 144 places, 2.5° apart, is more than a curve of length 1 allows.

## What is changed from `TWO.md`

**No Cauchy formula.** `TWO.md` uses that the mean of h over all angles is 1/(2π), which Mathlib does not have. In its place: for N = 144m, `forced_length` of `lean/SmallCover/Length.lean`, for N unit vectors at equal angles, gives
Σ h over N angles ≤ 1/(2 sin(π/N)). The N angles are m turns of the 144 places. So at one of these turns the sum over the 144 places is at most 1/(2m sin(π/(144m))), which is as near to 72/π as we like.

**No exact angles.** All the inequalities are linear in h. If 0 lies in K then 0 ≤ h ≤ 1/2. So the sines can be whole numbers over a power of 2, with a proved error, and the error of a leaf is at most the sum of the errors of its coefficients, divided by 2.

## Fixed before the run

| Question | Outcome | What follows |
|---|---|---|
| **S1** Do all 6,750 leaves pass in whole numbers, with every error counted against them? | All pass | This tree is the target |
| | Some fail | Make the tree again with a larger allowance. The area may go up to 0.1075 |
| **S2** Time for Lean's kernel to read and check real leaves, times 6,750, and the size of the sources | At most 3 hours of processor time and 30 MB | Design doc, review loop, build |
| | More | A smaller form of the weights first |
| **S3** The new steps in Lean: the turn with a small sum, convexity of h, the sines with their errors, and when a curve can be shifted into this hexagon | All proved, with no `sorry` | As for S2 |
| | One not proved | Say which. The design waits for it |

What has to hold:

- **S1** counts the leaves. Planted faults (a weight, a sine, a side of the shape, a row left out) are refused.
- **S2** takes its leaves at even steps over the whole tree, and also the one with the least room. The number checked is asserted. The kernel refuses planted faults.
- **S3** depends on `propext`, `Classical.choice` and `Quot.sound` only.

## Results

**S1: all pass.** `whole.py` turns each leaf of `two.gz` into whole numbers and checks it with no floating point. All 6,750 pass. The least room is 7.0e-6 of the sum over the 144 places, in leaf 2876, and the area is 0.1074735403 (`results/whole.txt`).
Six planted faults in that leaf are refused (`results/whole-faults.txt`).

**S2: 4 to 7 minutes and 14 MB, so under both limits.** Lean's kernel accepts **all 6,750 leaves**, in 24 files of 14.1 MB in all: 242 s of processor time in one run and 391 s in another (`results/all.txt`), on a laptop that was busy with other work.
The number of leaves in each file is asserted, and they add to 6,750. The theorems depend on `propext` only. The sample that was asked for, one leaf in 38 and leaf 2876, took 8.8 s for 179 leaves (`results/sample.txt`).
In 18 planted faults the kernel finds the check false, and it accepts the leaf as it stands (`results/faults.txt`).

**S3: proved, with no `sorry`.** All depend on `propext`, `Classical.choice` and `Quot.sound` only (`results/axioms.txt`).

| Step | Theorem |
|---|---|
| The turn with a small sum | `exists_turn_num` in `lean/Turn.lean` |
| Convexity of h, and 0 ≤ h ≤ 1/2 | `supp_conv` and `supp_half` in `lean/Support.lean` |
| Each sine within 1/2^48 | `sine_err` and `others` in `lean/Sines.lean` |
| When a curve can be shifted into the hexagon | `shift_exists` in `lean/Shift.lean` |

## What is left

1. **The check of a leaf is right:** if `check` is true, no h with the facts above satisfies all the rows. This has the reading of 2304 numbers from one, with no carry between them. It is the largest step.
2. **A branch has all its cases:** if K cannot be shifted into the hexagon at the turn x nor at x + 180°, one of the six children holds. For the mirror, the same with the angles taken the other way.
3. **The start:** move K so that it passes through 0, take the turn of `exists_turn_num`, and call the place with the least width place 0. That width is at most `bigM`/72, so W fails there.
4. **From a shift to an isometry** into one fixed hexagon.
5. **The area** of the hexagon is under 0.1075. Its corners are not rational. A rational hexagon around it, with each side moved out by 2^-20, has area 0.1074747.
6. **The tree.** Here each leaf carries its own path, and nothing in Lean says that the paths make up a whole tree. `whole.py` reads them from the tree. In the proof the leaves have to take their paths from it.

## What went wrong on the way

- **352 leaves were refused at first.** The rows of the cuts are multiplied by sin 85° here, and the weights of the file were not divided by it.
- **The first check had three holes,** which no real leaf used. A row could name a step past the end of the path, or a relation that does not belong to its child, and so claim what nobody had shown. And neighbours over 32 steps apart read a sine of 0. All three are closed, and all leaves and faults were run again.
- **The first script for the kernel's faults called refused faults accepted,** because it looked for another message. One fault, in a side that the leaf does not use, really was accepted. It is now in a side that the leaf uses.
- **23 more were refused in S1** because rounding left a tiny positive number at an angle between the places. It is now taken away by convexity there, one angle after another.

## How to run

```bash
python3 -B whole.py TWO.GZ                       # S1: 10 s. TWO.GZ is two.gz of the sister repo. With a fault and a leaf: whole.py TWO.GZ sine 2876
python3 -B gen.py TWO.GZ 38 7 3 2876             # S2: writes the sample, in 3 files. For all leaves: gen.py TWO.GZ 1 0 24
./build.sh Const; ./build.sh Leaf; ./build.sh Data0 Data1 Data2
./faults.sh TWO.GZ                               # planted faults for the kernel: a minute
./build.sh Support Turn Sines; ./build.sh Shift; ./build.sh Axioms          # S3: needs lean/ of this repo built, and about 2.5 GB of free memory
```

`two.gz` had the SHA-256 7aa2e599300ce75344d2fca2ba1a915673e34f1a81fd556e046d257f2265c8c4.

The Lean files got the header of Lean's module system, with public imports, on 2026-12-31, because the Palomar registry asks it of every `.lean` file in a repo. Nothing else in them changed. Built again, they have the same axioms, and the planted faults end as in `results/faults.txt`.
