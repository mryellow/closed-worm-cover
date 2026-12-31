# Spike: can Lean prove a cover clearly smaller than 0.1075, by the proof of `STRIP.md`?

Question: `STRIP.md` in the sister repo [closed-worm-criterion](https://github.com/mryellow/closed-worm-criterion) (commit `1d8a6e1`) shows that a hexagon of area 0.1065942 is a cover. It has 231,476 leaves and 1,835,596 cells, in floating point.
Can Lean's kernel check the same proof, for that hexagon or a larger one of area at most 0.1072, with no axiom beyond its usual three and no `native_decide`?

Answer (2026-12-31): **not by the proof of `STRIP.md`, but yes by that of `docs/0010`, with one change.** Lean's kernel accepts all 13,445 leaves for the hexagon of area 0.1072, in 6 minutes of processor time.
It also accepts all 23,858 leaves for a hexagon of area 0.1069936, which is the one of the design doc, `docs/0012`.
This does not prove the theorem. What is left is in "What is left".

- **The change:** the cuts need not be parallel, so five circuits stop a curve and not three strips. A branch asks at one half turn, and not at a turn and its half turn together. That makes smaller trees.
- **The idea of `STRIP.md` does not help here.** Following a dip, and the fact M, made the trees larger in every form that was tried. The next section was written before the run and describes one such form. It is not the one that is used.

## The proof in whole places, as planned

`STRIP.md` follows one **dip**, a stretch of turns where the width w is under A, the width of the strip. The length of the dip is a real number, so each leaf is checked over a range of lengths, cell by cell. That is most of the work.

Here the dip is a run of **places**, the 144 angles 2.5° apart of `docs/0010`. Let h be the support function, w_j the width at the place j (so w_{j+72} = w_j) and f_j = w_j − A. By F3 of `docs/0010` the start can be chosen so that the w_j, j = 0, .., 71, add to at most M, and M ≤ 72 A. So the f_j add to at most 0.

- **Run:** a longest stretch of places with f < 0. Its length n is a whole number from 1 to 71. There is no range of lengths, and there are no cells.
- **The fact M:** take numbers c_t ≥ 0 for some shifts t, whole numbers of places, and C = Σ c_t. Some run D has Σ_{k in D} Σ_t c_t (f⁺_{k+t} + f⁺_{k−t}) ≤ 2C Σ_{k in D} |f_k|.
  Reason: the runs do not overlap. So over all runs the left sides add to at most 2C Σ f⁺, and that is at most 2C Σ |f⁻|, the sum of the right sides.
- **As a row:** let m_i be the sum of c_t over the k in D with k + t = i, and over those with k − t = i. For any 0 ≤ θ_i ≤ 1: Σ_{i not in D} θ_i m_i f_i + 2C Σ_{k in D} f_k ≤ 0.
- **No run:** all f_j are 0, or all are under 0. These are two more trees.
- **Count from the start of the run.** Then f_k ≤ 0 for 0 ≤ k < n, f_{−1} ≥ 0 and f_n ≥ 0, and the fact M holds.
- **What stops K** at an angle, a sign and a half turn is as in `STRIP.md`: one of the five circuits of the hexagon, or the width if the angle is not in the run. The mirror image and the half turn carry the four places (0, +) and (n − 1, −), with each half turn, to each other, so the first of them has the earliest kind.

A leaf is then a sum of rows on h at the 2304 angles of `docs/0010`, with one new kind of row. Its check in Lean is nearly the one that is there.

What it may cost: `STRIP.md` knows that w = A at both ends of the dip. Here the width passes A somewhere in the 2.5° before the first place of the run.

## Fixed before the run

| Question | Outcome | What follows |
|---|---|---|
| **S1** How many leaves do all the trees have, for hexagons of area from 0.1066 to 0.1072? | Some hexagon of area at most 0.1072 has at most 30,000 | It is the target |
| | More than 30,000, at most 150,000 | The owner decides: the sources would be over 60 MB, but the kernel could do it in 3 hours |
| | More than 150,000, or a curve is left that no place stops | Not in this form. Say what stands in the way |
| **S2** What does the kernel need for a leaf with the new row? | At most twice the leaf of `spikes/0009` | S1's limits stand |
| | More | The limits of S1 go down by the same factor |
| **S3** The new steps in Lean: the fact M for runs of places, and when a set can be shifted into a hexagon with five circuits | Both proved, with no `sorry` | Design doc, review loop, build |
| | One not proved | Say which. The design waits for it |

What has to hold:

- **S1** A leaf counts only if a second program, which shares no code with the maker and reads no number from it but the weights, accepts it. It asserts that there is a tree for each n from 0 to 72 and that each branch has all its children. Planted faults are refused.
- **S1** The size is given for a whole set of trees, not from a sample.
- **S2** The leaves are real ones, taken at even steps, and their number is asserted. The kernel refuses planted faults.
- **S3** depends on `propext`, `Classical.choice` and `Quot.sound` only.
- The registry's second kernel took 2 hours for 6,750 leaves. So a larger tree is for this repo, and not for the registry as it is now.

## What changed after the run began

- **S1 and S3 were written for the fact M.** It is not used, so it was not proved in Lean. S3 asks for the shift lemma of the five circuits only.
- **The hexagon is that of `STRIP.md`, made larger** in one ratio. Raising only one of its four sizes was worse for each of the four, at area 0.1085.

## The proof that is used

As in `docs/0010`, with the same start: the turn of F3, and there the place with the least width as place 0. New are the hexagon and its branches.

At an angle x, a sign and a half turn, one of six holds if K has no copy: the width is over A, or one of the five circuits is broken. They are taken in a fixed order, and the ones before are not broken.
At place 0 the width is at most A. The mirror image and the half turn carry the four places there to each other, so the first of the four has the earliest circuit. The other three start from that one.

## Results

**S1: 13,445 leaves at area 0.1072, so under the limit of 30,000.** `check.py` accepts the whole tree, and `whole.py` accepts it again in the whole numbers of the Lean check, with every rounding counted against it. The least room is 6.0e-6 of the sum over the places.
Seven planted faults in the tree are refused (`results/check-1072.txt`, `results/check-faults-1072.txt`, `results/whole-1072.txt`).

**The same at area 0.1070: 28,864 leaves, just under the limit.** Both programs accept the whole tree, with least room 6.9e-6, and the seven faults are refused (`results/*-1070.txt`). A smaller area was not tried.

How the other starts did, on the same hexagon made larger:

| Start | Area | Result |
|---|---|---|
| The least width of the 72 places, **the one used** | 0.1100 | 818 leaves |
| The least width of all 1152 fine angles | 0.1100 | 855 leaves |
| The least width of the 72 places | 0.1085 | one part of 270 left after 45 s, 2,278 leaves |
| The fact M at one place | 0.1085 | 341 parts of 479 left after 47 s |
| The least of f_0 with some of its shifts, two sets of weights | 0.1085 | 361 parts of 378 left, and 203 of 339, after about 50 s |
| A run of n places with the fact M | 0.1085 | 1,540 leaves for n = 2 alone, 1,024 for n = 16 alone |
| The same | 0.1075 | 12,985 leaves for 11 lengths out of 72, and three short ones not done after 200 s |

The runs that were stopped had one or two processes each on a busy laptop, so they show a large difference and not its size. Closer places, or branches that find the ends of the run, did not help in one minute.
A likely reason: the run says little about where the width passes A, and each length needs its own tree.

**S2: about 30 ms a leaf, the same as in `spikes/0009`,** and 1.6 kB of source. 

| Area | Leaves the kernel checked | Processor time | Sources |
|---|---|---|---|
| 0.1072 | all 13,445, in 48 files | 6.1 minutes | 22 MB |
| 0.1070 | 298, at even steps | 31 ms each, so about 15 minutes for all | about 50 MB for all |

The number of leaves in each file is asserted, and those of 0.1072 add to 13,445 (`results/kernel-1072.txt`, `results/sample-1070.txt`).
In three leaves, 45 planted faults, 3 wrong counts and 12 wrong constants are each found false, and the leaves as they stand are accepted (`results/faults-*.txt`).

**S3: proved, with no `sorry`,** from `propext`, `Classical.choice` and `Quot.sound` only: `shift_five` in `lean/Shift5.lean`. Also proved and not needed: `start` in `lean/Origin.lean`, that the sum over the 144 places is at most 1/(2 sin(π/144)) from every angle.

## What is left

1. **The check of a leaf is right.** `lean/TwoCuts/Sound.lean` proves it for the old rows. The convexities, the widths and the last step are the same. The rows are new.
2. **A branch has all its children,** from `shift_five`, and the rule of the earliest circuit at the four ends.
3. **The area** of the hexagon, as in `lean/TwoCuts/Area.lean`. The two hexagons were made to have area 0.1072 and 0.1070 to within rounding, so a theorem with "less than" needs a bound a little larger, or a hexagon a little smaller and its tree again. The next section does the second.
4. **The tree.** Here each leaf carries its own path, and nothing in Lean says that the paths make up a whole tree.

The registry's second kernel took 2 hours for 6,750 leaves, so about 4 for the 13,445 and over 8 for the 28,864. Both are over the two hours or so that it has there (`docs/0011` §4).

## A hexagon of area under 0.107

The owner chose 0.1070 on 2026-12-31. For a theorem that says "less than 0.107" the hexagon is made smaller by 3 parts in 100,000, `heads/107.txt`. Its area is 0.1069936, and that of the slightly larger hexagon that Lean would measure is under 0.106997.

Fixed before this run:

| Outcome | What follows |
|---|---|
| At most 30,000 leaves, and both programs accept them all | It is the hexagon of the design doc |
| More than 30,000, or a leaf is refused | The design doc says "less than 0.1071" with the hexagon and the tree of 0.1070 |

**Result: 23,858 leaves at area 0.1069936, so it is the hexagon of the design doc.** That is fewer than the 28,864 of the slightly larger hexagon. So the size of a tree depends on the choices of the program that makes it, by a fifth or more, and says little about how much a small change of the area costs.
`check.py` accepts the tree, with 5,048 branches, at most 28 deep, and least room 1.03e-5. The seven faults are refused. `whole.py` accepts every leaf, with least room 6.3e-6 (`results/*-107.txt`).

**The kernel accepts all 23,858 leaves,** in 48 files of 39 MB. The number of leaves in each file is asserted and they add to 23,858, and the only axiom is `propext` (`results/kernel-107.txt`).
It took 27.6 minutes of processor time on another laptop (i7-8550U) that was busy with other work, two files at a time. That is 69 ms a leaf, so not to be compared with the 27 ms at 0.1072, which is from another machine with less other work.
In three leaves the kernel finds 42 planted faults, 3 wrong counts and 12 wrong constants false (`results/faults-107-*.txt`).

## What went wrong on the way

- **The first fault script called three true cases faults.** The half turn of two parallel sides is the same condition, and two wrong constants were wrong by less than the room of the leaf (0.3%). Each fault is now a real one, and larger than the room.
  It came back at area 0.107, where two leaves have more room (0.6%). The script now asserts that a changed weight costs more than the room of its leaf.
- **Estimates of the size of a tree from random ways down were useless:** 9,303 ± 6,610 where the tree has 13,445. Only whole trees are quoted.

## How to run

```bash
MODE=1 python3 trees.py heads/1072.txt 1 1500 2 OUT        # the tree, OUT.1: 264 s with 2 processes. Needs numpy and scipy
python3 check.py places heads/1072.txt OUT.1               # S1: 16 s. With faults: check.py places HEAD TREE drop less more shift kind branch child
python3 whole.py heads/1072.txt OUT.1                      # the same in the whole numbers of Lean
python3 gen.py heads/1072.txt OUT.1 1 0 48                 # S2: all leaves, in 48 files. A sample: gen.py HEAD TREE 67 7 3
./build.sh Const; ./build.sh Leaf; JOBS=2 ./build.sh $(seq -f 'Data%.0f' 0 47)
python3 faults.py heads/1072.txt OUT.1 7180                # planted faults for the kernel
JOBS=2 ./build.sh Shift5 Origin; ./build.sh Axioms         # S3
```

The tree is in `certificates/1072.xz` on this machine only (7.6 MB). Unpacked it has the SHA-256 a02d0400aea7a332cbd322f077e1258dcc96bf1464db6fe449618933713465b9. The one for 0.1070 is `certificates/1070.xz` (19 MB), 595 s with 2 processes, SHA-256 3c9d1ee3be642b5d8ed421eb4173d58aa98c4a00f6334ede89e0b961dbe02ac6. The one of the design doc, `heads/107.txt`, is `certificates/107.xz` (13 MB), 531 s with 3 processes, SHA-256 3416afcc6be45e1b405dbf8723c36b34a0d3042216c47e8135894f006c0077a8. Another version of the solver may give another tree.
