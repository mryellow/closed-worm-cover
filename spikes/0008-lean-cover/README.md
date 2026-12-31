# Spike: can Lean prove that a cover smaller than the published one exists?

Question: can Lean, with no axiom beyond its usual three and no `native_decide`, prove that some convex set of area less than 0.1102299 holds a congruent
copy of every closed curve of length 1?

The set is the pentagon of `spikes/0005-cover-loop` at the goal 0.985, of area 0.109950. Its tree has 59,092 leaves, against 2,771,689 for 0.107752.

Answer (2026-12-30): **nothing found stands in the way.** Both lemmas are proved in Lean, and the kernel would check all the leaves in about 25 minutes of processor time. This does not
prove the theorem: the steps between are not written in Lean (see "What is left").

## What is changed from `spikes/0005-cover-loop/ARGUMENT.md`

**Lemma 2 without mixed area**, which Mathlib does not have. Let v_1, .., v_n be the edges of P in order of angle, turned to outward normals, with sum 0, and let p_k be a point of K
that is outermost in the direction v_k. Then

1. Σ v_k · p_k = Σ P_k · J(p_k − p_{k+1}), by summation by parts, where the P_k are the corners of P and J is a quarter turn. If P lies in a disc of radius R, this is at most R Σ |p_{k+1} − p_k|.
2. For each direction u, Σ_k |(p_{k+1} − p_k) · u| is at most twice the width of the points in the direction u. As the direction turns from u to −u, the outermost point moves only
   downwards along u, and from −u back to u only upwards.
3. A closed curve through all the p_k, in any order, moves along u by at least twice that width.
4. The mean over u of |f · u| is the same multiple of |f| for every f. So Σ |p_{k+1} − p_k| is at most the length of the curve.

**Lemma 1 by Helly's theorem**, which Mathlib has: five half planes have a common point if every three have one.

## Fixed before the run

| Question | Outcome | What follows |
|---|---|---|
| **S1** Lemma 2 in Lean, for a closed curve with a length in the sense of `lean/Challenge.lean` | Proved, with no `sorry` | The rest is designed and built |
| | Not proved | Say which of the four steps is missing. `ARGUMENT.md` becomes a numbered doc and goes through the review loop as a paper proof |
| **S2** Lemma 1 in Lean, for this pentagon | Proved | As above |
| | Not proved | As above |
| **S3** Time for Lean's kernel to check a real leaf, from its turns and weights, times 59,092, on one thread | At most 3 hours | 0.985 is the target, split over files |
| | 3 to 24 hours | A cheaper check first, or a goal nearer to 0.98375, at which the area is the published one |
| | More than 24 hours | Not by the kernel. As when S1 fails |

What has to hold for S3: the leaves are drawn from the whole tree at even steps, the number checked is asserted, and planted faults (a weight, a turn, a centre, the order of two vectors, the goal) are refused.

## Results

2026-12-30, Lean 4.36.0-rc2.

**S1: proved, with no `sorry`.** `Cover.forced_length` in `lean/Length.lean`, by the four steps above. The curve is as in `lean/Challenge.lean`: continuous, closed, with its variation as
its length. The vectors are given with their angles, in order, once round.

**S2: proved, with no `sorry`.** `Cover.shift_exists` in `lean/Shift.lean`. Of the ten triples of edges four are the relations, and for each of the other six a direction leads away from all three edges.
Both theorems depend on `propext`, `Classical.choice` and `Quot.sound` only (`results/axioms.txt`).

**S3: at most 3 hours, so 0.985 is the target.** Three samples of 60 leaves, each evenly spread over the whole tree, took 1.64 to 1.85 s of processor time, of which about 0.2 s is Lean's start. That is
about 25 ms a leaf, and 25 minutes for 59,092 (`results/timing.txt`). The theorem depends on `propext` only. In 17 planted faults the kernel finds the check false (`results/faults.txt`).

The time to read the leaves is not in this. As written for the samples, each leaf with its own path, that takes about as long again or twice as long, and the whole would be 28 MB.

## What went wrong on the way

- **The first check was too slow to pass clearly.** It took 131, 207 and 218 ms a leaf by the clock on a busy machine, and two of the three are over the line of 3 hours. The check now holds all the vectors
  in one number, so that the kernel does a few large multiplications. Times are now of the processor.
- **The first check had a hole.** A step of weight 0 gives vectors of length 0, which are in order next to anything, and so can hide a wrong order. Weights now have to be at least 1.
  The planted fault `zero` is refused, and `zero-let-through` shows that the check without this rule accepts it. The checkers of spike 0005 leave out such steps, and sort the vectors themselves.

## What is left

All of it was built after the spike: the design is `docs/0008_LEAN_COVER.md` and the result `docs/0009_LEAN_COVER_RESULT.md`.

1. The statement: some convex set of area less than 0.1102299 is a cover in the sense of `lean/Challenge.lean`.
2. The check of a leaf is right: from `Leaf.check` to the hypotheses of `forced_length`. This has the reading of a coordinate from the packed number, and the angles of vectors that are in order by half and cross product.
3. The tree: from `shift_exists` at a branch to one of its four children, and so to a leaf.
4. The scale: the tree is about curves of length 0.985 in the pentagon S, and the cover is S/0.985.
5. The area of S/0.985 is at most 0.109951.
6. The certificate as Lean sources. The tree has 400 parts, so files of about 20 parts would be about 20 files of a minute or two each. `lake build` keeps each finished file, so a stopped build loses only the files it was in.
   Leaves should take their paths from the tree, which also makes the files smaller.

## How to run

```bash
cd lean
./build.sh                  # everything, in order: about a minute, or several on a busy machine
./faults.sh                 # the planted faults: under a minute
python3 -I gen.py 985 300   # another sample: one leaf in 985, from number 300. It needs certificates/five-9850 of spike 0005
```

**Stopping and going on.** `build.sh` can be killed at any moment, and the same command goes on. A file is skipped if neither it, nor what it imports, nor Lean's version has changed since Lean accepted it. At most the
files being compiled are lost. Only one build runs at a time. Tested by `kill -9` partway: the finished files were kept, and the rest was compiled.
`faults.sh` keeps nothing. `import Mathlib` as a whole did not finish in 10 minutes on this machine, which is short of memory, so each file imports only what it needs.

The Lean files got the header of Lean's module system, with public imports, on 2026-12-31, because the Palomar registry asks it of every `.lean` file in a repo. Nothing else in them changed. Built again, they have the same axioms, and the planted faults end as in `results/faults.txt`.
