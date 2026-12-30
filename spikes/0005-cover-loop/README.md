# Spike: does a loop between arrangements and curves settle on a shape

Question: start from a few closed curves of length 1, take the tightest arrangement's hull S, find the curve that fits S worst, add it, and
repeat. Do the areas settle, on what shape, and with how many curves that matter?

Answer (2026-12-30): **the areas have not settled, but the loop led to covers smaller than the published one, and to a way to prove that they are covers.**

| Cover | Copies made by | Area | Proof tree |
|---|---|---|---|
| hexagon, Wichiramala 2018 | not stated | 0.1102299 | |
| pentagon, `records/five-noflip-9930.shape.txt` | turns and shifts only | **0.109076665** | 11,482,041 leaves |
| pentagon, `records/five-flip-9950.shape.txt` | turns, shifts and flips | **0.107751301** | 2,771,689 leaves |

The area is that of the shape in the file divided by the square of its goal. The argument is `ARGUMENT.md`, and the trees are accepted by `check/`, which works in whole numbers.
No mathematician has read the argument, so do not cite these as established. The trees are in `certificates/`, which git ignores; they can be written again in 10 to 65 minutes with 3 threads.

This does not show what the smallest cover is. The numbers from below and above are still about 0.0030 apart (0.1027 and 0.1057), and both are only estimates.

## The two values

For a convex S and a closed curve K, let λ(K, S) be the largest λ for which a congruent copy of λK fits in S, and λ(S) the least of these over
all closed K of length 1. Flips are allowed.

- **From below.** The least hull area of any set of curves is at most the area of every convex cover.
- **From above.** S/λ(S) is a cover, so |S|/λ(S)² is at least the least area of a cover.

A program finds only an upper estimate of the first, because it may miss an arrangement, and only a lower estimate of the second, because it may miss
a curve. So neither is a bound. If a finite set's least hull is itself a cover, it is a cover of least area.

## Fixed before the run

| Outcome | What follows |
|---|---|
| Both values agree to 1e-5, and the curves that touch S are at most about 12 in repeated runs | The shape is a conjecture, and a finite proof is worth designing |
| They agree, but the number of curves that matter keeps growing | The shape is a conjecture that needs a continuous argument |
| The value from below stalls under 0.108 while that from above stays near 0.110 | One of the searches is weak, or there is a better cover. Find which before going on |
| A cover below 0.11022 that a second, separately written program also finds no escaping curve for | A better cover than the published one, as numerical evidence |

## What has to hold first

- **C1** The fit of a curve at one angle agrees with a direct search over all pairs and triples of edges.
- **C2** The published covers are recovered: the rectangle of area 0.12274 and the hexagon of 0.11023 have λ(S) of 1 to within 1e-4.
- **C3** The least hulls already known are recovered: 0.096330 (disc and segment), 0.10044 (with the rectangle 0.1727), and 0.102399965 (the five
  curves of `spikes/0002-better-shapes`).
- **C4** Slopes agree with differences. Each check is made to fail once by a planted fault.

**Changed after the run.** C3 first asked for 0.096667 for the disc and segment. That was a wrong target: the closed form
r²(π − 2 arccos 4r) + 2r√(1/16 − r²), r = 1/(2π), is 0.0963296.

## Results

| Check | Result |
|---|---|
| C1 | Holds, to 2e-15 over 3,000 fits. The best angle is never under a slow scan's, over 900 cases (`c5`), after a first version that missed narrow best angles was replaced |
| C2 | Both have a least scale of 1.0000000 |
| C3 | 0.0963263, 0.1004337 and 0.1024020, with a polygon of 240 sides for the disc |
| C4 | Holds. On shapes with parallel edges a slope can jump. All five planted faults are caught (`planted.sh`) |

**From above.** Lowering the published hexagon gave a shape reported at 0.10757721. A second program, written without sight of this one, **refuted** it: a square with
its corners cut, sides 1/5 and 1/20 in turn, fits only at scale 0.998687464. So that shape gives 0.1078602 at best. The search of 600 random starts had missed that curve,
which about 1 start in 100 finds. No value from `escape` alone should be believed.

**From below.** Values of `cycle` with many curves (0.1034 with 20) are too high, because arrangements were missed. With 20,000 independent starts and an exact disc,
the least hulls found are 0.102566 (5 curves, about 2,100 hits a seed), 0.102636 (6) and 0.102661 (7, one seed). The five curves of spike 0002 give 0.102404.

**Better shapes, numerical evidence only.** The second value is the greatest |S|/λ² found over 600 to 3,000 fresh starts, standing curves and a pool. It can only rise if a curve was missed.

| Edges | With flips | Without |
|---|---|---|
| 5 | 0.106668 | 0.107566 |
| 6 | 0.106271 | 0.107841 (one run, not converged) |
| 7 | 0.105853 | |
| 12 | 0.105630 | |

Runs from different starts did not agree on one shape, and more edges still help. So there is no conjecture for the best shape yet. The curves that nearly fail on it are rounded, and many placements of each tie.

**Trees accepted by `check/`, in whole numbers**

| Shape | Goal | Flips | Leaves | Area of the cover S/goal |
|---|---|---|---|---|
| the published hexagon | 0.99 | yes | 7,321 | 0.112470 |
| the refuted shape, 6 edges | 0.95 | yes | 16,486 | 0.119194 |
| pentagon | 0.985 | yes | 59,092 | 0.109950 |
| the same pentagon | 0.993 | yes | 943,441 | 0.108186 |
| the same pentagon | 0.995 | yes | 2,771,689 | 0.107751 |
| pentagon | 0.97 | no | 13,305 | 0.114311 |
| pentagon | 0.9885 | no | 992,017 | 0.110072 |
| the same pentagon | 0.993 | no | 11,482,041 | 0.109077 |

`check/second.py` reads the same trees with exact fractions and agrees, on every leaf of the pentagon's trees at 0.985, 0.993 and 0.995 with flips and at 0.9885 without, and on 1 leaf in 200 of the one at 0.993 without (`results/second-*`). `check/refusals.sh` spoils a certificate in seven ways, and all are refused.
The number of leaves grows about as slack^-4.6, where the slack is the distance of the goal from the shape's true least scale. Each branch has one child for each relation, so few edges matter more than a small area.

**What the outcome table asked.** None of its rows is met in full. The value from below stalls under 0.108, as in row three, and that from above did not stay at 0.110: there is a better cover.

**Agents.** Three programs came from sub-agents: the one that refuted the first shape (`agents/verify`), the shape search with a lasting pool (`src/bin/pool.rs`), and the search from below with an exact disc
(`agents/below`). Their numbers above are from their reports, except where a tree is named.

## How to run

```bash
cargo test --release                                             # C1 to C5 and the inequality of ARGUMENT.md, under a minute
cargo run --release --bin cycle -- 45 1 2 200
cargo run --release --bin lower -- 45 1 2 0 hex
cargo run --release --bin tree -- certificates/NAME 9900 60 2 x,y x,y ..   # corners; again to go on. NOFLIP=1 for turns and shifts only
(cd check && cargo run --release -- ../certificates/NAME 2) && python3 -I check/second.py certificates/NAME 1 2
./queue.sh 2 2                                                   # 2 threads, and only the first 2 trees: what is left of the second checks
./queue.sh 2                                                     # all, with the unfinished tree at 0.995 without flips
```

**Stopping and going on.** Every long run can be killed at any moment, and the same command goes on.

| Program | What is kept | Lost at most |
|---|---|---|
| `tree` | each part, and each minute the unfinished ones, in the certificate's folder | about a minute |
| `check/second.py` | each part tested, and every 30 s the place inside one, in `certificates/NAME.second-EVERY` | about 30 s |
| `pool`, `cycle`, `lower` | the whole state at the start of each round, in `results/state` | one round |
| `queue.sh` | what is finished; the step it was in goes on as above | as above |

`tree-check` takes 22 s on the largest tree and keeps nothing, and neither do `prove` and the `check` modes of `pool`: for a long proof use `tree`. A search goes on only with the same build and arguments.
Tested by `kill -9`: the trees are the same byte for byte, the second checker's verdict is the same, and the searches pass through the same states. A part that changes after its test is tested again.
