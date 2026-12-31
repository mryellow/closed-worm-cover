# closed-worm-cover

A lower bound for convex covers of closed unit curves, a variant of Moser's worm problem.

**What is the least area of a convex shape that can cover every closed curve of length 1**, if the curves may be moved, turned and flipped?
The exact answer is not known. The best published lower bound found is 0.1. This repo holds two better ones: 0.1004, proved in Lean, and 0.1023, by an
argument on paper and a computer check of 61 million cases. It also holds five covers smaller than the best published one found. The smallest of them, of area under 0.107, is proved in Lean.
The smallest cover we know of, 0.1065942, is in the sister repo [closed-worm-criterion](https://github.com/mryellow/closed-worm-criterion). It is not proved in Lean.

![The hexagon of area less than 0.107 with five closed curves in it, and the parallelogram that it is cut from](docs/images/hexagon107.svg)

The least area is somewhere between the best lower bound and the best upper bound. Each table goes from the weakest bound to the strongest.

**Lower bounds: every convex cover has at least this area.** Higher is better.

| Area | Status | Source |
|---|---|---|
| ≥ 0.1 | Published | Grechuk and Som-am, 2020, [arXiv:2004.03063](https://arxiv.org/abs/2004.03063) |
| > 0.1004 | **Proved in Lean** | this repo, [`lean/`](lean) and [`docs/0006_LEAN_RESULT.md`](docs/0006_LEAN_RESULT.md) |
| > 0.1023 | Not yet read by a mathematician | this repo, [`docs/0004_RESULT.md`](docs/0004_RESULT.md) |

**Upper bounds: some convex cover has this area or less.** Lower is better.

| Area | Status | Source |
|---|---|---|
| ≤ about 0.1102299 | Published | Wichiramala, 2018, [arXiv:1801.08405](https://arxiv.org/abs/1801.08405) |
| < 0.10996 | **Proved in Lean** | this repo, a pentagon, [`lean/`](lean) and [`docs/0009_LEAN_COVER_RESULT.md`](docs/0009_LEAN_COVER_RESULT.md) |
| ≤ 0.109077, with no curve flipped | Not yet read by a mathematician | this repo, another pentagon, [`spikes/0005-cover-loop`](spikes/0005-cover-loop/README.md) |
| ≤ 0.107752 | Not yet read by a mathematician | this repo, the pentagon of 0.10996 made smaller, [`spikes/0005-cover-loop`](spikes/0005-cover-loop/README.md) |
| < 0.1075 | **Proved in Lean** | this repo, a hexagon found in the sister repo, [`lean/`](lean) and [`docs/0011_LEAN_TWO_CUTS_RESULT.md`](docs/0011_LEAN_TWO_CUTS_RESULT.md) |
| < 0.107 | **Proved in Lean** | this repo, a hexagon of the sister repo made larger, [`lean/`](lean) and [`docs/0013_LEAN_FIVE_CIRCUITS_RESULT.md`](docs/0013_LEAN_FIVE_CIRCUITS_RESULT.md) |
| ≤ 0.1065942 | Not yet read by a mathematician, checked in floating point | the sister repo, a hexagon, [`STRIP.md`](https://github.com/mryellow/closed-worm-criterion/blob/master/STRIP.md) |

**Status.** The arguments, the programs and the Lean proof were written and reviewed with AI tools (Claude and Codex). For 0.1004, 0.107, 0.1075 and 0.10996, Lean checks the whole proof,
so a reader has only to agree that [`lean/Challenge.lean`](lean/Challenge.lean), [`lean/ChallengeFiveCircuits.lean`](lean/ChallengeFiveCircuits.lean), [`lean/ChallengeTwoCuts.lean`](lean/ChallengeTwoCuts.lean) and [`lean/ChallengeCover.lean`](lean/ChallengeCover.lean), of about 40 lines each, say the right thing. For 0.1023, 0.107752, 0.1065942 and 0.109077, no mathematician has checked
the arguments yet, so do not cite those bounds as established. Corrections are welcome.

## How it works

A cover must contain a copy of each curve, so the least hull area of a few chosen curves, over every way of placing them, is a lower
bound. The 2020 result used a circle, a segment and a rectangle. This repo uses two rectangles and a square in place of the one, and
[a sharper search](#the-sharper-search).

![The five curves, and the tightest arrangement of them that was found](docs/images/geometry.svg)

The search is not trusted. It writes a certificate, and a separate program in whole numbers checks it.

The Lean proof of 0.1004 uses the curves of the 2020 result. There the certificate is part of the proof, and Lean's kernel checks it.
A second, separate kernel, `con-ron`, also accepts the proofs of 0.1004 and 0.1075.

For the two pentagons the aim is the reverse: to show that every closed curve of length 1 fits. A tree of cases does this with no list of curves, and a separate program in whole numbers checks each tree.
The argument is in [`spikes/0005-cover-loop/ARGUMENT.md`](spikes/0005-cover-loop/ARGUMENT.md). The trees are too large for git, and the commands that write them are in the spike.
For 0.10996 the tree is small enough to be part of a Lean proof.

![The pentagon of area less than 0.10996 with five closed curves in it, and the smaller pentagon of area 0.107752](docs/images/pentagon.svg)

The hexagon of area less than 0.1075 has a tree of only 6,750 cases, against 59,092. Each case adds up facts about the width of a curve in 144 directions, and shows that a curve which does not fit is longer than 1. The argument is in [`docs/0010_LEAN_TWO_CUTS.md`](docs/0010_LEAN_TWO_CUTS.md).

![The hexagon of area less than 0.1075 with five closed curves in it, and the parallelogram that it is cut from](docs/images/hexagon.svg)

The hexagon of area less than 0.107, in the picture at the top, is cut by two lines that are not parallel. The same argument, with other cases, needs 23,858 of them: [`docs/0012_LEAN_FIVE_CIRCUITS.md`](docs/0012_LEAN_FIVE_CIRCUITS.md).

### The sharper search

This is the search behind the lower bound 0.1023. It has to show that the hull of the five curves has area more than 0.1023 wherever they are placed.

Fix the circle and keep the segment horizontal. Then 11 numbers say where the other curves are: two for the segment, and three for each of the two rectangles and the square. The search splits the range of these numbers into boxes. For each box it works out a floor, an area that the hull cannot go below anywhere in the box. If the floor is above the target, the box is done. If not, the box is cut in half and both halves are tried.

**So the cost depends on how good the floor is.** The 2020 search takes the area at the centre of the box, and subtracts the most that the area could change on the way to the edge. For that it uses one fixed worst-case slope for each number, the same in every box ([arXiv:2004.03063](https://arxiv.org/abs/2004.03063), sections 3 and 4). This is simple, but near the tightest arrangement the area changes much more slowly than that, so the boxes have to be tiny.

The search here gets its floor in three steps:

1. **Follow one polygon.** Take the corners of the hull at one placement in the box, and follow those same corners as the curves move. The polygon they make stays inside the hull, so its area is never more than the hull's. The program checks that the corners stay in order over the whole box. Unlike the area of the hull, the area of this polygon is a smooth formula.
2. **Use its real slopes.** Work out how fast that area changes at the centre of this box, and how the slopes themselves change, with a limit on what is left over.
3. **Average several polygons.** At the tightest arrangement, a small move makes one polygon smaller and another one larger. The hull is at least as large as each of them, so it is at least as large as any weighted average. With the right weights the slopes cancel, and the floor stays close to the true area. Any weights give a valid floor, so the program may guess them.

When the slopes cancel, halving a box makes the loss about four times smaller. With fixed slopes it is only two times smaller. That adds up:

| Curves, with the circle and the segment | Target | Boxes with fixed slopes | Boxes here |
|---|---|---|---|
| The rectangle of the 2020 paper | 0.1 | 527,754,566, as that paper reports | 5,101 |
| Two rectangles | 0.1005 | about 30 million million, an estimate with guessed slopes | 471,069 |
| Two rectangles and the square | 0.1023 | not estimated | 60,977,603 |

The first and last rows are certificates that the separate checker accepts. The middle row is from a trial in floating point, [`spikes/0001-sharper-bounds`](spikes/0001-sharper-bounds/README.md). The savings are what make room for more curves, and the extra curves are what raise the bound: the 2020 curves alone cannot go much beyond 0.1004.

[<picture><source media="(prefers-reduced-motion: reduce)" srcset="docs/images/sharper-search-still.webp"><img src="docs/images/sharper-search.webp" width="880" alt="A 3D animation. The area of the shape is a landscape over the places of the square. With fixed slopes it takes 871 boxes to show that all of it is above 0.1023. With the average of two floors it takes 41."></picture>](docs/animation/index.html)

This is a slice of the search where only the square moves: there the search needs 41 boxes, and fixed slopes need 871. The boxes come from the search program itself. It is a picture in floating point, not a proof.

**The full animation** has all the steps, with words, and can be turned. GitHub does not run it, so download the repo and open [`docs/animation/index.html`](docs/animation/index.html) in a browser. It loads ThreeJS from the web. `cargo run --release --manifest-path docs/animation/trace/Cargo.toml` writes its boxes again, and [`docs/animation/capture.cjs`](docs/animation/capture.cjs) makes the loop above.

The proof that the floor is valid is in [`docs/0001_BOUND_ARGUMENT.md`](docs/0001_BOUND_ARGUMENT.md), sections 4 to 7. No mathematician has read it yet.

## Where the two bounds meet

For all convex shapes the least area is not known. For a few narrow families of shapes it is known exactly:

| Family | Which curves decide | Least area | Source |
|---|---|---|---|
| Triangles | the circle | 3√3/(4π²) ≈ 0.13162 | Eggleston, 1957 |
| Rectangles | the circle and the segment | ≈ 0.12274, sides 1/π and √(1/4 − 1/π²) | Schaer and Wetzel, 1972 |
| Rectangles with one corner cut at 45° | the circle and the segment | ≈ 0.109855 | this repo, [`docs/0007_CORNER_CUT_AT_45.md`](docs/0007_CORNER_CUT_AT_45.md), **not yet read by a mathematician** |

![The least triangle, the least rectangle and the least rectangle with one corner cut at 45°, each with the curves that decide its area](docs/images/families.svg)

The first two are as cited by Grechuk and Som-am, 2019, [arXiv:1905.00333](https://arxiv.org/abs/1905.00333); the originals were not read. The proof of the third is by hand, with no search and no list of cases.

In each family the bounds meet for the same reason:

- **From below:** a cover must hold the circle and the segment. Within the family that already forces an area, by calculus.
- **From above:** one argument for all curves shows that a shape of the family that holds those one or two holds every closed curve of length 1.

These areas are not lower bounds for other shapes: a convex cover outside these families can be smaller. With all convex shapes allowed, no such short list of curves is known, and the numbers below suggest that there may be none.

## One argument for all shapes

A short argument covers every convex shape at once, with no search over where the curves sit. It gives **at least 0.09773**, which is weaker than the bounds above:

1. A cover holds the circle of length 1, so its area is at least its perimeter divided by 4π.
2. The perimeter is the integral of the width over all directions.
3. The cover is at least as wide as each curve in it, and moving a curve without turning it does not change its width. So only the angles between the curves matter.
4. With the circle, the segment and the square of side 1/4, one angle is left. The least value over that angle is 0.09773.

- **It is not proved in full.** The argument is by hand, but the check over the angle is in floating point and its rounding is not covered. No mathematician has read it.
- **It cannot make the bounds meet.** By numerical evidence it stops near 0.098, and it can never give more than 0.104547.
- **It may not be new.** Khandhawit, Pagonakis and Sriswasdi, 2011, [arXiv:1101.5638](https://arxiv.org/abs/1101.5638), use the same three curves and one angle, and get 0.0879873. A likely earlier source, Chakerian and Klamkin, 1973, was not read.

The argument, and the ideas that failed, are in [`spikes/0007-all-shapes`](spikes/0007-all-shapes/README.md).

## Numerical evidence

**Nothing in this section is a bound or a proof.** The areas come from random searches.

With more curves, the tightest arrangement that a search finds gets larger. For the five curves above it is about 0.1024. For 47 curves it is about 0.10474:

![47 closed curves of length 1 in the tightest arrangement found](docs/images/geometry47.svg)

- **It may be too high.** A search can miss a tighter arrangement, and then the true value is lower.
- **It suggests room above 0.1023.** More curves may give a better lower bound, but a complete search over 47 curves is far out of reach.
- **The value was still rising** when the search stopped, and only 13 of the 47 curves reach the outline. No simple best shape is in sight.

The curves, their places and the programs are in [`spikes/0006-no-search`](spikes/0006-no-search/README.md).

## Check it yourself

**The Lean proof of 0.1004.** This needs [elan](https://github.com/leanprover/elan), about 8 GB of disk for Mathlib, and a few minutes:

```bash
cd lean
lake exe cache get
LEAN_NUM_THREADS=4 lake build
printf 'import Solution\n#print axioms ConvexCover.area_gt' | lake env lean --stdin    # propext, Classical.choice, Quot.sound
```

**The Lean proof of a cover of area under 0.10996.** This needs the same, and about 1.5 GB of memory for each file that is checked at one time. It took 9 minutes on a laptop with 8 threads:

```bash
cd lean
lake exe cache get
lake build SolutionCover
printf 'import SolutionCover\n#print axioms ConvexCover.exists_area_lt' | lake env lean --stdin    # propext, Classical.choice, Quot.sound
```

**The Lean proof of a cover of area under 0.1075.** The same, with other names. It took 7 minutes on the same laptop, once the files of the last one were there:

```bash
lake build SolutionTwoCuts
printf 'import SolutionTwoCuts\n#print axioms ConvexCover.exists_area_lt_two_cuts' | lake env lean --stdin    # propext, Classical.choice, Quot.sound
```

**The Lean proof of a cover of area under 0.107.** The same again. It took 9 minutes with 3 threads on a laptop, once the files of the last one were there:

```bash
LEAN_NUM_THREADS=3 lake build SolutionFiveCircuits
printf 'import SolutionFiveCircuits\n#print axioms ConvexCover.exists_area_lt_five_circuits' | lake env lean --stdin    # propext, Classical.choice, Quot.sound
```

**The checker, for 0.1.** This needs Rust 1.84 or later. It writes and checks a certificate for the bound 0.1, in a few seconds:

```bash
cargo build --release --manifest-path search/Cargo.toml
cargo build --release --manifest-path checker/Cargo.toml
search/target/release/search certificates/0.1000 0.1 4 0.1727
checker/target/release/check certificates/0.1000
```

The certificate for 0.1023 takes about 16 minutes to write, 2 minutes to check, and 1.1 GB of disk. The commands are in
[`docs/0004_RESULT.md`](docs/0004_RESULT.md).

## Where to read

| Read | For |
|---|---|
| [`lean/Challenge.lean`](lean/Challenge.lean) | the theorem that is proved in Lean |
| [`docs/0005_LEAN_PROOF.md`](docs/0005_LEAN_PROOF.md) | how that proof goes |
| [`lean/ChallengeCover.lean`](lean/ChallengeCover.lean) | the theorem on a small cover that is proved in Lean |
| [`docs/0008_LEAN_COVER.md`](docs/0008_LEAN_COVER.md) | how that proof goes |
| [`lean/ChallengeTwoCuts.lean`](lean/ChallengeTwoCuts.lean) | the theorem on a smaller cover that is proved in Lean |
| [`docs/0010_LEAN_TWO_CUTS.md`](docs/0010_LEAN_TWO_CUTS.md) | how that proof goes |
| [`lean/ChallengeFiveCircuits.lean`](lean/ChallengeFiveCircuits.lean) | the theorem on the smallest cover that is proved in Lean |
| [`docs/0012_LEAN_FIVE_CIRCUITS.md`](docs/0012_LEAN_FIVE_CIRCUITS.md) | how that proof goes |
| [`docs/0004_RESULT.md`](docs/0004_RESULT.md) | the bound 0.1023, what it rests on, and how to check it |
| [`docs/0001_BOUND_ARGUMENT.md`](docs/0001_BOUND_ARGUMENT.md) | the mathematics |
| [`docs/0002_CERTIFICATE_AND_CHECKER.md`](docs/0002_CERTIFICATE_AND_CHECKER.md) | what is trusted, and what the checker accepts |
| [`docs/0007_CORNER_CUT_AT_45.md`](docs/0007_CORNER_CUT_AT_45.md) | the exact answer for a rectangle with one corner cut at 45° |
| [`spikes/0005-cover-loop`](spikes/0005-cover-loop/README.md) | the smaller covers, and the search that led to them |
| [`spikes/0006-no-search`](spikes/0006-no-search/README.md) | what can be done without a search, and the 47 curves |
| [`spikes/0007-all-shapes`](spikes/0007-all-shapes/README.md) | one argument for all shapes, how far it goes, and what failed |
| [closed-worm-criterion](https://github.com/mryellow/closed-worm-criterion) | the sister repo: which shapes of a family are covers, by one argument for all curves, and smaller covers |
| [`MEMORY.md`](MEMORY.md) | what is still open |

## Licence

MIT, see [`LICENSE`](LICENSE).
