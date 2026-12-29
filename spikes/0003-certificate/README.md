# Spike: what a certificate of the search would hold

Question: if the search writes down enough for a separate program to check it, how large is that, and does writing it down cost boxes?

Answer: **about half a gigabyte, and nothing worth counting.** Every condition for the simpler choice is met: the certificate is kept in
files, the margin and rounded weights are used as they are, the quarter turn is used, and units of 2^-40 are enough.

## Method

The search of `spikes/0002-better-shapes`, for its three rectangles at 0.1023, with these changes:

- **Margin.** A box is closed only at 0.1023 + 1e-9, which leaves room for a checker's rounding.
- **Rounded weights.** The weights of an average are rounded to multiples of 2^-16 that add to exactly 1, and the box is closed only if
  the rounded average still passes.
- **Quarter turn.** A quarter turn maps the square to itself, so its angle needs only [0, π/2].

Each closed box is priced as the lists that closed it: one byte for the number of polygons; for each polygon two bytes of weight and one
of length; one byte for a body's vertex and two for a run of the disc's. Each split costs one byte. Tree sizes and totals are estimated by
sampling each level, as in spike 0001 (C2). Two seeds each.

## Fixed before the run

| Outcome | What follows |
|---|---|
| The whole certificate is at most 20 GB | It is kept in files, so anyone can check it without the search |
| It is larger | The search feeds the checker directly, and only the search is published |
| Margin and rounded weights add at most 10% to the boxes | Both are used as they are |
| They add more | The checker's error is made smaller before the margin is |
| The quarter turn saves at least a third of the boxes | It is used, and argued in `docs/0001_BOUND_ARGUMENT.md` |
| No variable is halved more than 20 times | A box is exact in fixed point with units of 2^-40 |

## Results

Rectangle 0.1454 and the square at 0.1016, whole trees, no sampling:

| Margin and rounded weights | Quarter turn | Boxes | Certificate |
|---|---|---|---|
| no | no | 1,939,109, as in spike 0002 | 28 MB |
| yes | no | 1,946,055 (0.4% more) | 28 MB |
| yes | yes | 972,129 (half) | 14 MB |

Rectangles 0.1168 and 0.1777 and the square, sampled, FLOOR=0.1 REACH=4:

| Target | Changes | Seed | Boxes | Certificate |
|---|---|---|---|---|
| 0.1023 | none | 1 | 9.9e7 | 1.5 GB |
| 0.1023 | all | 1 | 4.7e7 | 0.57 GB |
| 0.1023 | all | 2 | 3.5e7 | 0.45 GB |
| 0.1020 | all | 1 | 3.0e7 | 0.36 GB |

- A closed box takes about 24 bytes: 1.7 polygons on average and at most 13, each with about 6 vertices of bodies. Two thirds of the boxes
  need only one polygon. The longest list had 65 vertices.
- No variable was halved more than 10 times. The sampled runs may have missed a deeper branch, so the checker tests this itself.
- The sampled sizes vary by a third between seeds. That does not matter against a limit of 20 GB.
- The soundness tests of spike 0002 pass on this copy of the bounds.

## How to run

```bash
cargo test --release
cargo run --release --bin measure -- 0.101600001 100000000 12 1 r:0.1454 r:0.25          # QUANT=0 and QUARTER=0 undo the changes
FLOOR=0.1 REACH=4 cargo run --release --bin measure -- 0.102300001 15000 4 1 r:0.1168 r:0.1777 r:0.25
```

## Not covered

How long a checker takes. No certificate was written; its size is counted from the lists.
