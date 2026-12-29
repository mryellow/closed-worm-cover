# Spike: do sharper bounds make the two-rectangle search practical

Question: with bounds built from the actual slopes of the area, how many boxes must a branch and bound visit to show that
every arrangement of the disc, the segment and two rectangles has a hull of area at least 0.1005, and how long would that take
here?

Answer (2026-12-29): **471,069 boxes and 6 seconds**, on all 12 threads. The full tree was walked, so no estimate is needed. The
same search closes at **0.1011** in 9 seconds. The published bound is 0.1. This is numerical evidence for a new bound, not a proof
(see Not covered).

## What is being bounded

Four closed curves of length 1 (the segment is traversed twice): the circle, the segment of length 1/2, and the rectangles of
width 0.1421 and 0.2212. A convex cover contains a congruent copy of each, so its area is at least the least hull area over all
placements. The disc is fixed at the origin and the picture is turned until the segment is horizontal, which leaves 8 variables.
All four shapes are their own mirror images, so flips add nothing, and the segment's centre may be taken in the first quadrant.

## The bound

1. **Inscribed polygon.** Take the hull's vertices, in order, at one placement in the box. Follow the *same* vertices as the
   placement moves. While each consecutive pair stays anticlockwise as seen from the origin, the polygon winds once, so its area is
   at most the hull's. That condition is checked over the whole box, and a vertex that could break it is dropped.
2. **Slopes.** That polygon's area is a smooth function of the 8 variables. It is expanded at the box's centre: exact first and
   second order terms, and a bound on the rest.
3. **Several polygons.** The hull is at least any weighted average of such polygons, and at a minimum their slopes cancel. Any
   weights give a valid bound, so the search for good ones needs no proof.
4. **Fewer shapes.** Polygons that leave out a shape are also tried, so a box can be closed before that shape's place is narrowed.

## Fixed before the run

| Outcome at 0.1005 | What follows |
|---|---|
| At least 100 times less work (boxes x time per box) than the worst-case slopes, **and** at most 3 days on this machine | Go on: a design doc for the rigorous search and its checker |
| Either one fails, but 0.1002 meets both | The owner decides whether 0.1002 is worth it |
| Neither | Stop, or change the shapes |

The tree is expected to be too large to walk, so its size is estimated. The estimate is only used if it agrees with trees small
enough to count in full.

## What has to hold first

- **C1** No bound exceeds the true hull area anywhere in its box.
- **C2** The size estimate agrees with a full count on small trees.
- **C3** The search proves the published result (disc, segment, one rectangle: at least 0.1), and refuses a false one (0.1005 for
  the same shapes, whose minimum is about 0.10044).
- **C4** Each part of the bound that C1 protects is broken once on purpose, and C1 catches it.

## Results

| Shapes with the disc and segment | Target | Outcome | Boxes | Time |
|---|---|---|---|---|
| rectangle 0.1727 (the 2020 paper's) | 0.1 | closed | 5,009 | 0.1 s |
| rectangle 0.1727 | 0.1005 | refused, area 0.100495 found | 14,139 | |
| rectangles 0.1421 and 0.2212 | 0.1005 | closed | 471,069 | 6.1 s |
| rectangles 0.1421 and 0.2212 | 0.1010 | closed | 708,235 | 8.6 s |
| rectangles 0.1421 and 0.2212 | 0.1011 | closed | 819,617 | 9.4 s |
| rectangles 0.1421 and 0.2212 | 0.1012 | refused, area 0.101192 found | 1,145,907 | |

A separate optimiser, sharing no code with this one, put the minimum for the two rectangles at 0.101158, between the last two rows.

With worst-case slopes, 0.1005 is estimated at 2.6e13 to 3.8e13 boxes, or 210 to 340 days (two seeds). The slopes used there (0.35
per unit of shift, 0.12 per radian) were guesses, not proved. Both conditions of the first row above are met: go on.

| Check | Result |
|---|---|
| C1 | Holds: at its worst a bound was 2.6e-10 below the area, over 30,000 random boxes. No followed polygon turned back |
| C2 | Six sampled estimates of the 5,009-box tree gave 4,815 to 5,016. For the 8-variable tree at 0.1005, 476,000 against 471,069 |
| C3 | Holds, see the table |
| C4 | All four planted faults are caught. The winding fault never raised a bound above the area. It is caught by the turn it allows |
| C5, added after the run | All 409,809 boxes closed at 0.1011 were sampled at 16 placements each. The least area was 0.101165. They cover the starting box, and with a body at the edge of its range the area was at least 0.124 |

Two faults were found on the way. C1 first passed while comparing nothing, which C4 showed. The rule for choosing which variable to
split could halve a zero-width variable for ever, which C3 showed.

## How to run

```bash
cargo test                                                 # C1, C4, C5: about 40 s, all threads
cargo run --release --bin spike -- prove 0.1011 0.1421 0.2212
cargo run --release --bin spike -- size worst 0.1005 100000 6 1 45 0.1421 0.2212
```

Output of the full runs is in `results/`.

## Not covered

Ordinary floating point is used, without directed rounding. Nothing here is a proof.
