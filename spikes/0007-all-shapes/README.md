# Spike: one argument for all shapes at once

Question: can a bound on the area of every convex cover be had by an argument about the shape S itself, with no search over where the curves sit?
Two ways are tried. Both turn S into something simpler, and what the curves demand of it into a question in angles alone.

1. **Perimeter.** S holds the disc of radius r = 1/(2π), so |S| ≥ (r/2) · perimeter(S). The perimeter is the integral of the width, and the width of S at each angle is at least that of every curve in it. Shifts do not change a width.
2. **Steiner.** Make S symmetric about a line by sliding its chords. The area stays, S stays convex, and what was inside stays inside its own symmetric image. Do it for the line of the segment and then for the line square to it. Each curve is then replaced by an image that depends on its angle alone.

Answer (2026-12-30): **yes for a part of the way, and no for the rest.**

- **A bound by hand and one variable: every convex cover has area at least 0.09773.** It uses the disc, the segment and the square, and the one variable is the angle between segment and square. The best bound with no search in what was read is 0.0966945 (Füredi and Wetzel 2011, pages 2 to 4).
  Khandhawit, Pagonakis and Sriswasdi 2011 (arXiv:1101.5638) use the same three curves and the same one angle, and get 0.0879873. Whether the argument is new is not known: see section 2 of `ARGUMENT.md`.
- **This way stops near 0.098**, by numbers only. It cannot reach the 0.1023 of the search.
- **The Steiner way is valid and gives nothing**: 0.0963296 on all 50 curves tried.
- **For covers with a centre, 0.10046 comes from one variable.**
- **Most of the angles need no shifts.** For the five curves of the search for 0.1023, the bounds here settle 77 % of random angles with no shift at all. The angles near the least hull still need the search.
- **What a least hull must satisfy** is a balance of loads, and the arrangement of 47 curves of spike 0006 meets it. That arrangement is a kink: 36 straight sides, touched by 113 corners of 19 curves.

No argument here can meet the upper bound. `ARGUMENT.md` has the proofs, what each rests on, and a table of what failed and why. No mathematician has read it.

## Fixed before the run

| Outcome | What follows |
|---|---|
| **P1** The perimeter bound with the disc, the segment and one more curve is over 0.0963296 | A bound in one variable. Look for the best curve, and for the value with all curves |
| **P2** It is not | The perimeter sees no more than the disc and the segment. Drop it |
| **P3** Some known cover has perimeter/(4π) under 0.1023 | The perimeter cannot reach what the search has. Say where it stops |
| **S1** The Steiner bound with the disc, the segment and one more curve is over 0.0963296 | A bound in one variable with the area itself. Find the best curve, then two |
| **S2** It is not: every third curve has an angle at which its image lies in the hull of the disc and the segment | The symmetric image loses too much. Drop it |
| **S3** With many curves the Steiner value stays under the search's 0.1023 | The loss from the images is the limit. Say what it is |
| **S4** It goes over 0.1023 with at most three angles | A shorter proof of a better bound is in reach. Design the check |

## What has to hold first

- **C1** Both ways give 0.0963296 for the disc and the segment alone.
- **C2** The image of a set has the same area, and the image of a part lies in the image of the whole, on random polygons. A planted fault (chords cut short, or the image of a turned copy) has to break it.
- **C3** The hull of the images is never larger than the hull of the curves as placed, on random placements. This is the theorem itself, tested. A planted fault has to break it.
- **C4** (r/2) · perimeter is never more than the area for random convex shapes that hold the disc. A planted fault has to break it.

## Results

**Outcomes: P1 and S2.** P3 holds only by numbers: no proved cover has so small a perimeter, but the game below stops near 0.098.

| Bound | Curves | Free angles | Value | Rests on |
|---|---|---|---|---|
| Perimeter | disc, segment | 0 | 0.0963296 | by hand |
| Perimeter | and the square | 1 | **0.09773** (0.0977366 at the least) | by hand, and a check at 39,271 angles with the step allowed for |
| Perimeter, with the square as a second weight | the same | 1 | 0.09788 | the same kind of check |
| The weights of section 3 | the five of the search for 0.1023 | 3 | 0.09817 | least over 20,000 random draws: numbers only |
| Covers with a centre only | disc, segment, rectangle 0.1727 | 1 | **0.10046** | by hand, and a check at 39,271 angles |
| Steiner | disc, segment, any of 50 curves | 1 | 0.0963296 | numbers only |

**How far the perimeter goes (numbers only).** A loop between arrangements and curves, in widths alone: 0.097972 with 22 curves in one run, and 0.097983 with 18 in another. Curves without a centre: 0.098069 with the square and a triangle, 0.098117 with a pentagon too.
The hull of the 47 curves of spike 0006 has perimeter/(4π) = 0.09995 against its area 0.104744. The cover of area 0.109855 has 0.104547.

**Shifts are not needed at most angles (numbers only).** For the five curves of the search, with the three angles drawn at random:

| Target | Settled with no shifts | With the disc's weight alone |
|---|---|---|
| 0.1000 | 95.2 % | 90.1 % |
| 0.1004 | 92.4 % | 85.5 % |
| 0.1023 | 77.2 % | 54.9 % |

**Balance on the 47 curves (numbers only).**

| "Touches" means within | Sides | Touching corners | Curves | Left over, of a total load 1.256 |
|---|---|---|---|---|
| 1e-12 | 52 | 104 | 13 | 0.395 |
| 1e-8 | 41 | 107 | 13 | 0.018 |
| 1e-6 | 36 | 113 | 19 | 0.00019 |
| 1e-4 | 25 | 141 | 36 | 0.00011 |
| 1e-6, one curve moved by 0.002 | 38 | 103 | 15 | 0.355 |

| Check | Result |
|---|---|
| C1 | Holds to 1e-12, by the perimeter, by the hull and by the closed form |
| C2 | Holds on 1,500 pairs, areas kept to 7e-15. The image of a shifted curve is the same on 300. The image lies in that of (K − K)/2 on 600 |
| C3 | Holds on 800 random placements with the line at a random angle. The least margin is 0.0059, so no case is near equality |
| C4 | Holds on 3,000 shapes, and is reached to 1e-15 |
| Theorem 1 on 1,500 random placements, with flips and shifts | Never fails, and is reached to 1e-6 in 125 |
| Fact B on 3,767 placed curves | Never fails, and is reached |
| Two programs for the integral of the greatest width | Agree to 7e-16 at 400 angles |
| The hull with the disc against a polygon of 20,000 sides | Agree to 4.1e-9 on 60 cases, which is how much shorter that polygon is than the circle |
| Planted faults | `perimeter.py` 7 of 7, `steiner.py` 3 of 3, `centre.py` and `balance.py` 1 each, all caught |

## What went wrong on the way

- **The first hull program was wrong at kinks.** It read which point is outermost on a grid of angles, and missed narrow stretches. At the least hull of `centre.py` it was low by 5e-6. It now finds every crossing angle. The numbers above are from the new one.
- **A gain that was not there.** With the line free, the Steiner bound first gave 0.0972 for the square. That mixed the two orders of sliding. Done in one order it is 0.0963296.
- **The balance law first failed by 0.03.** Rounding had cut each straight side of the outline into several, and loads were shared only inside each piece. With the pieces joined it holds.
- **A descent by linear programs** from the 47 curves found nothing lower. It is not kept: its model of the hull was not right until the same joining, and then it had no step to take.
- **The loop of `game.py` jumps** without a start from the round before: one run showed 0.1057 and then 0.0982 for the same curves. Its values are upper estimates of a least value.

## Added after the first runs

The weights of section 3, covers with a centre, the balance law and `prefilter.py` were not in the table above. They came from the first results.

## How to run

```bash
python3 perimeter.py && python3 perimeter.py fault        # Theorem 1, Fact B, the square: 10 s each
python3 centre.py && python3 centre.py fault              # covers with a centre: 10 s each
python3 steiner.py && python3 steiner.py fault            # 30 s and 10 s
python3 prefilter.py 20000 1                              # 6 s
python3 game.py 180 60 2 55                               # stops by time, so it does not repeat exactly
python3 nocentre.py 0; python3 nocentre.py 1; python3 nocentre.py 2      # 2, 11 and 29 s
D=../0006-no-search/results; python3 balance.py self && python3 balance.py $D/curves47.txt $D/places47.txt && python3 balance.py $D/curves47.txt $D/places47.txt fault
```

All need numpy, and `game.py`, `nocentre.py` and `balance.py` need scipy.

## Not covered

- Whether the perimeter argument is new. Chakerian and Klamkin 1973, the likeliest place for it, was not read.
- Rounding. Every number is floating point. The two checks in one variable allow for the step, not for rounding.
- Fact B is standard, and no source was read for it. Theorem 6 was not tested on a case with two corners at one place.
- The values "numbers only" are least values found. A better arrangement or a worse curve may have been missed.
- Whether every curve's Steiner image fits in the hull of the disc and the segment at some angle is not proved.

## What to try next

1. Put the weights of section 3 in front of the checked search: a box of angles whose greatest weight is over the target needs no shifts.
2. Take the hull of D and the placed segment as the weight. It is exact for three curves, and the third curve's shift enters through a convex function. That may give 0.1004 in three variables, not five.
3. For covers with a centre, the three angles of the five curves give 0.10255 by the numbers of spike 0006. That is a check in three variables.
4. The least perimeter of a cover is a problem with a linear aim. The mean over angles of `closed-worm-criterion` may settle it exactly.
