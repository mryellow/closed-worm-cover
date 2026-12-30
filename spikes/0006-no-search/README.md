# Spike: can the lower bound be had by an argument, and can the two bounds meet

Question: the search of `docs/0001` spends most of its work on where the curves sit. Can the shifts be removed by an argument, so that only the angles are
left? And is there a class of covers in which the bound from below and the bound from above meet?

Answer (2026-12-30): **the shifts can mostly be removed by an argument, and the two bounds do not meet on any short list of curves.**

- Shifts are 8 of the 11 variables of the search for 0.1023, and they lower the least hull by only 0.00015. `ARGUMENT.md` has an exact formula for what they can gain.
- With 47 curves the least hull found is **0.10474**, against 0.1024 to 0.1027 with five to seven. So the best cover has more area than the notes of spike 0005 suggest, by numbers only. This is not a bound.
- The value kept rising with the number of curves, and the covers found have many edges. Nothing here points to a simple best shape.

## Two ideas

1. **Shifts.** Fix the angles. If all bodies shift along one direction, each at its own speed, the hull's area is a convex function of time (a shadow
   system). For bodies with a centre the area is also the same when all shifts change sign. So a shift of all bodies along one line never helps.
   Only shifts that span the plane can.
2. **Covers with a centre.** If S = −S is convex and holds K, it holds (K − K)/2 about its own centre. So for a bound from below, curves with a centre are
   enough, all of them centred, and a placement is one angle and a flip. **Changed after the run:** this first said that only such curves matter. That is false for the value from above. Such a curve is a mean of segments, so the shortest curve that escapes is a covering problem with
   weights at least 0.

## Fixed before the run

| Outcome | What follows |
|---|---|
| **A1** The least centred hull is the least hull, to 1e-6, for the curves of 0.1004 and of 0.1023 | The shifts can be dropped: look for a proof |
| **A2** It is more, by a known amount | Idea 1 alone is not enough. Say what shifts gain, and where |
| **B1** For covers with a centre the two values agree to 1e-4, with at most about 8 curves that matter | A conjecture for the exact answer in that class, and a proof is worth designing |
| **B2** They agree, with a number of curves that keeps growing | The answer there needs a continuous argument |
| **B3** They do not agree | The class is no easier than the general one |

## What has to hold first

- **C1** The least hull of the disc and the segment is 0.0963296, and for the curves of `spikes/0002-better-shapes` it is 0.102400, with shifts.
- **C2** The area is convex in time along random shadow systems, and even. A planted fault, two directions at once, has to break the first.
- **C3** For covers with a centre, the rectangle 1/π by 0.385589 has least scale 1. A smaller one is refused.

## Results

**Shifts.** Least hulls found, with the disc and the segment:

| Other curves | Centred | With shifts | Outcome |
|---|---|---|---|
| none | 0.0963300 | 0.0963300 | equal, and proved in `ARGUMENT.md` |
| rectangle 0.1727 | 0.1004664 | 0.1004363 | A2 |
| rectangles 0.1168, 0.1777 and the square | 0.1025494 | 0.1024037 | A2 |
| `results/curves8.txt` | 0.102591 | 0.101990 | A2 |
| `results/curves47.txt` | 0.104862 | 0.104744 | A2, few repeated hits, so these may still be too high |

![The 47 curves in the tightest arrangement found](results/geometry47.svg)

The last row's arrangement is in `results/places47.txt` (angle, shift and flip of each curve). `draw.py` finds its area again by separate code, 0.104744, and draws it. Only 13 of the 47 curves reach the outline.
The others can matter only by ruling out other arrangements, and which of them are needed was not tested.

What shifts gain at fixed angles, for the two rectangles and the square, over 3,000 random sets of angles (the first rows):

| Centred area | Greatest gain | Least hull with shifts |
|---|---|---|
| 0.1025 to 0.1030 | 0.00030 | 0.102549 |
| 0.1030 to 0.1035 | 0.00064 | 0.102750 |
| 0.1040 to 0.1045 | 0.0018 | 0.102582 |
| 0.1060 to 0.1065 | 0.0033 | 0.103041 |

So a proof over angles alone must allow for the gain. It is small only near the least hull.

**Covers with a centre.** After 12 rounds the value from below was 0.1049 with 47 curves. That from above, against curves with a centre only, was 0.1061. They had not met, and the number of curves was still growing. So none of B1 to B3 is shown. The trend is that of B2.

| Check | Result |
|---|---|
| C1 | Holds: 0.0963300 with a polygon for the disc, and 0.1024037 |
| C2 | Holds on 50,000 random systems. With two directions at once the middle is higher by up to 0.0025 |
| C3 | Failed at first (0.985), from turns by whole steps of 2°. With fine turns it is 0.9992 to 0.9996, and the smaller rectangle is refused at 0.983 |
| Lemma 2 | 37,910 placements agree to 2e-16, and the hull is never less. With one sign planted wrong they differ by 0.046 |

## What went wrong on the way

- **A shape at 0.10511 was refuted.** 60 starts a round missed a curve that 900 found. It is 0.1085 at best. The same test moved the other shape from 0.10565 to 0.1061.
- **Values from below on a grid of directions are too high.** Eight curves gave 0.10345 on the grid, and 0.10199 with exact corners and shifts. Only the values of `release` are quoted above.
- **No shape here was tested against curves without a centre.** The attack program of spike 0005 crashed on shapes with so many edges.

## How to run

```bash
g++ -O3 -march=native -pthread shifts.cpp -o shifts && ./shifts convex 50000 1 && ./shifts lemma 40000 1     # add "fault" for the planted ones
./shifts min 3000 1 .1168 .1777 .25; DISC=180 ./shifts gain 3000 1 .1168 .1777 .25                           # 2 minutes; 40 s
g++ -O3 -march=native -ffast-math -pthread release.cpp -o release && ./release results/curves47.txt 99999 5 3 .02     # 40 s; SIZE 1 for random places
g++ -O3 -march=native -ffast-math -shared -fPIC -pthread arrange.cpp escape.cpp -o arr.so                    # needs numpy:
ARR=./arr.so OUT=a.npz python3 centred.py 60 4 12 1.5 60 3 1; python3 corners.py a.npz a.txt; ARR=./arr.so python3 recheck.py a.npz 900 35 3 77
python3 draw.py results/curves47.txt results/places47.txt results/geometry47.svg                              # the picture
```

The runs of `centred.py` stop by time, so they do not repeat exactly. The two sets of curves are kept in `results/`.

## Not covered

Everything but the lemmas is floating point and random search. A least hull that was found is an upper estimate of the true one.
