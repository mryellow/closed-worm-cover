# Spike: can the bound be proved in Lean?

Question: can Lean, with no axiom beyond its usual three and no `native_decide`, prove that every convex cover has area more than
0.1004?

Answer: **nothing found stands in the way.** The new bound needs no more boxes than the old one, the kernel would check them all in about
7 minutes, and Lemma 1 is proved. This does not prove the bound: the other steps between Lemma 1 and the theorem are not written in Lean.

## What is changed from docs/0001

Only one rectangle is used, and its angle is written as u = tan(θ/2), with u in [-1, 1]. Then (1 + u²) times the cross product of any two
followed points is a polynomial with rational coefficients in the four shifts and u: of degree 2 in u, and in the shifts of
degree 1 apart from the one term t₁ × t₂. So

- there are no sines, no π and no rounding in the check, and Lemma 2 of `docs/0001` is not needed;
- a weighted average of polygons is one polynomial, found before it is bounded, so nothing is lost by bounding each on its own;
- one lower bound for a polynomial over a box serves both the area and the condition that each cross product is positive.

The condition that a list winds once is `docs/0001` Lemma 1. In Lean: the sum of the angles between neighbours is continuous and a multiple of
2π, so it is constant on the box, and at the centre it is 2π.

## Fixed before the run

| Question | Outcome | What follows |
|---|---|---|
| **S1** Boxes with the new bound, rectangle 0.1727 at 0.1004 (8,847 boxes with the old one) | At most 20,000 | It is used |
| | More | Find what is lost before anything is built on it |
| **S2** Time for Lean's kernel to check a closed box, times the number of boxes, on one thread | At most 10 minutes | 0.1004 is the target, and a higher one is looked at |
| | 10 minutes to 2 hours | 0.1004 is the target, split over files |
| | More than 2 hours | A cheaper check, or a target nearer to 0.1 |
| **S3** Lemma 1 in Lean: the area of a convex set is at least half the sum of the cross products of a list that winds once | Proved, with no `sorry` | The rest of the argument is designed and built |
| | Not proved | Say what is missing. Nothing else is built |

## Results

2026-12-29, Lean 4.36.0-rc2.

**S1: at most 20,000, so it is used.** Rectangle 0.1727 at 0.1004, polygon of 96 sides in the disc: 9,683 to 14,713 boxes for five settings
of the search, of which 4,842 to 7,357 are closed. The kept certificate (`FLOOR=0.3`) has 9,683, of which 4,842 are closed. Without the neighbours on the
disc a closed box has 12.7 items. With a polygon of 48 sides the search does not finish.

**S2: under 10 minutes.** Fifty closed boxes, every 97th, took the kernel 4.4 s, or 88 ms each, so about 7 minutes for 4,842 on one thread. Nothing has been
done to make it faster. The boxes are the real ones; the check of the tree above them was not timed. The theorem depends on `propext` only. Three planted
faults were all refused.

**S3: proved, with no `sorry`.** `area_le` and `turned_le` in `lean/Area.lean` depend on `propext`, `Classical.choice` and `Quot.sound`.

**A higher target with one rectangle.** The least area met at 0.1004 is 0.10043. At 0.1005, 0.1006 and 0.1008, for six rectangles in all, no search
finished within 300,000 boxes. So 0.1004 is taken as the target for one rectangle.

## How to run

```bash
cd search && cargo build --release
MAX=100000 FLOOR=0.3 target/release/search 0.1004 90544 ../results/certificate-0.1004.txt
cd ../lean && lake exe cache get        # Mathlib
lake env lean Area.lean                 # S3
python3 gen.py ../results/certificate-0.1004.txt 97
lake env lean -o Check.olean -i Check.ilean Check.lean
LEAN_PATH=.:$(lake env printenv LEAN_PATH) lean Time.lean   # S2
./faults.sh
```
