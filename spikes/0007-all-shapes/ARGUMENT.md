# Bounds that treat all shapes at once

No mathematician has read this. Each claim says what it rests on: **by hand**, **with a computer check**, **numbers only**, or **a guess**.

r = 1/(2π). D is the disc of radius r. S is a convex cover: a convex set that holds a congruent copy of every closed curve of length 1. For a curve K, h_K is its
support function, w_K(u) = h_K(u) + h_K(−u) its width across the direction u, and K' its copy in S. Angles of directions are taken modulo half a turn.

## 1. Two facts that are used

**Fact A.** If a convex S holds a disc of radius ρ, then |S| ≥ (ρ/2) · perimeter(S).

*Proof.* Let S be a polygon and O the centre of the disc. S is the union of the triangles from O to its sides. The line of each side does not cut the disc, so each triangle has
height at least ρ. So |S| ≥ (ρ/2) Σ sides. A convex S is a limit of polygons that hold it, and area and perimeter pass to the limit. ∎ There is equality exactly when every side touches the disc.

**Fact B.** Let T be a convex polygon inside a convex S, with sides of length ℓ_e and outward normals n_e. Then |S| ≥ ½ Σ ℓ_e h_S(n_e).

The right side is the mixed area V(S, T). The fact is that V is symmetric and grows with each set, so V(S, T) ≤ V(S, S) = |S|. This is standard, and no source was read for it here.
`perimeter.py` tests it on 3,767 placed curves: it never fails, and it is reached with equality. If T has a centre, opposite sides pair up, and the sum is over pairs with w_S in place of h_S:
it then depends on S through its widths alone. Fact A is Fact B for a disc.

**Cauchy.** perimeter(S) = ∫ w_S(u) du over half a turn. So a closed curve of length 1 has mean width 1/π.

## 2. The perimeter bound

**Theorem 1 (by hand).** Let K_1, .., K_n be closed curves of length 1. Every convex cover S has

  |S| ≥ (1/4π) · min over angles θ_i and flips of ∫ max(1/π, w_{K_1}(±(u − θ_1)), .., w_{K_n}(±(u − θ_n))) du.

No shift appears. The integral is over half a turn.

*Proof.* S holds a circle of length 1, so by Fact A, |S| ≥ (r/2) perimeter(S) = perimeter(S)/(4π). By Cauchy the perimeter is ∫ w_S. S holds a copy K_i' of each curve, and a set is at least as wide as
any part of it, so w_S(u) ≥ w_{K_i'}(u) for every u. The width does not change with a shift. A turn by θ takes w(u) to w(u − θ), and a flip takes w(u) to w(−u). The disc gives 1/π. ∎

**Disc and segment.** With the segment along 0 the integrand is max(1/π, ½|cos u|), and the bound is 0.0963296. That is the area of the hull, because every side of that hull touches the disc.

**Corollary 2 (the square; by hand, with a check in one variable).** Let the segment lie along 0 and a side of the square of side 1/4 along θ. Put

  F(θ) = ∫ max(1/π, ½|cos u|, ¼(|cos(u − θ)| + |sin(u − θ)|)) du.

Then every convex cover has area at least min F/(4π), and min F = F(0) = ½ + √2/2 + (√2/2) sin γ − 2γ/π with cos γ = 2√2/π. So

  **|S| ≥ 0.09773.**

*F(0).* For |u| ≤ 45° the segment is widest: ½cos u ≥ ¼(cos u + |sin u|), and it is over 1/π up to 50.46°. That part gives √2/2. From 45° to 135° the square's width is (√2/4) cos of the angle to its nearer diagonal, at 45° or 135°. It is over ½|cos u| there, and over 1/π within γ of a
diagonal. That part gives 2((√2/4) sin γ + (1/π)(π/4 − γ)).

*The least value.* F(θ + 90°) = F(θ) = F(−θ), so 0 ≤ θ ≤ 45° is enough. The square's width has slope at most 1/4, so |F(θ) − F(θ')| ≤ (π/4)|θ − θ'|. `perimeter.py` finds F at 39,271 angles, 0.00002 apart, by exact crossing angles and closed-form integrals.
The least is at θ = 0, where F/(4π) = 0.0977366. With the step allowed for, F ≥ 1.228187, which is 0.0977360. Rounding is not covered, so this is not "proved" in the sense of `AGENTS.md`. The stated 0.09773 leaves a margin of 6e-6 for it.

**How this stands to what is known.** Füredi and Wetzel 2011 (pages 2 to 4, read) get 0.0963296 from the disc and the segment by a theorem of Fáry and Rédei, then 0.0966688 with a thin rectangle, then 0.0966945 with a rectangle with round ends (their 0.386778 for
length two, "computational details" omitted). They state that no curve with a centre gives more with the disc alone. So a bound that looks at each curve only together with the disc stops at 0.0966945, and an angle between two curves is needed for more. Corollary 2 has one such angle.
The bounds 0.0975 (arXiv:1905.00333) and 0.1 (arXiv:2004.03063) of Grechuk and Som-am are by box search. The first is for the circle, the regular triangle and a thin rectangle.

**The nearest earlier work.** Khandhawit, Pagonakis and Sriswasdi 2011 (arXiv:1101.5638, section 4, read) take the same three curves, the segment, the circle and the square of side 1/4, with the one angle and no shifts, and get 0.0879873.
They measure the hull against the segment or against the square. Corollary 2 measures it against the disc, which brings in the whole perimeter, and that is the difference. Their inequality for a rectangle and four points is close to the rectangle's weight in Theorem 3, so that weight is not new.
Bezdek and Connelly 1989 (Amer. Math. Monthly 96, 789-806, the passages on perimeter read) use Cauchy's integral of the width for the least perimeter of a cover by shifts alone. They do not bound the area with turns by it.

A quick search (2026-12-30) found neither 0.09773 nor this argument for closed curves. That does not show it is new. Chakerian and Klamkin, "Minimal covers for closed curves" (Math. Magazine 46, 1973, 55-61), was **not read**: no text of it was found.
Bezdek and Connelly cite Chakerian and Klamkin for a similar use of Cauchy's formula, so it has to be read before anyone calls the argument new.

## 3. More weights, and where this stops

**Theorem 3 (by hand, from Fact B).** Let T be any closed convex curve of length 1 with a centre, a polygon. Every convex cover has |S| ≥ ½ Σ over pairs of opposite sides of ℓ_e · W(n_e), where W is the greatest width of the placed curves, T among them, and n_e is taken as T is placed.

- The disc: the integral of W over 4π. This is Theorem 1.
- The segment: W(across the segment)/4. Half of chord times width.
- The rectangle p by q: (p · W(across p) + q · W(across q))/2. For the square: (W(θ) + W(θ + 90°))/8.

So the bound is the least over the angles of the greatest of these. Each weight is linear in the widths, so no shift appears.

- **Square as a second weight (one variable, floating point):** the least over θ is 0.097892, at 21.6°; with the step allowed for, 0.097880.
- **The five curves of the search for 0.1023 (numbers only, `prefilter.py`):** over 20,000 random sets of the three angles the greatest weight is over 0.1023 in 77.2 % of them, and over 0.1004 in 92.4 %. Its least value found is 0.09817.
  So most of the angles need no shifts at all, but the angles near the least hull do.

**Where it stops (numbers only).** `game.py` plays arrangements against curves in widths alone, with the disc's weight. With 3 curves the value is 0.097737. With 22 curves it is 0.097972 in one run, and with 18 curves 0.097983 in another, and the search for a worse curve then finds none.
Curves without a centre add little (`nocentre.py`): the least perimeter over 4π of a hull of the disc, the segment and the square is 0.097737; with a regular triangle 0.098069; with a regular pentagon too, 0.098117. Shifts are allowed there. So this way gives about 0.098, not more.

**A limit that is certain (by hand, given a cover).** Theorem 1 can never give more than perimeter(S)/(4π) for any convex cover S. For the rectangle a by b with one corner cut, of `closed-worm-criterion`, the perimeter is 2(a + b) − (2 − √2)s = 1.313773, so that is 0.104547. The hull of the 47 curves of spike 0006, of area 0.104744, has an outline 1.2560 long (`balance.py`), and that over 4π is 0.09995:
its sides miss the disc by 4.6 % of the area.

**Why it stops.** The bound is exact only for shapes all of whose sides touch the disc. The shapes of least perimeter are not the shapes of least area.

## 4. Covers with a centre

**Lemma (spike 0006).** If S = −S is convex and holds K, it holds (K − K)/2 about its own centre. *Proof.* Let c be the centre. With K' in S, 2c − K' is in S, and so is the mean of the two, which is c + (K' − K')/2. ∎

**Theorem 4 (by hand, with a check in one variable).** A convex cover with a centre has area at least the least hull of D, the segment and the rectangle 0.1727 by 0.3273, all about one centre, over the one angle between segment and rectangle. That is **0.10046**.

`centre.py` finds the hull at 39,271 angles from 0 to 90°. The least is 0.1004663 at 40.89°, as in spike 0006. The step is allowed for by: a turn by δ moves the corners by at most 0.1851 δ, and a hull grows by at most perimeter · e + πe² when its points move by e.
Floating point. So in this class the bound of the Lean proof comes from one variable.

## 5. Steiner images: true, and empty

Slide the chords of S square to a line until their middles are on the line. The area stays, S stays convex, and a part of S goes into the image of the whole. Do it for a line through the centre of D and then for the line square to it.

**Theorem 5 (by hand; tested by `steiner.py`).** |S| is at least the area of the hull of D and the images of the placed curves. The image of a curve does not depend on its shift. The image of K lies in the image of (K − K)/2 at the same angle.

*Proof of the last part.* Let c(x) be the chord of K at x. If K has chords at x₁ and x₂, then (K − K)/2 has at (x₁ − x₂)/2 a chord of length at least (c(x₁) + c(x₂))/2. So where K has chords over s on a stretch of length λ, (K − K)/2 has chords over s on the stretch from −λ/2 to λ/2. ∎

So this bound has angles only, and it is about the area itself. **But it gives nothing (numbers only).** With the line along the segment, each of 50 curves has an angle at which its image lies inside the hull of D and the segment: rectangles, the square, regular polygons, 20 random curves with a centre and 20 without.
The least hull is 0.0963296 for every one. A search over curves with two to five side directions found no gain either (16 runs, not kept). A turned curve's image is rounder than the curve, and the turn can be chosen. With the line at an angle φ to the segment, the segment's image is only |cos φ|/2 long. For the square and
two rectangles every line was tried on a grid of 1°, and the best line still gives 0.0963296. Whether every curve has such an angle is not proved.

## 6. What a least hull must satisfy: balance

**Theorem 6 (by hand; standard for a maximum of smooth functions).** Take finitely many polygons and a placement where the area of their hull is least among nearby placements. Let the outline press on itself with force 1 for each unit of length. Then each straight side's load can be shared among the corners that touch that side,
with the same sum and the same moment as an even load, so that on every polygon the loads add to 0 and have no torque.

*Proof.* Near the placement the hull's area is the greatest of the areas of the polygons through sublists of the touching corners, in their order along the outline, and in either order for corners at one place. Those areas are smooth in the placement. At a least value of a greatest of smooth functions, 0 is a mean of the slopes of those that are greatest.
The slope of a polygon's area in a corner p is (p_next − p_prev) turned a quarter, halved. Along one side that is a load at each listed corner, with the side's sum and moment. A shift or turn of a curve moves all its corners together, so its slope is the sum and the torque of its loads. ∎
The program tests the weaker form in which any sharing with the right sum and moment is allowed.

**On the arrangement of 47 curves (numbers only, `balance.py`).**

- With each side of the hull shared half and half between its two ends, the law fails: what is left over is 0.19 of a total load 1.256. The plain slope of the area is not 0.
- With "touches" as within 0.000001, the outline is 36 straight sides touched by 113 corners of 19 curves. Then the law holds to 0.0002.
- With one curve moved by 0.002 the left over is 0.35.

So the arrangement is, as far as this shows, a least hull, and it is a kink: several curves touch each side. The outline of a best cover should then be made of sides that each stop several curves. This could have shown that the arrangement can be lowered. It did not.

**For the segment** the law says: its two ends carry equal and opposite loads along it. In the arrangement the corners next to each end are 0.1081 and 0.1080 apart, across the segment.

**A guess for a least cover.** Each curve that only just fits is held at two or three points whose normals meet in one point, and the boundary's length, as a measure on directions, is a mixture of these holds. This is the law above with infinitely many curves. It is not proved, and it is a local condition: it cannot by itself give a bound.

## 7. Every support line is needed

**Theorem 7 (by hand).** A convex cover of least area exists. Let S be one, u a direction and ε > 0. Then some closed curve of length 1 has no copy in S that stays ε away from the support line of S with normal u.

*Proof.* Existence: take covers whose areas go to the least value, each moved so that its disc is at 0. A convex set that holds D and a point at distance d has area at least rd, so they are bounded, and a subsequence converges. The limit has the least area. It is a cover, because the copies of a curve in the sets have a limit point among the
motions, and that copy lies in the limit. For the rest: if every curve had such a copy, S cut by the line moved in by ε would be a cover. It is convex and it misses the support point, so it is smaller. ∎

**Corollary (by hand, given the cover of area 0.107046 and the check of Corollary 2).** A least cover has perimeter from 1.2281 to 4π · 0.107046 = 1.3452, by Fact A and Corollary 2. Its diameter is at most 0.6726, half of that. Its least width is at most 2 · 0.107046/0.5 = 0.4282, as area ≥ half of diameter times least width.

## 8. What does not work, and why

| Idea | Outcome |
|---|---|
| Each curve with the disc alone | Stops at 0.0966945 (Füredi and Wetzel) |
| Perimeter, and other weights linear in the widths | 0.09773 by hand and one variable. About 0.098 at best |
| Level sets of the width: the set where W > s is at least as large as that of any one curve | Free of angles, but it sees one curve at each level, as the bounds with the disc alone do. Not worked out |
| Steiner images | Valid, and equal to 0.0963296 on all 50 curves tried |
| The part of S that has a centre, S ∩ (2c − S), as a weight | It shrinks to first order in the shift of the segment, and the hull grows only to second order. Not worked out |
| (S − S)/2, which has a centre and the same widths | Its area is up to 3/2 of that of S (Rogers and Shephard; no source read here). Too much |
| The hull of D and the placed segment as a weight | Exact for three curves, but the shifts come back: five variables |
| Balance | A local law. It tests an arrangement, and gives no bound |

The pattern: what is linear in the support function loses the shifts and stops near 0.098. What keeps the area keeps the shifts, or rounds the curves.
