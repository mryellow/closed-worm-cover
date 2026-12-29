---
title: A proof in Lean that every convex cover has area more than 0.1004
status: Implemented
date: 2026-12-29
---

# A proof in Lean that every convex cover has area more than 0.1004

## 1. Scope

How the bound is proved so that Lean checks the whole of it: the argument, the numbers and the statement.

### 1.1 Decided here

- **D1** The statement (§2).
- **D2** The curves used and the reduction to five numbers (§3, §4).
- **D3** One lower bound for one kind of polynomial over a box (§5, §6).
- **D4** What the kernel evaluates, and how it is divided (§7, §8).
- **D5** Where the proof stands in the repository (§9).

### 1.2 Not decided here

- How the search finds a certificate.
- A bound above 0.1004, or a proof in Lean about the checker of `docs/0002`.
- Whether and when anything is submitted to a registry.

## 2. The statement

`lean/Challenge.lean` holds it, with Mathlib as its only import. A closed curve of length 1 is a map from [0, 1] to ℂ that is continuous, ends where it
starts, and has variation 1. A convex cover is a convex set S such that for every such curve some isometry of ℂ takes its image into S. The
theorem: the Lebesgue measure of S is more than 0.1004.

Isometries include reflections. That makes more sets covers, so the theorem is the stronger one.

## 3. The curves

With N = 2^20, a = 90,544 and b = N/4 − a:

- the circle of radius 1/(2π) about 0;
- the segment from −1/4 to 1/4, traversed twice;
- the rectangle with corners (±a ± bi)/N, whose perimeter is 1.

Each has variation exactly 1. For the segment and the rectangle it is the sum over straight pieces. For the circle it is at most 1 because the map is 1-Lipschitz,
and at least 1 as the limit of the perimeters of its regular polygons.

A convex set that contains the circle contains the closed disc D.

## 4. Five numbers

Let S be a convex cover. The moves below are isometries, so they keep its area and keep it convex.

1. Move S so that it holds D about 0.
2. The ends of the segment's copy are m ± e with |e| = 1/4. Turn S about 0 so that e = 1/4.
3. Reflect S in the axes, as needed, so that Re m ≥ 0 and Im m ≥ 0. This keeps D and the pair ±e.
4. An isometry of ℂ is z ↦ t + cz or z ↦ t + c z̄ with |c| = 1. The corner set of the rectangle is closed under conjugation and under change of sign. So S holds
   t + cv for all four corners v, and c may be replaced by −c. Take Re c ≥ 0. Then c = (1 + iu)²/(1 + u²) with u = Im c/(1 + Re c), and
   |u| ≤ 1.

So S holds D, m ± 1/4 and the four points t + cv, with Re m, Im m ≥ 0 and |u| ≤ 1. The five numbers are the coordinates of m and t, and u.

**Far placements.** If S holds D and a point w with |w| ≥ d, turn S so that w > 0. The list of w and of 49 points of D from the direction i, through −1, to −i winds
once about 0, and its area grows with |w|. d is chosen so that the area is more than 0.1004 at |w| = d.

- With Re m ≥ 0, |m + 1/4|² ≥ |m|² + 1/16.
- Of the corners v and −v, one has |t + cv|² ≥ |t|² + |v|².

So if a coordinate of m is at least U_1, or one of t is at least U_2 in size, the area is more than 0.1004, where U_1² + 1/16 ≥ d² and U_2² + |v|² ≥ d².
What is left is one box of the five numbers.

## 5. The area of a list

For a cyclic list of points p_1, .., p_k of a convex set S that also contains 0, with p_i × p_{i+1} > 0 for every i: if exactly one or no i has Im p_i < 0 ≤ Im p_{i+1}, the area
of S is at least ½ Σ p_i × p_{i+1}. If the points move continuously over a connected set of placements, with every product positive all over it, it is enough to count
the i at one placement. This is Lemma 1 of `docs/0001`, whose proof is followed.

In step form: the turn from p_i to p_{i+1} is arg(p_{i+1}/p_i), in (0, π). The sum of the turns is 2π times the number of i counted above. So it is a continuous function with
values in 2πℕ, and cannot pass from at most 2π to 4π or more.

## 6. One kind of polynomial

A followed point is a fixed rational point of D, m ± 1/4, or t + cv. For any two of them p and q, (1 + u²)(p × q) is a polynomial with rational coefficients of the form

(1 + u²)(α₀ + α·z + κ m × t) + (1 − u²)(β₀ + β·z) + 2u(γ₀ + γ·z),

where z is the vector of the coordinates of m and t. If both points are corners, the constants p × q are those of the rectangle itself, because a turn keeps them.
Sums and multiples of such polynomials have the same form.

**Bound over a box.** Expand at the centre exactly. The value at the centre stays. Each other term is a coefficient times a product of changes, and is at least
minus the size of the coefficient times the half-widths. The term in the square of the change of u is taken as a whole, and counts only where it is negative. The
result is a lower bound of the polynomial over the box, found with whole numbers and no rounding.

It is used twice: to show that a product p_i × p_{i+1} is positive over the box, and to show that the weighted sum of several lists, less
2 · 0.1004 · (1 + u²), is positive over the box. The weighted sum is made first and bounded after. If a weighted average of the areas of lists is more than 0.1004, one of them is.

## 7. What the kernel evaluates

Lengths and u are whole numbers of units of 1/N, and products are in units of 1/N². The target is rounded up. The certificate is a tree: a box is halved across one of the
five variables, or closed by lists with whole-number weights. It holds no coordinates, sizes or areas.

The check of a closed box: every step of every list has a positive bound; in each list at most one step goes up through the axis at the centre of the box; the
weights add to the fixed total; and the bound of the weighted sum is positive. A run of neighbours on D is one item of a list, and its sum comes from a table of partial sums, itself checked once
against the points. For a box to be halved, its half-width is even.

Each of these is a function from the certificate to a truth value, with a proof in Lean that if it is true the area is more than 0.1004 for every placement in the box. The
kernel evaluates the function. `native_decide` is not used, so the compiler is not trusted.

The points of D are 96 whole-number points. That each is in D needs only π < 3.141593, which Mathlib has.

## 8. Parts

The top of the tree is cut into parts. Each part is a theorem in a file of its own, about its own box, so that files are checked at the same time and none is long.
The theorem for the starting box follows from those of the parts by the halvings of the top.

## 9. In the repository

`lean/` is a Lake project of its own, pinned to the Lean and Mathlib of the spike. It holds `Challenge.lean`, `Solution.lean`, which states the same definitions and theorem and proves it, the library
`ConvexCover`, and `comparator.json`. Every source file uses Lean's module system and has at most 10,000 lines. The files of the certificate are written by a program from the
search's output. That program and the search are not trusted.

## 10. Observations relied on

- Mathlib has the variation of a function on a set and its sum over adjoining intervals, the isometries of ℂ, continuity of arg off the negative axis, and the change of area under a
  linear map. `area_le` and `turned_le`, which are §5, are proved in `spikes/0004-lean`.
- The search closes the starting box with 9,683 boxes, of which 4,842 are closed: `spikes/0004-lean`.
- Lean's kernel takes about 88 ms for a closed box, so about 7 minutes in all: `spikes/0004-lean`.

## 11. Provenance

- u is used in place of the angle because then no sine, no π and no rounding enters the check, and Lemma 2 of `docs/0001` is not needed.
- One rectangle is used. No certificate was found with one rectangle at 0.1005. With a square too, 0.1010 is
  reached, but with forty times the boxes.
- A theorem that the checker of `docs/0002` is right would not prove 0.1023 in Lean, since the run of the checker would still be outside it.
- The certificate is part of the Lean sources, because a proof that reads a file would depend on more than the kernel.
