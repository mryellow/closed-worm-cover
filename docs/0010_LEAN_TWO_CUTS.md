---
title: A proof in Lean that a convex cover of area less than 0.1075 exists
status: Implemented
date: 2026-12-30
---

# A proof in Lean that a convex cover of area less than 0.1075 exists

## 1. Scope

How it is proved, so that Lean checks the whole of it, that one hexagon holds a congruent copy of every closed curve of length 1: the statement, the argument and the numbers.

### 1.1 Decided here

- **D1** The statement (§2).
- **D2** The hexagon, and its area (§3, §9).
- **D3** What stops a curve at a turn and its half turn (§4).
- **D4** The facts about the support function that the proof uses, and where the angles start (§5, §6).
- **D5** The tree, and what the kernel evaluates for a leaf (§7, §8, §10).
- **D6** Where the proof stands in the repository (§11).

### 1.2 Not decided here

- How the tree is found.
- A smaller cover, or one that needs no reflections.
- How the numbers of a certificate are written in the Lean sources.

## 2. The statement

A closed curve of length 1 and a convex cover are as in `docs/0005` §2. The theorem: some convex cover S has Lebesgue measure less than 0.1075.

An isometry may be a reflection. That makes more sets covers, so this theorem is weaker than one without reflections.

## 3. The hexagon

Angles are in steps of π/1152. A place is an angle that is a multiple of 16. Write u(y) for the unit vector at the angle y, and let

| | Value | Over 2^40 |
|---|---|---|
| w₁ | near 1/π | 349985421446 |
| w₂ | near 0.3680 | 404620279022 |
| l | near 0.025 | 27487790695 |
| r | near 0.37517 | 412511084191 |

S is the set of all z with 0 ≤ u(0) · z ≤ w₁, 0 ≤ u(544) · z ≤ w₂ and l ≤ u(320) · z ≤ r. It is convex, as an intersection of half planes.

Write A = sin 85°, B = sin 35° and C = sin 50°. Then A u(320) = B u(0) + C u(544). Put τ₁ = A r and τ₂ = B w₁ + C w₂ − A l. With these numbers τ₁ ≤ τ₂.

## 4. What stops a curve

Let K be a compact set that is not empty and h(y) = max over z in K of u(y) · z. So h(y + 2304) = h(y). Write y' = y + 1152, the half turn of y.

Take an angle y and a sign s = ±1, and put t = y + 544s and p = y + 320s. Some linear isometry g has u(0) · g(z) = u(y) · z, u(544) · g(z) = u(t) · z and u(320) · g(z) = u(p) · z for all z: a turn if s = 1, and a turn after a
reflection if s = −1. In both cases A u(p) = B u(y) + C u(t). Let

- E = A h(p) + B h(y') + C h(t')
- F = A h(p') + B h(y) + C h(t)

**Lemma 1.** If none of these holds, some translate of g(K) lies in S: h(y) + h(y') > w₁; h(t) + h(t') > w₂; h(p) + h(p') > r − l; E > τ₁; F > τ₂.

*Proof.* A shift v works exactly when a = u(0) · v, b = u(544) · v and c = u(320) · v have h(y') ≤ a ≤ w₁ − h(y), h(t') ≤ b ≤ w₂ − h(t) and l + h(p') ≤ c ≤ r − h(p). Every pair (a, b) belongs to one v, and Ac = Ba + Cb. By the first three, none of
the intervals is empty. From the pair of lower ends to the pair of upper ends, Ac goes without a jump from B h(y') + C h(t'), which is at most A(r − h(p)) by the fourth, to B(w₁ − h(y)) + C(w₂ − h(t)), which is at least A(l + h(p')) by the fifth.
So somewhere between them c is in its interval. ∎

At the turn y' in place of y, with the same s, the first three are the same, and E and F change places. So if K has no congruent copy in S, then at each y and each s one of six **children** holds:

| Child | What holds |
|---|---|
| W | h(y) + h(y') > w₁ |
| H | h(t) + h(t') > w₂, and not W |
| V | h(p) + h(p') > r − l, and neither W nor H |
| D | E > τ₁ and F > τ₁, and none of W, H, V |
| X | E > τ₂ and F ≤ τ₁, and none of W, H, V |
| Y | F > τ₂ and E ≤ τ₁, and none of W, H, V |

*Proof.* Let W, H and V fail. By Lemma 1 at y, E > τ₁ or F > τ₂. By Lemma 1 at y', F > τ₁ or E > τ₂. As τ₁ ≤ τ₂, if both E > τ₁ and F > τ₁, D holds. If F ≤ τ₁, then F ≤ τ₂, so the first gives E > τ₁ and the second E > τ₂: this is X. If E ≤ τ₁, then
Y in the same way. ∎

A child is a list of **rows**. A row is an inequality that a sum of values of h with coefficients is at least a right side. "Not W" is the row −h(y) − h(y') ≥ −w₁, and so for the others. In the rows of D, X and Y the coefficients are A, B and C.

## 5. Facts about h

Let K be the image of a closed curve of length 1 that passes through 0.

- **F1** 0 ≤ h(y) ≤ 1/2. Two points of the curve are at most 1/2 apart.
- **F2** For α, β ≥ 0 with α + β < 1152: h(y) sin(α + β) ≤ h(y − α) sin β + h(y + β) sin α. Here sin α is the sine of the angle of α steps.
- **F3** For each m ≥ 1 some angle x, not always a whole number of steps, has Σ h(x + 16j) ≤ 1/(2m sin(π/(144m))), the sum over j = 0, .., 143.

*Proof of F3.* Put N = 144m. The N unit vectors at the angles 2πk/N add to 0. Their partial sums lie on a circle of radius 1/(2 sin(π/N)). By Lemma 2 of `docs/0008` §5, the sum of h over these N angles is at most this radius. The N angles are m turns of the
144 places, so for one of these turns the sum is at most a part 1/m of it. ∎

With m = 1000 the sum is at most M = 25198950344049/2^40, and M ≤ 72 w₁.

## 6. Where the angles start

Suppose that some closed curve of length 1 has no congruent copy in S. Move it so that it passes through 0. Take x of F3. Among the 72 numbers h(x + 16j) + h(x + 16j + 1152), j = 0, .., 71, let that of j₀ be the least. From here on all angles are counted from
x + 16j₀. That changes h to a function with the same facts F1 and F2, the six children of §4, and

- **F4** Σ h(16j) ≤ M, the sum over j = 0, .., 143. It is the same sum, since h has period 2304.
- **F5** h(16j) + h(16j + 1152) ≥ h(0) + h(1152) for every j ≥ 0.

By F4 and F5, 72(h(0) + h(1152)) ≤ M ≤ 72 w₁. So W fails at y = 0, for both signs.

## 7. The tree

A **path** is a list of steps, each an angle y that is a whole number, a sign and a child. A path is **closed** if no h with F1, F2, F4 and F5 satisfies all rows of its steps and has at each y and s one of the six children.

- **Branch.** If for some y and s the six paths longer by that step are closed, so is the path.
- **Leaf.** If the check of §8 passes, the path is closed.
- **Start.** By §6 the empty path is closed if the 25 paths are that have one of H, V, D, X, Y at (0, 1) and one of them at (0, −1).

So if the empty path is closed, S is a cover.

## 8. The check of a leaf

Sines are held as whole numbers over 2^48, each within 1/2^48 of the true one. That bound is proved in Lean for every sine that the check uses. Lengths are held over 2^40.

A leaf gives whole weights ≥ 0:

- for rows of the steps of its path
- for uses of F2, each at a whole angle y with whole α, β ≥ 0 and α + β ≤ 32
- for uses of F5, each at a j.

The check multiplies each inequality by its weight and adds them, with the held sines in place of the true ones and the held right sides in place of τ₁ and τ₂. F2 and F5 are taken with all terms on one side, and right side 0. This gives a whole coefficient for each of the 2304 angles, and a right side.
From the right side it takes 3 · 2^-48 for each unit of weight of a row, and 2 · 2^-48 for each unit of weight of F2. Let R be what is left. With a fixed whole number P the check is:

1. The coefficient of each place is at most P, and that of each other angle at most 0.
2. R > P M.

**If the check passes, the path is closed.** Let h satisfy all the inequalities.

- **The error of a row.** By F1 a wrong sine changes a term by at most 2^-49. A row has at most three such terms. A held right side is A r with one wrong sine, or B w₁ + C w₂ − A l with three, so it is wrong by at most (w₁ + w₂ + l) 2^-48 or r 2^-48, both under 2^-48. In all this is under 3 · 2^-48.
  In the rows of W, H and V nothing is rounded.
- **The error of F2** is at most three terms of 2^-49, under 2 · 2^-48. F5 has none.
- So Σ c(y) h(y) ≥ R, with c the coefficients of the check. By 1, F1 and F4, Σ c(y) h(y) ≤ P Σ h(16j) ≤ P M. That contradicts 2. ∎

Any P ≥ 0 makes this true, so P is not trusted. A step or a row that the leaf names and that its path does not have counts for nothing. A leaf with no weights fails at 2, since M > 0.

## 9. The area

Let n be 2^20 u(0), 2^20 u(544) and 2^20 u(320), each coordinate rounded to the nearest whole number, and their negatives. S lies in the hexagon S' of all z with n · z ≤ 2^20 d + 1 for each of the six, where d is the right side of the same half plane of S:

- A point z of S has |z| < 1, because 0 ≤ u(0) · z ≤ w₁ and 0 ≤ u(544) · z ≤ w₂.
- The rounded n is within 1 of 2^20 times the unit vector.

The corners of S' are rational. S' lies in the union of four triangles with a common corner, as in `docs/0008` §8. The sum of their areas is a rational number between 0.10747 and 0.10748.

## 10. What the kernel evaluates

The certificate is the tree: the angle and the sign of each branch, and the weights of each leaf. It holds no coefficient, no right side and no area.

The top of the tree is cut into parts, and the theorem for the empty path follows from those of the parts, as in `docs/0008` §9. For a part the kernel evaluates one function, from the path and the tree below it to a truth value, with a proof in Lean that if it is true the path is closed. It may
hold the coefficients of all 2304 angles in one number. The proof covers that too: it needs a bound on the sum of all weights of a leaf, and the check tests that bound. `native_decide` is not used.

## 11. In the repository

The proof is in the Lake project `lean/`, beside those of `docs/0005` and `docs/0008`, whose definitions and lemmas it uses and whose files it does not change. `lean/ChallengeTwoCuts.lean` holds the statement, with Mathlib as its only import. `lean/SolutionTwoCuts.lean` states the same definitions and
theorem and proves it. The library `TwoCuts` holds the proof, and `lean/comparator-two-cuts.json` names the two for the comparator. A program writes the files of the certificate. It and the search are not trusted. Every source file uses Lean's module system and has at most 10,000 lines.

## 12. Observations relied on

- All 6,750 leaves pass the check of §8 with these numbers, in whole numbers and in Lean's kernel, in 4 to 7 minutes of processor time and 14 MB of sources: `spikes/0009-lean-two-cuts`.
- Lemma 1, F1, F2, F3 with m = 1000, and the bounds on the sines are proved in Lean with no `sorry`: `spikes/0009-lean-two-cuts`.
- Lemma 2 of `docs/0008` is proved in `lean/SmallCover/Length.lean`.

## 13. Provenance

- The hexagon, the tree, and the idea of looking at a turn and its half turn together are from `TWO.md` of the sister repository `closed-worm-criterion`, read on 2026-12-30. No mathematician has read it.
- `TWO.md` uses Cauchy's formula for the mean of h. Mathlib does not have it, and F3 needs only Lemma 2 of `docs/0008`.
- The turns are not rational, as they are in `docs/0008`. F3 and F5 need equal steps, and a proved bound on each sine costs less than a new tree.
- F1 needs a curve through 0. Without it an error in a sine has no bound.
- The statement does not name the hexagon, so that a reader has less to agree to. The proof names it.
- The smaller covers of the sister repository, 0.107046 and 0.106901, are not used. The first has 11 times as many leaves, and its file is not kept. The second has several steps by hand that are not in Lean.
