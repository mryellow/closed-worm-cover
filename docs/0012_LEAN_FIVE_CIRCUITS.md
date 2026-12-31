---
title: A proof in Lean that a convex cover of area less than 0.107 exists
status: Implemented
date: 2026-12-31
---

# A proof in Lean that a convex cover of area less than 0.107 exists

## 1. Scope

How it is proved, so that Lean checks the whole of it, that one hexagon holds a congruent copy of every closed curve of length 1: the statement, the argument and the numbers. The method is that of `docs/0010`, for a hexagon whose two cuts are not parallel.

### 1.1 Decided here

- **D1** The statement (§2).
- **D2** The hexagon, and its area (§3, §9).
- **D3** What stops a curve at a turn (§4).
- **D4** What the proof uses of the support function, and which of four places is the first (§5, §6).
- **D5** The tree, and what the kernel evaluates for a leaf (§7, §8, §10).
- **D6** Where the proof stands in the repository (§11).

### 1.2 Not decided here

- How the tree is found.
- A smaller cover, or one that needs no reflections.
- How the numbers of a certificate are written in the Lean sources.
- Whether and when anything is submitted to a registry.

## 2. The statement

A closed curve of length 1 and a convex cover are as in `docs/0005` §2. The theorem: some convex cover S has Lebesgue measure less than 0.107.

An isometry may be a reflection. That makes more sets covers, so this theorem is weaker than one without reflections.

## 3. The hexagon

Angles are in steps of π/1152. A place is an angle that is a multiple of 16. Write u(y) for the unit vector at the angle y, and let

| | Value | Over 2^40 |
|---|---|---|
| w₁ | near 0.318906 | 350640459343 |
| w₂ | near 0.374936 | 412246960064 |
| c | near 0.381860 | 419859907106 |
| d | near 0.043080 | 47367488690 |

S is the set of all z with 0 ≤ u(0) · z ≤ w₁, 0 ≤ u(560) · z ≤ w₂, u(320) · z ≤ c and u(240) · z ≥ d. It is convex, as an intersection of half planes.

Write A = sin 87.5°, B = sin 37.5°, C = sin 50° and D = sin 12.5°, the sines of 560, 240, 320 and 80 steps. Then

- A u(320) = B u(0) + C u(560)
- A u(240) = C u(0) + B u(560)
- C² − B² = A D, since sin² α − sin² β = sin(α + β) sin(α − β).

## 4. What stops a curve

Let K be a compact set that is not empty and h(y) = max over z in K of u(y) · z. So h(y + 2304) = h(y). Write y' = y + 1152, the half turn of y.

Take an angle y and a sign s = ±1, and put t = y + 560s, p = y + 320s and r = y + 240s. Some linear isometry g has u(0) · g(z) = u(y) · z, u(560) · g(z) = u(t) · z, u(320) · g(z) = u(p) · z and u(240) · g(z) = u(r) · z for all z: a turn if s = 1,
and a turn after a reflection if s = −1. In both cases A u(p) = B u(y) + C u(t) and A u(r) = C u(y) + B u(t).

A **relation** at y and s is one of these six. It is **broken** if its left side is more than its right side.

| Relation | Left side | Right side |
|---|---|---|
| W | h(y) + h(y') | w₁ |
| C₀ | h(t) + h(t') | w₂ |
| C₁ | C h(y) + B h(t) + A h(r') | C w₁ + B w₂ − A d |
| C₂ | D h(y) + B h(p) + C h(r') | D w₁ + B c − C d |
| C₃ | D h(t') + C h(p) + B h(r') | C c − B d |
| C₄ | B h(y') + C h(t') + A h(p) | A c |

**Lemma 1.** If none of the six is broken at y and s, some translate of g(K) lies in S.

*Proof.* A shift v works exactly when a = u(0) · v and b = u(560) · v satisfy

1. h(y') ≤ a ≤ w₁ − h(y) and h(t') ≤ b ≤ w₂ − h(t)
2. B a + C b ≤ A (c − h(p))
3. C a + B b ≥ A (d + h(r')).

Every pair (a, b) belongs to one v. By W and C₀ the rectangle of 1 is not empty. By C₄ its lower left corner has 2, and by C₁ its upper right corner has 3. If the lower left corner has 3, it is the point. If not, go from it along the lower side to the lower right corner, and from there up to the upper right corner.
On the way C a + B b goes without a jump from under A (d + h(r')) to at least that, so at some point there is equality in 3.

- **On the lower side** b = h(t'). Take C times the two sides of 2 and use C a = A (d + h(r')) − B b. Then 2 says B A (d + h(r')) + (C² − B²) b ≤ C A (c − h(p)). Divided by A, this is C₃.
- **On the right side** a = w₁ − h(y). Take B times the two sides of 2 and use B b = A (d + h(r')) − C a. Then 2 says C A (d + h(r')) − (C² − B²) a ≤ B A (c − h(p)). Divided by A, this is C₂. ∎

Take the relations in the order W, C₀, .., C₄. If K has no congruent copy in S, then at each y and each s one of six **children** holds, one for each relation: that it is broken, and that those before it are not.

A child that holds gives a list of **rows**. A row is an inequality that a sum of values of h with coefficients is at least a right side. "Broken" gives the row that the left side is at least the right side, and "not broken" the row that minus the left side is at least minus the right side.

## 5. Facts about h

F1, F2 and F3 are those of `docs/0010` §5, and M is the same number. Here too M ≤ 72 w₁.

## 6. Where the angles start

Suppose that some closed curve of length 1 has no congruent copy in S. Move it, and count the angles, as in `docs/0010` §6. That gives F4 and F5, and W is not broken at 0 or at 1152, for both signs.

The **four ends** are the angles 0 and 1152 with the signs ±1. At each of them one of the children C₀, .., C₄ holds. Let k be the least number for which C_k is broken at one of the four. There are changes of h that carry this end to the angle 0 with the sign 1:

- **The half turn:** h(y + 1152) in place of h(y). The relation at y and s becomes the one at y + 1152 and s.
- **The mirror image:** h(−y) in place of h(y). The relation at y and s becomes the one at −y and −s.

Both keep h(y + 2304) = h(y), F1, F2, F4, F5 and that one of the six children holds at each y and s. Both carry the four ends to each other. So from here on:

- **F6(k)** The relations W and C_i with i < k are not broken at any of the four ends, and C_k is broken at the angle 0 and the sign 1.

## 7. The tree

A **path** is a number k from 0 to 4 and a list of steps, each an angle y that is a whole number, a sign and a child. A path is **closed** if there is no h with F1, F2, F4, F5 and F6(k) for which the child of each step holds, and for which one of the six children holds at each y and s.

A path **rules out** a child at y and s in two cases:

- The child is W, and y is a multiple of 1152 or the path has a step at y or y' whose child is not W.
- The child is C_i with i < k, and y is a multiple of 1152.

If the child of each step of a path holds, no child holds that the path rules out: the relation that it breaks is not broken, by the child of the step or by F6(k). W is the same relation at y and at y', and for both signs.

- **Branch.** If for some y and s the paths longer by a step with a child that is not ruled out are closed, so is the path.
- **Leaf.** If the check of §8 passes, the path is closed.
- **Start.** By §6, S is a cover if the five paths are closed that have k = 0, .., 4 and one step, with C_k, at the angle 0 and the sign 1. That this child holds is part of F6(k).

## 8. The check of a leaf

It is the check of `docs/0010` §8, with sines over 2^48, lengths over 2^40, the weights for F2 and F5, the number P and the two tests as they are there. Two things differ:

- The rows are those of the children of §4, with the sines A, B, C and D.
- A leaf may also give whole weights ≥ 0 to the rows of F6(k) that say that C_i, i < k, is not broken at one of the four ends.

**If the check passes, the path is closed.** The proof is that of `docs/0010` §8, with the error of a row as follows. In the rows of W and C₀ nothing is rounded. A row of another relation has three terms with a rounded sine. By F1 each is wrong by at most 2^-49. Its right side has at most three lengths, each times
one rounded sine. The lengths of any one right side add to less than 1, so it is wrong by less than 2^-48. In all this is under the 3 · 2^-48 that the check takes from the right side for each unit of weight of a row. ∎

A row of a step that the path does not have, a row that its child does not have, and a row of C_i with i ≥ k at the four ends count for nothing.

## 9. The area

Let n be 2^20 u(0), 2^20 u(560), 2^20 u(320) and −2^20 u(240), each coordinate rounded to the nearest whole number, and the negatives of the first two. S lies in the hexagon S' of all z with n · z ≤ 2^20 e + 1 for each of the six, where e is the right side of the same half plane of S, written u · z ≤ e:

- A point z of S has |z| < 1, because 0 ≤ u(0) · z ≤ w₁ and 0 ≤ u(560) · z ≤ w₂.
- The rounded n is within 1 of 2^20 times the unit vector.

The corners of S' are rational. S' lies in the union of four triangles with a common corner, as in `docs/0008` §8. The sum of their areas is a rational number between 0.10699 and 0.10700.

## 10. What the kernel evaluates

As in `docs/0010` §10, with the children of §4. The certificate has no entry for a child that is ruled out. The check works out from the path which those are.

## 11. In the repository

The proof is in the Lake project `lean/`, beside those of `docs/0005`, `docs/0008` and `docs/0010`, whose definitions and lemmas it uses and whose files it does not change. `lean/ChallengeFiveCircuits.lean` holds the statement, with Mathlib as its only import. `lean/SolutionFiveCircuits.lean` states the same
definitions and theorem and proves it. The library `FiveCircuits` holds the proof, and `lean/comparator-five-circuits.json` names the two for the comparator. A program writes the files of the certificate. It and the search are not trusted. Every source file uses Lean's module system and has at most 10,000 lines.

## 12. Observations relied on

- For this hexagon there is a tree with 23,858 leaves. All of them pass the check of §8 with these numbers, in whole numbers and in Lean's kernel, in 28 minutes of processor time on a busy laptop and 39 MB of sources: `spikes/0010-lean-strip`.
- Lemma 1 is proved in Lean with no `sorry`: `shift_five` in `spikes/0010-lean-strip/lean/Shift5.lean`.
- F1, F2, F3, the bounds on the sines, and that a passed check closes its path for the rows of `docs/0010`, are proved in `lean/TwoCuts/`.

## 13. Provenance

- The hexagon is that of `STRIP.md` of the sister repository `closed-worm-criterion`, commit `1d8a6e1`, read on 2026-12-31, made larger in one ratio. No mathematician has read it. Its area there is 0.1065942. Its proof is not used: following a dip of the width gave larger trees here (`spikes/0010-lean-strip`).
- A branch looks at one angle and not at an angle and its half turn together, as `docs/0010` does. With cuts that are not parallel the two have only W and C₀ in common, so a branch at both would have many more children.
- F6 is not needed for the argument. It leaves out cases that are the mirror image or the half turn of others.
- That a child is ruled out is a rule of the tree and not a leaf. A relation may have equal sides, and then the row that it is broken and the row that it is not both hold. So no sum of rows can close such a child.
- The area is 0.107 and not 0.1072, which would need half the leaves, by the owner's decision of 2026-12-31. The registry's second kernel is likely to need more time than it has there for either.
- The statement does not name the hexagon, so that a reader has less to agree to. The proof names it.
