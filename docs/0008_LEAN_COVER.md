---
title: A proof in Lean that a convex cover of area less than 0.10996 exists
status: Implemented
date: 2026-12-30
---

# A proof in Lean that a convex cover of area less than 0.10996 exists

## 1. Scope

How it is proved, so that Lean checks the whole of it, that one pentagon holds a congruent copy of every closed curve of length 1: the statement, the argument and the numbers.

### 1.1 Decided here

- **D1** The statement (§2).
- **D2** The pentagon, and its area (§3, §8).
- **D3** The two lemmas and how a tree of cases follows from them (§4, §5, §6).
- **D4** What the kernel evaluates for a leaf, and how the tree is divided (§7, §9).
- **D5** Where the proof stands in the repository (§10).

### 1.2 Not decided here

- How the tree is found.
- A smaller cover, or one that needs no reflections.
- How the numbers of a certificate are written in the Lean sources.

## 2. The statement

A closed curve of length 1 and a convex cover are as in `docs/0005` §2. The theorem: some convex cover S has Lebesgue measure less than 0.10996.

An isometry may be a reflection. That makes more sets covers, so this theorem is weaker than one without reflections.

## 3. The pentagon

For j = 0, .., 4 let n_j and c_j be

| j | n_j | c_j |
|---|---|---|
| 0 | (3068, 2714) | 741926099 |
| 1 | (−1548, 3792) | 698151764 |
| 2 | (−3861, 1367) | 736732240 |
| 3 | (−1028, −3965) | 642013833 |
| 4 | (1451, −3830) | 667813802 |

and d_j = c_j · 10000 / (9850 · 2^20). The cover is S = {x : n_j · x ≤ d_j for all j}. It is convex, as an intersection of half planes.

Write u × v = u_x v_y − u_y v_x. A **relation** is one of the triples (0,1,3), (0,1,4), (0,2,3), (0,2,4). The relation (i, j, k) has the weights m_i = n_j × n_k, m_j = n_k × n_i, m_k = n_i × n_j. These are
positive, and m_i n_i + m_j n_j + m_k n_k = 0. Its constant is C = m_i c_i + m_j c_j + m_k c_k.

## 4. When a turned curve can be shifted into S

**Lemma 1.** Let b_0, .., b_4 be real numbers. If m_i b_i + m_j b_j + m_k b_k ≥ 0 for each of the four relations, some t has n_j · t ≤ b_j for all j.

*Proof.* By Helly's theorem it is enough that every three of the five half planes have a common point. If the three are a relation, take the t with n_i · t = b_i and n_j · t = b_j. Then
n_k · t = −(m_i b_i + m_j b_j)/m_k ≤ b_k. For each of the other six triples some direction q has n · q < 0 for all three normals, and a large enough multiple of q will do:

| Triple | (0,1,2) | (0,3,4) | (1,2,3) | (1,2,4) | (1,3,4) | (2,3,4) |
|---|---|---|---|---|---|---|
| q | (0, −1) | (−1, 1) | (1, 0) | (5, 2) | (5, 2) | (1, 1) |

∎

Let K be the image of a closed curve of length 1. It is compact. Let h(v) = max over x in K of v · x, so h(λv) = λh(v) for λ ≥ 0.

A **turn** is a linear isometry ρ of the plane, of the form z ↦ uz or z ↦ u z̄ with |u| = 1. Its inverse is also its transpose, so n · ρx = ρ⁻¹n · x. Apply Lemma 1 with b_j = d_j − h(ρ⁻¹n_j). Either some t has
n_j · (ρx + t) ≤ d_j for all x in K and all j, so that x ↦ ρx + t takes K into S, or some relation has

m_i h(ρ⁻¹n_i) + m_j h(ρ⁻¹n_j) + m_k h(ρ⁻¹n_k) > C · 10000 / (9850 · 2^20).  (1)

Say then that K **exceeds** that relation at that turn.

## 5. What several such inequalities force

**Lemma 2.** Let v_1, .., v_n be vectors with sum 0 and with angles θ_1 ≤ .. ≤ θ_n ≤ θ_1 + 2π, n ≥ 1. If every partial sum v_1 + .. + v_k is within R of one point z, then h(v_1) + .. + h(v_n) ≤ R.

*Proof.* K has a point p_k with v_k · p_k = h(v_k). Let T be the finite set of these points, and for each angle θ let p(θ) be a point of T that is outermost in the direction θ among T, the same for θ and θ + 2π. Then h(v_k) = v_k · p(θ_k).

1. Write P_k for the partial sums and θ_{n+1} = θ_1 + 2π. Since P_n = 0, summation by parts gives Σ v_k · p(θ_k) = Σ (P_k − z) · (p(θ_k) − p(θ_{k+1})) ≤ R Σ |p(θ_{k+1}) − p(θ_k)|.
2. Fix a unit vector e of angle φ. For φ ≤ s ≤ t ≤ φ + π, sin(t − φ) times the unit vector of angle s is sin(t − s) e plus sin(s − φ) times the unit vector of angle t. As p(s) and p(t) are outermost at s and at t, e · p(s) ≥ e · p(t).
   In the same way e · p increases from φ + π to φ + 2π. So over one full turn e · p changes by at most twice the width of T along e, in all.
3. The curve passes through every point of T and ends where it starts. So the polygon with its corners at the curve's points of T, in the curve's order, and at its start, changes along e by at least twice that width in all. Its length is at most 1.
4. The mean over all e of |e · f| is the same positive multiple of |f| for every vector f. By 2 and 3, Σ |p(θ_{k+1}) − p(θ_k)| is at most the length of that polygon. ∎

## 6. The tree

A **path** is a list of steps, each a turn and a relation. A path is **good** if every image K of a closed curve of length 1 that exceeds the relation at the turn of each of its steps has a congruent copy in S.

- **Branch.** If for some turn the four paths longer by that turn with each relation are good, so is the path: by §4, K has a copy in S or satisfies the condition of one of the four.
- **Leaf.** If no K exceeds the relations of all its steps, the path is good.

A tree of branches and leaves that starts from the empty path shows that the empty path is good, which says that S is a cover.

## 7. The check of a leaf

A turn is given by a reflection or none, a whole number q of quarter turns and a whole number a with |a| ≤ 4096. With N = 4096 it is ρz = uz or ρz = u z̄, where u = i^q ((N² − a²) + 2aN i)/(N² + a²). A leaf gives each step a whole
weight w with 0 ≤ w < 2^16. Steps of weight 0 are left out. For each other step and each normal n_j of its relation let

V = w m_j (N² + a²) ρ⁻¹n_j.

V is a vector of whole numbers. It is not 0, and the three vectors of a step add to 0. Let F be the sum over these steps of w (N² + a²) C, and R the whole part of 10000 F / (9850 · 2^20).

The leaf also gives an order of all the vectors V and a point z. The check, in whole numbers:

1. R ≥ 1.
2. The order names each V once.
3. Each V in the order is not before the one that precedes it, by angle in [0, 2π). For two vectors, one with its angle in [0, π) is before one with its angle in [π, 2π). If both are in the same half, V is not before U when U × V ≥ 0.
4. Each partial sum in that order is within R of z.

**If the check passes, no K exceeds the relations of all the steps.** By 1, F > 0, so a step is left. The test of 3 is right because no V is 0: in the same half the angles differ by less than π, so U × V has the sign of
their difference. So Lemma 2 applies and Σ h(V) ≤ R. But if K exceeds every relation, then multiplying (1) by w (N² + a²) > 0 and adding gives Σ h(V) > 10000 F / (9850 · 2^20) ≥ R.

The order and z are only tested. A wrong one makes the check fail.

## 8. The area

Let P_j be the point with n_j · P_j = d_j and n_{j+1} · P_j = d_{j+1}, indices modulo 5. Its coordinates are rational. The lines P_0P_2 and P_0P_3 cut S into three parts, and each part satisfies the three inequalities that bound one of the
triangles P_0P_1P_2, P_0P_2P_3, P_0P_3P_4. So S lies in the union of the triangles, and its measure is at most the sum of their areas, a rational number between 0.10995 and 0.10996.

## 9. What the kernel evaluates

The certificate is the tree: the turn of each branch, and the weights, the order and z of each leaf. It holds no vector, no R and no area.

The top of the tree is cut into parts. Each part is a theorem that its own path is good, and the theorem for the empty path follows from those of the parts by the branches of the top. The files of the parts are checked at the same time, and a file that is
finished is not checked again when a stopped build goes on.

For a part the kernel evaluates one function, from the path and the tree below it to a truth value, with a proof in Lean that if it is true the path is good. It may hold many numbers in one. The proof covers that too. `native_decide` is not used.

## 10. In the repository

The proof is in the Lake project `lean/`, beside that of `docs/0005`, whose definitions it uses and whose files it does not change. `lean/ChallengeCover.lean` holds the statement, with Mathlib as its only import. `lean/SolutionCover.lean` states the same
definitions and theorem and proves it. The library `SmallCover` holds the proof, and `lean/comparator-cover.json` names the two for the comparator. The files of the certificate are written by a program from the tree of `spikes/0005-cover-loop`. That program and
the search are not trusted. Every source file uses Lean's module system and has at most 10,000 lines.

## 11. Observations relied on

- Lemma 1 for this pentagon and Lemma 2 are proved in Lean, with no `sorry`: `spikes/0008-lean-cover`.
- The tree for this pentagon has 19,697 branches, 59,092 leaves and 400 parts, and two checkers accept it: `spikes/0005-cover-loop`.
- Lean's kernel takes about 25 ms for a leaf, so about 25 minutes in all: `spikes/0008-lean-cover`. Reading the leaves takes longer than that in the form used there.
- `import Mathlib` as a whole does not finish in 10 minutes on this machine when it is busy: `spikes/0008-lean-cover`.

## 12. Provenance

- The published cover has area about 0.1102299 (arXiv:1801.08405, as cited in `spikes/0005-cover-loop`). 0.10996 is under it, and the exact area is not a short number.
- The covers of area 0.107752 and 0.109077 are not used because their trees have 47 and 194 times as many leaves.
- Lemma 2 has a proof by mixed area in `spikes/0005-cover-loop`. It is not used because Mathlib has no mixed area.
- R is found by the check, not given, since a value that can be worked out is not taken from the certificate.
- Steps of weight 0 are left out because a vector of length 0 passes the test of §7.3 beside any other, and so could hide a wrong order.
- The tree is part of the Lean sources, because a proof that reads a file would depend on more than the kernel.
- The statement does not name the pentagon, so that a reader has less to agree to. The proof names it.
